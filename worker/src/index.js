/* =====================================================================
   VIP AI — SERVER (Cloudflare Worker + Durable Object)
   ---------------------------------------------------------------------
   * نفس منطق الموقع (حسابات / مفاتيح / محادثات / Workspace / أدوات الـ AI)
     لكن شغال على سيرفر Cloudflare، فالمهمة بتكمّل حتى لو قفلت المتصفح.
   * التخزين: SQLite جوه الـ Durable Object (محادثات + ملفات + إعدادات).
   * تشغيل المهام في الخلفية: بيتم جوه alarm() — يعني مفيش علاقة بالمتصفح.
   ===================================================================== */
'use strict';
const realFetch = (...a) => fetch(...a);
const APP_NAME = 'VIP AI';
const DEFAULT_BASE = 'https://bansos.gratis/v1';
/* Accounts that exist from the first run (owner). More users: from the admin panel. */
const SEED_USERS = [
  { username: 'Ahmed_Sameh', role: 'owner', salt: 'vipai-owner-v1', hash: '44c244cc6d964429aacbeb503274aeb137ebf27243e4a09a80a76e000c829c4c' }
];
/* ---- tiny shims so the shared engine code runs outside a browser ---- */
const navigator = { userAgent: 'vip-ai-server', onLine: true };
const location = { href: '', origin: 'http://hub.local' };
const addEventListener = () => {};
const document = { addEventListener() {} };
let USERS_URL = '';
let SECRET = '';
let HUB = null;
const JOBS = new Map();      // conversationId -> job (queued or running)
const PENDING = [];          // jobs waiting for the alarm loop to start them
const ACTIVE = new Map();    // conversationId -> promise of a running job
const LAST_SEEN = {};        // userId -> last request time
const FAILS = {};            // login throttle

/* ---------- helpers ---------- */
const enc = new TextEncoder(), dec = new TextDecoder();
const hex = (b) => [...new Uint8Array(b)].map((x) => x.toString(16).padStart(2, '0')).join('');
const newId = () => hex(crypto.getRandomValues(new Uint8Array(8)));
const today = () => new Date().toISOString().slice(0, 10);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
// token estimate (only when the API does not report usage): Latin ≈ 3.8 chars/token, Arabic & other scripts ≈ 1.6 chars/token
const est = (s) => { s = String(s || ''); let lat = 0, oth = 0; for (let i = 0; i < s.length; i++) { if (s.charCodeAt(i) < 0x250) lat++; else oth++; } return Math.ceil(lat / 3.8 + oth / 1.6); };
const estMessages = (msgs) => msgs.reduce((n, m) => n + 4 + (typeof m.content === 'string' ? est(m.content) : (m.content || []).reduce((x, p) => x + (p.type === 'image_url' ? 850 : est(p.text)), 0)), 3);
function readUsage(u) {
  if (!u) return null;
  const p = u.prompt_tokens != null ? u.prompt_tokens : (u.input_tokens || 0) + (u.cache_read_input_tokens || 0) + (u.cache_creation_input_tokens || 0);
  const c = u.completion_tokens != null ? u.completion_tokens : u.output_tokens || 0;
  return { prompt: Number(p) || 0, completion: Number(c) || 0 };
}
function fixUsage(u, text) { if (!u || (u.prompt === 0 && u.completion === 0)) return null; if (u.completion === 0 && text) return { prompt: u.prompt, completion: est(text), estimated: true }; return u; }
class AppError extends Error { constructor(status, message, code) { super(message); this.status = status; this.code = code; } }
const jres = (d, s = 200) => new Response(JSON.stringify(d), { status: s, headers: { 'content-type': 'application/json' } });
function u8b64(u8) { let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)); return btoa(s); }
async function pbkdf2(pw, salt) {
  const k = await crypto.subtle.importKey('raw', enc.encode(String(pw)), 'PBKDF2', false, ['deriveBits']);
  return hex(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt: enc.encode(salt), iterations: 100000 }, k, 256));
}

/* ---------- storage (Durable Object SQLite; same API the browser version had on IndexedDB) ---------- */
let SQL = null;
const CH = 1000000; // rows are limited to 2MB, so big values are split in 1MB chunks
function sqlInit(sql) {
  SQL = sql;
  SQL.exec('CREATE TABLE IF NOT EXISTS s (ns TEXT NOT NULL, k TEXT NOT NULL, i INTEGER NOT NULL, t TEXT NOT NULL, d BLOB, PRIMARY KEY (ns, k, i))');
}
const toAB = (u8) => u8.buffer.slice(u8.byteOffset, u8.byteOffset + u8.byteLength);
const asU8 = (x) => (x instanceof Uint8Array ? x : x instanceof ArrayBuffer ? new Uint8Array(x) : ArrayBuffer.isView(x) ? new Uint8Array(x.buffer, x.byteOffset, x.byteLength) : new Uint8Array(0));
function sPut(ns, k, v) {
  let t, u8;
  if (v instanceof ArrayBuffer || ArrayBuffer.isView(v)) { t = 'b'; u8 = asU8(v); } else { t = 'j'; u8 = new TextEncoder().encode(JSON.stringify(v)); }
  SQL.exec('DELETE FROM s WHERE ns = ? AND k = ?', ns, k);
  const n = Math.max(1, Math.ceil(u8.length / CH));
  for (let i = 0; i < n; i++) SQL.exec('INSERT INTO s (ns, k, i, t, d) VALUES (?, ?, ?, ?, ?)', ns, k, i, t, toAB(u8.slice(i * CH, (i + 1) * CH)));
}
function decodeRows(rows) {
  if (!rows.length) return undefined;
  const parts = rows.map((r) => (r.d ? asU8(r.d) : new Uint8Array(0)));
  let len = 0; for (const p of parts) len += p.length;
  const all = new Uint8Array(len); let o = 0; for (const p of parts) { all.set(p, o); o += p.length; }
  return rows[0].t === 'b' ? toAB(all) : JSON.parse(new TextDecoder().decode(all));
}
const sGet = (ns, k) => decodeRows(SQL.exec('SELECT t, d FROM s WHERE ns = ? AND k = ? ORDER BY i', ns, k).toArray());
const sDel = (ns, k) => { SQL.exec('DELETE FROM s WHERE ns = ? AND k = ?', ns, k); };
const HI = '\u{10FFFF}';
function sAll(ns, prefix) {
  const rows = SQL.exec('SELECT k, t, d FROM s WHERE ns = ? AND k >= ? AND k < ? ORDER BY k, i', ns, prefix, prefix + HI).toArray();
  const out = []; let cur = [], key = null;
  for (const r of rows) { if (key !== null && r.k !== key) { out.push(decodeRows(cur)); cur = []; } key = r.k; cur.push(r); }
  if (cur.length) out.push(decodeRows(cur));
  return out;
}
const sKeys = (ns, prefix) => SQL.exec('SELECT k FROM s WHERE ns = ? AND i = 0 AND k >= ? AND k < ? ORDER BY k', ns, prefix, prefix + HI).toArray().map((r) => r.k);
const idbGet = async (st, k) => sGet(st, k);
const idbPut = async (st, k, v) => { sPut(st, k, v); };
const idbDel = async (st, k) => { sDel(st, k); };
const idbAll = async (st, p) => sAll(st, p);
const idbKeys = async (st, p) => sKeys(st, p);

/* ---------- db ---------- */
let DB;
let saveQ = false;
const flushDB = () => { try { sPut('kv', 'db', DB); } catch (e) { console.error('save failed', e); } };
const saveDB = () => { if (saveQ) return; saveQ = true; queueMicrotask(() => { saveQ = false; flushDB(); }); };

const DEFAULT_COMMANDS = [
  { name: 'ترجم', prompt: 'ترجم النص التالي إلى الإنجليزية (أو للعربية لو هو إنجليزي) بدقة وبأسلوب طبيعي:\n\n{{input}}' },
  { name: 'لخص', prompt: 'لخّص النص التالي في نقاط واضحة ومختصرة:\n\n{{input}}' },
  { name: 'صحح', prompt: 'صحّح الأخطاء الإملائية والنحوية في النص التالي مع الحفاظ على المعنى، وبيّن التعديلات:\n\n{{input}}' },
  { name: 'كود', prompt: 'اكتب كود نظيف ومشروح لتنفيذ التالي، واحفظه كملفات في الـ Workspace:\n\n{{input}}' }
];
const STYLES = { default: '', concise: 'Keep answers short and direct. No filler or long preambles.', detailed: 'Give thorough, well-structured, step-by-step answers with examples.', friendly: 'Use a warm, casual, friendly tone (Egyptian Arabic when the user writes Arabic).', formal: 'Use a formal, professional tone.', technical: 'Be precise and technical; prefer exact terminology, code and concrete details.' };
const LANGS = { auto: '', 'ar-eg': 'Always reply in Egyptian Arabic (عامية مصرية) unless the user asks for another language.', ar: 'Always reply in clear Modern Standard Arabic unless the user asks otherwise.', en: 'Always reply in English unless the user asks otherwise.' };
function cleanSettings(s) {
  const p = s.profile || {};
  s.profile = { name: String(p.name || '').slice(0, 80), about: String(p.about || '').slice(0, 1500) };
  if (!(s.style in STYLES)) s.style = 'default'; if (!(s.lang in LANGS)) s.lang = 'auto'; s.autoMemory = s.autoMemory !== false; if (!['', 'minimal', 'low', 'medium', 'high'].includes(s.reasoning)) s.reasoning = 'low';
  s.commands = (Array.isArray(s.commands) ? s.commands : []).slice(0, 30).map((c) => ({ name: String(c.name || '').replace(/^\/+/, '').trim().slice(0, 24), prompt: String(c.prompt || '').slice(0, 4000) })).filter((c) => /^[\w\u0600-\u06FF-]+$/.test(c.name) && c.prompt.trim());
}
function extractMemory(text) {
  const notes = []; let clean = text.replace(/<memory>([\s\S]*?)<\/memory>/g, (m, n) => { n = n.trim(); if (n) notes.push(n.slice(0, 300)); return ''; });
  return { clean: clean.replace(/<memory>[\s\S]*$/, '').trim(), notes };
}
function addMemory(user, notes) {
  if (!notes.length) return; let mem = (user.settings.memory || '').trim();
  for (const n of notes) if (!mem.toLowerCase().includes(n.toLowerCase())) mem += (mem ? '\n' : '') + '- ' + n;
  user.settings.memory = mem.slice(-8000); saveDB();
}
const defaultSettings = () => ({ profile: { name: '', about: '' }, style: 'default', lang: 'auto', autoMemory: true, commands: DEFAULT_COMMANDS.map((c) => ({ ...c })), baseUrl: DEFAULT_BASE, defaultModel: 'gpt-4o-mini', imageModel: 'dall-e-3', models: [], systemPrompt: '', temperature: null, agent: true, reasoning: 'low', theme: 'dark', contextChars: 120000, maxSteps: 12, memory: '' });
const newUser = (username, role, salt, hash) => ({ id: newId(), username, role, salt, hash, disabled: false, createdAt: Date.now(), lastLogin: 0, settings: defaultSettings(), keys: [], activeKeyId: null, usage: { total: { prompt: 0, completion: 0, requests: 0 }, daily: {}, models: {} }, convs: {} });
const findUser = (n) => Object.values(DB.users).find((u) => u.username.toLowerCase() === String(n || '').trim().toLowerCase());
async function aesKey(password, salt) {
  const k = await crypto.subtle.importKey('raw', enc.encode(String(password)), 'PBKDF2', false, ['deriveKey']);
  return crypto.subtle.deriveKey({ name: 'PBKDF2', hash: 'SHA-256', salt: enc.encode(salt + '|k'), iterations: 100000 }, k, { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']);
}
const toB64 = (u8) => btoa(String.fromCharCode(...u8)), fromB64 = (b) => Uint8Array.from(atob(b), (c) => c.charCodeAt(0));
async function sealKey(password, salt, plain) { const iv = crypto.getRandomValues(new Uint8Array(12)); const ct = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, await aesKey(password, salt), enc.encode(plain))); return toB64(new Uint8Array([...iv, ...ct])); }
async function openKey(password, salt, b64) { const b = fromB64(b64); return dec.decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: b.slice(0, 12) }, await aesKey(password, salt), b.slice(12))); }
async function applySeedKeys(u, password) {
  u.appliedSeed = u.appliedSeed || [];
  for (const sk of u.seedKeys || []) {
    const id = sk.enc.slice(0, 24); if (u.appliedSeed.includes(id)) continue;
    try { addKey(u, { label: sk.label || 'مفتاح من المالك', key: await openKey(password, u.salt, sk.enc), limit: sk.limit || 0, baseUrl: sk.baseUrl || '', activate: !u.activeKeyId }); u.appliedSeed.push(id); } catch { /* wrong password or corrupt */ }
  }
}
async function initLocal() {
  DB = (await idbGet('kv', 'db')) || { users: {}, visitors: {}, visits: [], stats: { visitsTotal: 0, daily: {} } };
  let list = SEED_USERS.slice();
  try { const r = await realFetch(USERS_URL + '?t=' + Date.now(), { cache: 'no-store' }); if (r.ok) { const j = await r.json(); if (Array.isArray(j)) { for (const x of j) { const i = list.findIndex((y) => y.username.toLowerCase() === String(x.username).toLowerCase()); if (i >= 0) list[i] = x; else list.push(x); } } } } catch { /* no users.json — fine */ }
  for (const s of list) {
    if (!s || !s.username || !s.salt || !s.hash) continue;
    let u = findUser(s.username);
    if (!u) { u = newUser(s.username, s.role === 'owner' ? 'owner' : 'user', s.salt, s.hash); u.seeded = true; DB.users[u.id] = u; }
    else if (u.seeded && !u.pwLocal) { u.salt = s.salt; u.hash = s.hash; }
    if (u.seeded) u.seedKeys = Array.isArray(s.keys) ? s.keys : [];
  }
  saveDB();
}
const seedExport = () => JSON.stringify(Object.values(DB.users).filter((u) => u.seeded || u.role !== 'owner' || true).map((u) => ({ username: u.username, role: u.role, salt: u.salt, hash: u.hash, ...(u.seedKeys && u.seedKeys.length ? { keys: u.seedKeys } : {}) })), null, 1);
async function hmac(s) { const k = await crypto.subtle.importKey('raw', enc.encode(SECRET), { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']); return hex(await crypto.subtle.sign('HMAC', k, enc.encode(s))); }
const makeToken = async (uid) => { const p = uid + '.' + (Date.now() + 30 * 864e5); return p + '.' + (await hmac(p)); };
async function sessionUser(init) {
  const tok = String((init && init.token) || ''), [uid, exp, sig] = tok.split('.');
  if (!uid || !exp || !sig || !(Number(exp) > Date.now())) return null;
  const good = await hmac(uid + '.' + exp); if (good.length !== sig.length) return null;
  let d = 0; for (let i = 0; i < good.length; i++) d |= good.charCodeAt(i) ^ sig.charCodeAt(i); if (d) return null;
  const u = DB.users[uid]; if (u) LAST_SEEN[uid] = Date.now(); return u || null;
}

/* ---------- keys / usage ---------- */
const pubKey = (k) => ({ id: k.id, label: k.label, last4: k.last4, baseUrl: k.baseUrl || '', limit: 0, used: k.used || 0, status: k.status || 'active', lastError: k.lastError || '', createdAt: k.createdAt, lastUsed: k.lastUsed || 0, cooldownUntil: k.cooldownUntil || 0, balance: k.balance || null });
function cleanBase(u) { u = String(u || '').trim().replace(/\/+$/, ''); if (!/^https?:\/\/[^\s]+$/i.test(u)) throw new AppError(400, 'رابط الـ API لازم يبدأ بـ http:// أو https://'); return u; }
function addKey(user, { label, key, baseUrl, limit, activate }) {
  key = String(key || '').trim();
  if (key.length < 8) throw new AppError(400, 'المفتاح قصير أو غير صحيح');
  const k = { id: newId(), label: String(label || '').trim().slice(0, 40) || 'API Key ' + (user.keys.length + 1), key, last4: key.slice(-4), baseUrl: baseUrl ? cleanBase(baseUrl) : '', limit: Math.max(0, parseInt(limit) || 0), used: 0, status: 'active', lastError: '', createdAt: Date.now() };
  user.keys.push(k); if (activate !== false || !user.activeKeyId) user.activeKeyId = k.id; saveDB(); return k;
}
function addUsage(user, key, model, p, c, estimated) {
  const u = user.usage; u.total.prompt += p; u.total.completion += c; u.total.requests++; if (estimated) u.total.estRequests = (u.total.estRequests || 0) + 1;
  const d = (u.daily[today()] = u.daily[today()] || { prompt: 0, completion: 0, requests: 0 }); d.prompt += p; d.completion += c; d.requests++;
  const m = (u.models[model] = u.models[model] || { prompt: 0, completion: 0, requests: 0 }); m.prompt += p; m.completion += c; m.requests++;
  const ks = Object.keys(u.daily).sort(); while (ks.length > 90) delete u.daily[ks.shift()];
  if (key) { key.used = (key.used || 0) + p + c; key.lastUsed = Date.now(); if (false) { key.status = 'exhausted'; key.lastError = 'وصلت للحد اللي حددته للمفتاح ده'; } }
  saveDB();
}

/* ---------- conversations ---------- */
const readConv = (uid, cid) => idbGet('convs', uid + '/' + cid);
async function writeConv(user, conv) {
  conv.updated = Date.now(); await idbPut('convs', user.id + '/' + conv.id, JSON.parse(JSON.stringify(conv)));
  user.convs[conv.id] = { id: conv.id, title: conv.title, created: conv.created, updated: conv.updated, pinned: !!conv.pinned, model: conv.model, count: conv.messages.length }; saveDB();
}
const newConv = (title, model) => ({ id: newId(), title: title || 'محادثة جديدة', created: Date.now(), updated: Date.now(), pinned: false, model, summary: '', summaryUpTo: 0, messages: [] });
const convList = (u) => Object.values(u.convs).map((c) => (JOBS.has(c.id) ? { ...c, running: true } : c)).sort((a, b) => b.updated - a.updated);

/* ---------- workspace filesystem (IndexedDB) ---------- */
const QUOTA = 500 * 1048576, MAX_FILE = 25 * 1048576;
const MIME = { png: 'image/png', jpg: 'image/jpeg', jpeg: 'image/jpeg', gif: 'image/gif', webp: 'image/webp', svg: 'image/svg+xml', pdf: 'application/pdf', json: 'application/json', html: 'text/html', htm: 'text/html', css: 'text/css', js: 'text/javascript', txt: 'text/plain', md: 'text/markdown', csv: 'text/csv', xml: 'application/xml', zip: 'application/zip' };
const extOf = (p) => (p.split('.').length > 1 ? p.split('.').pop().toLowerCase() : '');
const mimeOf = (p) => MIME[extOf(p)] || 'application/octet-stream';
const isImage = (p) => ['png', 'jpg', 'jpeg', 'gif', 'webp'].includes(extOf(p));
const fmtSize = (n) => (n < 1024 ? n + 'B' : n < 1048576 ? (n / 1024).toFixed(1) + 'KB' : (n / 1048576).toFixed(1) + 'MB');
function norm(rel) {
  rel = String(rel == null ? '' : rel).replace(/\\/g, '/'); if (rel.includes('\0')) throw new AppError(400, 'مسار غير صالح');
  const out = []; for (const s of rel.split('/')) { if (!s || s === '.') continue; if (s === '..') { out.pop(); continue; } if (s.length > 200) throw new AppError(400, 'اسم طويل جدا'); out.push(s); }
  return out.join('/');
}
const fk = (uid, p) => uid + '/' + p;
const looksText = (u8) => { const n = Math.min(u8.length, 8192); for (let i = 0; i < n; i++) if (u8[i] === 0) return false; return true; };
async function fsMeta(uid) { return idbAll('fmeta', uid + '/'); }
async function fsList(uid) {
  const metas = await fsMeta(uid);
  const key = (m) => { const parts = m.path.split('/'); return parts.map((s, i) => [i < parts.length - 1 || m.type === 'dir' ? 0 : 1, s]); };
  const keyed = metas.map((m) => [key(m), m]);
  keyed.sort((a, b) => { for (let i = 0; i < Math.min(a[0].length, b[0].length); i++) { if (a[0][i][0] !== b[0][i][0]) return a[0][i][0] - b[0][i][0]; const c = a[0][i][1].localeCompare(b[0][i][1]); if (c) return c; } return a[0].length - b[0].length; });
  return keyed.map(([, m]) => m);
}
const fsUsed = async (uid) => (await fsMeta(uid)).reduce((n, m) => n + (m.size || 0), 0);
async function ensureDirs(uid, rel) {
  const parts = rel.split('/'); parts.pop(); let cur = '';
  for (const s of parts) {
    cur = cur ? cur + '/' + s : s; const m = await idbGet('fmeta', fk(uid, cur));
    if (m && m.type === 'file') throw new AppError(400, `"${cur}" ملف مش فولدر`);
    if (!m) await idbPut('fmeta', fk(uid, cur), { path: cur, type: 'dir', mtime: Date.now() });
  }
}
async function fsRead(uid, rel, max = MAX_FILE) {
  rel = norm(rel); const m = await idbGet('fmeta', fk(uid, rel));
  if (!m || m.type !== 'file') throw new AppError(404, 'الملف مش موجود: ' + rel);
  if (m.size > max) throw new AppError(413, 'الملف كبير جدا');
  return new Uint8Array(await idbGet('fdata', fk(uid, rel)));
}
async function fsWrite(uid, rel, u8) {
  rel = norm(rel); if (!rel) throw new AppError(400, 'اسم الملف فاضي');
  if (u8.length > MAX_FILE) throw new AppError(413, 'الملف أكبر من الحد المسموح');
  const old = await idbGet('fmeta', fk(uid, rel)); if (old && old.type === 'dir') throw new AppError(400, 'ده فولدر مش ملف');
  if ((await fsUsed(uid)) - (old ? old.size : 0) + u8.length > QUOTA) throw new AppError(413, 'مساحة التخزين خلصت (500MB)');
  await ensureDirs(uid, rel);
  await idbPut('fdata', fk(uid, rel), u8.buffer.slice(u8.byteOffset, u8.byteOffset + u8.byteLength));
  await idbPut('fmeta', fk(uid, rel), { path: rel, type: 'file', size: u8.length, mtime: Date.now() });
  return rel;
}
async function fsMkdir(uid, rel) { rel = norm(rel); if (!rel) throw new AppError(400, 'اسم الفولدر فاضي'); await ensureDirs(uid, rel + '/x'); const m = await idbGet('fmeta', fk(uid, rel)); if (m && m.type === 'file') throw new AppError(409, 'فيه ملف بنفس الاسم'); if (!m) await idbPut('fmeta', fk(uid, rel), { path: rel, type: 'dir', mtime: Date.now() }); return rel; }
async function subtree(uid, rel) { const keys = await idbKeys('fmeta', fk(uid, rel + '/')); const self = (await idbGet('fmeta', fk(uid, rel))) ? [fk(uid, rel)] : []; return [...self, ...keys]; }
async function fsRemove(uid, rel) {
  rel = norm(rel); if (!rel) throw new AppError(400, 'مينفعش تمسح الفولدر الرئيسي');
  const ks = await subtree(uid, rel); if (!ks.length) throw new AppError(404, 'مش موجود');
  for (const k of ks) { await idbDel('fmeta', k); await idbDel('fdata', k); }
}
async function fsMove(uid, from, to) {
  from = norm(from); to = norm(to); if (!from || !to) throw new AppError(400, 'مسار غير صالح');
  const ks = await subtree(uid, from); if (!ks.length) throw new AppError(404, 'المصدر مش موجود');
  if (await idbGet('fmeta', fk(uid, to))) throw new AppError(409, 'الوجهة موجودة بالفعل');
  if (to.startsWith(from + '/')) throw new AppError(400, 'مينفعش تنقل فولدر جوا نفسه');
  await ensureDirs(uid, to);
  for (const k of ks) {
    const p = k.slice(uid.length + 1), np = to + p.slice(from.length), m = await idbGet('fmeta', k), d = await idbGet('fdata', k);
    await idbPut('fmeta', fk(uid, np), { ...m, path: np }); if (d) await idbPut('fdata', fk(uid, np), d);
    await idbDel('fmeta', k); await idbDel('fdata', k);
  }
  return to;
}
async function uniquePath(uid, rel) {
  rel = norm(rel); if (!(await idbGet('fmeta', fk(uid, rel)))) return rel;
  const ext = rel.match(/\.[^./]+$/) ? rel.match(/\.[^./]+$/)[0] : '', b = rel.slice(0, rel.length - ext.length);
  for (let i = 1; i < 1000; i++) if (!(await idbGet('fmeta', fk(uid, `${b}-${i}${ext}`)))) return `${b}-${i}${ext}`;
  return `${b}-${Date.now()}${ext}`;
}
async function treeText(uid, max = 150) {
  const items = await fsList(uid); if (!items.length) return '(empty)';
  const lines = items.slice(0, max).map((i) => (i.type === 'dir' ? i.path + '/' : `${i.path}  (${fmtSize(i.size)})`));
  if (items.length > max) lines.push('... (more files not shown, use list_files)'); return lines.join('\n');
}
async function fsSearch(uid, query, max = 40) {
  const q = String(query || '').toLowerCase(), hits = [];
  for (const it of await fsList(uid)) {
    if (it.type !== 'file' || it.size > 1048576) continue;
    if (it.path.toLowerCase().includes(q)) hits.push(`${it.path}  (name match)`);
    const u8 = await fsRead(uid, it.path).catch(() => null); if (!u8 || !looksText(u8)) continue;
    const lines = dec.decode(u8).split('\n');
    for (let i = 0; i < lines.length && hits.length < max; i++) if (lines[i].toLowerCase().includes(q)) hits.push(`${it.path}:${i + 1}: ${lines[i].trim().slice(0, 160)}`);
    if (hits.length >= max) break;
  }
  return hits;
}
/* zip (store, no compression) */
const CRC = (() => { const t = new Uint32Array(256); for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; t[n] = c >>> 0; } return t; })();
const crc32 = (b) => { let c = 0xffffffff; for (let i = 0; i < b.length; i++) c = CRC[(c ^ b[i]) & 0xff] ^ (c >>> 8); return (c ^ 0xffffffff) >>> 0; };
function buildZip(entries) {
  const parts = [], cen = []; let off = 0; const d = new Date();
  const time = (d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1), date = ((d.getFullYear() - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate();
  for (const e of entries) {
    const name = enc.encode(e.dir ? e.name + '/' : e.name), data = e.dir ? new Uint8Array(0) : e.data, crc = e.dir ? 0 : crc32(data);
    const lh = new DataView(new ArrayBuffer(30)); lh.setUint32(0, 0x04034b50, true); lh.setUint16(4, 20, true); lh.setUint16(6, 0x0800, true); lh.setUint16(10, time, true); lh.setUint16(12, date, true); lh.setUint32(14, crc, true); lh.setUint32(18, data.length, true); lh.setUint32(22, data.length, true); lh.setUint16(26, name.length, true);
    parts.push(new Uint8Array(lh.buffer), name, data);
    const ch = new DataView(new ArrayBuffer(46)); ch.setUint32(0, 0x02014b50, true); ch.setUint16(4, 20, true); ch.setUint16(6, 20, true); ch.setUint16(8, 0x0800, true); ch.setUint16(12, time, true); ch.setUint16(14, date, true); ch.setUint32(16, crc, true); ch.setUint32(20, data.length, true); ch.setUint32(24, data.length, true); ch.setUint16(28, name.length, true); ch.setUint32(38, e.dir ? 0x10 : 0, true); ch.setUint32(42, off, true);
    cen.push(new Uint8Array(ch.buffer), name); off += 30 + name.length + data.length;
  }
  const csize = cen.reduce((n, p) => n + p.length, 0), end = new DataView(new ArrayBuffer(22));
  end.setUint32(0, 0x06054b50, true); end.setUint16(8, entries.length, true); end.setUint16(10, entries.length, true); end.setUint32(12, csize, true); end.setUint32(16, off, true);
  return new Blob([...parts, ...cen, new Uint8Array(end.buffer)], { type: 'application/zip' });
}
async function fsZip(uid, rel) {
  rel = norm(rel); const entries = [];
  const one = rel ? await idbGet('fmeta', fk(uid, rel)) : null;
  if (one && one.type === 'file') entries.push({ name: rel.split('/').pop(), data: await fsRead(uid, rel) });
  else for (const m of await fsList(uid)) {
    if (rel && !(m.path === rel || m.path.startsWith(rel + '/'))) continue;
    const name = rel ? m.path.slice(rel.length + 1) : m.path; if (!name) continue;
    if (m.type === 'dir') entries.push({ name, dir: true }); else entries.push({ name, data: await fsRead(uid, m.path) });
  }
  return buildZip(entries);
}

/* ---------- upstream (OpenAI-compatible) ---------- */
class UpstreamError extends Error { constructor(status, body, message) { super(message); this.status = status; this.body = body || ''; } }
const errMsg = (t) => { try { const j = JSON.parse(t); const e = j.error || j; return String(typeof e === 'string' ? e : e.message || e.msg || e.detail || JSON.stringify(e)).slice(0, 400); } catch { return String(t || '').replace(/<[^>]+>/g, ' ').trim().slice(0, 300); } };
function classify(err) {
  const s = err.status, msg = (err.message + ' ' + err.body).toLowerCase();
  const quota = /quota|balance|credit|insufficient|exceed|billing|exhaust|depleted|ran out|no (?:more )?tokens|out of tokens|رصيد/.test(msg);
  const rate = /per minute|per second|rate.?limit|too many|try again|requests per|tpm|rpm/.test(msg);
  if (s === 401) return 'invalid'; if (s === 402) return 'exhausted'; if (s === 403) return quota ? 'exhausted' : 'invalid';
  if (s === 429) return quota && !rate ? 'exhausted' : 'ratelimit'; if (s >= 400 && s < 500 && quota && !rate) return 'exhausted';
  if (s === 0 || s >= 500 || s === 408) return 'transient'; return 'fatal';
}
const joinUrl = (b, p) => String(b).replace(/\/+$/, '') + p;
async function request(o, path, init) {
  for (let n = 0; ; n++) { try { return await request1(o, path, init); } catch (e) { if (e.name === 'AbortError' || !(e instanceof UpstreamError) || e.status !== 0 || n >= 4) throw e; if (navigator.onLine === false) await new Promise((r) => { const t = setTimeout(r, 30000); addEventListener('online', () => { clearTimeout(t); r(); }, { once: true }); }); else await sleep(700 * (n + 1)); if (o.signal && o.signal.aborted) throw Object.assign(new Error('aborted'), { name: 'AbortError' }); } }
}
async function request1(o, path, init) {
  try { return await realFetch(joinUrl(o.baseUrl, path), { ...init, signal: o.signal, headers: { 'content-type': 'application/json', authorization: 'Bearer ' + o.apiKey, ...(init.headers || {}) } }); }
  catch (e) { if (e.name === 'AbortError') throw e; throw new UpstreamError(0, '', 'الاتصال بالـ API اتقطع بعد كذا محاولة تلقائية. اتأكد إن رابط الـ API (Base URL) صح وشغال.'); }
}
async function streamChat(o) {
  const body = { model: o.model, messages: o.messages, stream: true, stream_options: { include_usage: true } };
  if (o.temperature != null) body.temperature = o.temperature;
  if (o.reasoning) body.reasoning_effort = o.reasoning;
  const go = () => request(o, '/chat/completions', { method: 'POST', body: JSON.stringify(body), headers: { accept: 'text/event-stream' } });
  let res = await go();
  for (let n = 0; n < 4 && res.status === 400; n++) {
    const t = await res.text(); let dropped = false;
    if (body.stream_options && /stream_options/i.test(t)) { delete body.stream_options; dropped = true; }
    if (body.reasoning_effort && /reasoning/i.test(t)) { delete body.reasoning_effort; dropped = true; }
    if (body.temperature != null && /temperature/i.test(t)) { delete body.temperature; dropped = true; }
    if (!dropped) throw new UpstreamError(400, t, errMsg(t));
    res = await go();
  }
  if (!res.ok) { const t = await res.text().catch(() => ''); throw new UpstreamError(res.status, t, errMsg(t) || res.statusText); }
  let usage = null, text = '';
  const onChunk = (j) => {
    if (j.error) throw new UpstreamError(Number(j.error.code) || 500, JSON.stringify(j.error), errMsg(JSON.stringify(j)));
    const nu = readUsage(j.usage || (j.message && j.message.usage) || (j.response && j.response.usage));
    if (nu) usage = usage ? { prompt: Math.max(usage.prompt, nu.prompt), completion: Math.max(usage.completion, nu.completion) } : nu;
    const ch = j.choices && j.choices[0]; if (!ch) return;
    if (ch.delta && (ch.delta.reasoning_content || ch.delta.reasoning) && o.onThinking) o.onThinking();
    let d = ch.delta && ch.delta.content; if (Array.isArray(d)) d = d.map((p) => p.text || '').join('');
    if (typeof d === 'string' && d) { text += d; o.onDelta && o.onDelta(d); }
  };
  const ct = res.headers.get('content-type') || '';
  if (!ct.includes('event-stream') && !ct.includes('stream')) {
    const raw = await res.text(); let j; try { j = JSON.parse(raw); } catch { throw new UpstreamError(502, raw, 'رد غير مفهوم من الـ API: ' + raw.slice(0, 150)); }
    if (j.error) throw new UpstreamError(Number(j.error.code) || 500, raw, errMsg(raw));
    const c = j.choices && j.choices[0] && j.choices[0].message && j.choices[0].message.content; const t = Array.isArray(c) ? c.map((p) => p.text || '').join('') : c || '';
    if (t) { text = t; o.onDelta && o.onDelta(t); } usage = readUsage(j.usage);
    return { text, usage: fixUsage(usage, text) };
  }
  const reader = res.body.getReader(), td = new TextDecoder(); let buf = '';
  const line = (l) => { l = l.trim(); if (!l.startsWith('data:')) return; const p = l.slice(5).trim(); if (!p || p === '[DONE]') return; let j; try { j = JSON.parse(p); } catch { return; } onChunk(j); };
  /* reasoning models can stay silent for minutes: 10 min stall limit */
  const readT = async (r) => { let t; try { return await Promise.race([r.read(), new Promise((_, j) => { t = setTimeout(() => j(new Error('stall')), 600000); })]); } catch (e) { if (e.name === 'AbortError') throw e; try { r.cancel(); } catch {} throw new UpstreamError(0, '', 'انقطع الاتصال أثناء الرد'); } finally { clearTimeout(t); } };
  for (;;) { const { done, value } = await readT(reader); if (done) break; buf += td.decode(value, { stream: true }); let i; while ((i = buf.indexOf('\n')) >= 0) { line(buf.slice(0, i)); buf = buf.slice(i + 1); } }
  if (buf) line(buf); return { text, usage: fixUsage(usage, text) };
}

async function listModels(baseUrl, apiKey) {
  const res = await request({ baseUrl, apiKey }, '/models', { method: 'GET' }); const t = await res.text();
  if (!res.ok) throw new UpstreamError(res.status, t, errMsg(t) || res.statusText);
  let j; try { j = JSON.parse(t); } catch { throw new UpstreamError(502, t, 'رد /models مش JSON'); }
  return (Array.isArray(j) ? j : j.data || j.models || []).map((m) => (typeof m === 'string' ? m : m.id || m.name)).filter(Boolean).sort();
}
async function genImage(o) {
  const body = { model: o.model, prompt: o.prompt, n: 1 }; const res = await request(o, '/images/generations', { method: 'POST', body: JSON.stringify(body) }); const t = await res.text();
  if (!res.ok) throw new UpstreamError(res.status, t, errMsg(t) || res.statusText);
  const d = JSON.parse(t).data && JSON.parse(t).data[0]; if (!d) throw new UpstreamError(502, t, 'الـ API مرجعش صورة');
  if (d.b64_json) return Uint8Array.from(atob(d.b64_json), (c) => c.charCodeAt(0));
  if (d.url) { const r = await realFetch(d.url, { signal: o.signal }); return new Uint8Array(await r.arrayBuffer()); }
  throw new UpstreamError(502, t, 'صيغة رد الصور غير مدعومة');
}
async function withKey(ctx, fn) {
  const { user, emit, signal } = ctx, tried = new Set(); let lastErr = null;
  if (!user.keys.length) throw new AppError(400, 'مفيش API Key. ضيف مفتاح من الإعدادات الأول.', 'no_key');
  for (;;) {
    const now = Date.now();
    const cands = user.keys.filter((k) => !tried.has(k.id) && (k.status || 'active') === 'active' && !(k.cooldownUntil > now) && true).sort((a, b) => (b.id === user.activeKeyId) - (a.id === user.activeKeyId) || a.createdAt - b.createdAt);
    const key = cands[0];
    if (!key) throw new AppError(402, 'كل الـ API Keys خلصت أو مش شغالة. ضيف مفتاح جديد من الإعدادات وكمّل نفس المحادثة.' + (lastErr ? ' (آخر خطأ: ' + lastErr.message.slice(0, 160) + ')' : ''), 'keys_exhausted');
    tried.add(key.id);
    if (user.activeKeyId !== key.id) { const prev = user.keys.find((k) => k.id === user.activeKeyId); user.activeKeyId = key.id; saveDB(); if (prev && emit) emit('key_switch', { from: prev.label, to: key.label, reason: prev.lastError || '' }); }
    let attempts = 0;
    for (;;) {
      try { const r = await fn({ key, apiKey: key.key, baseUrl: key.baseUrl || user.settings.baseUrl || DEFAULT_BASE }); if (key.cooldownUntil) { key.cooldownUntil = 0; saveDB(); } return r; }
      catch (e) {
        if (e.name === 'AbortError' || (signal && signal.aborted) || !(e instanceof UpstreamError)) throw e;
        const kind = classify(e);
        if (kind === 'transient' && attempts < 6) { attempts++; await sleep(Math.min(8000, 1000 * attempts)); continue; }
        if (kind === 'ratelimit' && attempts < 4) { attempts++; await sleep(3000 * attempts); continue; }
        if (kind === 'exhausted' || kind === 'invalid') { key.status = kind; key.lastError = (kind === 'exhausted' ? 'الرصيد/الكوتا خلصت: ' : 'مفتاح غير صالح: ') + e.message.slice(0, 160); saveDB(); lastErr = e; break; }
        if (kind === 'ratelimit') { key.cooldownUntil = Date.now() + 60000; key.lastError = 'ضغط/ريت ليميت مؤقت'; saveDB(); lastErr = e; break; }
        throw new AppError(e.status >= 400 ? e.status : 502, 'خطأ من الـ API: ' + e.message, 'upstream');
      }
    }
  }
}

/* ---------- agent tools ---------- */
const TOOLS = ['list_files', 'read_file', 'write_file', 'append_file', 'edit_file', 'delete_file', 'move_file', 'make_dir', 'search_files', 'view_image', 'generate_image', 'save_memory'];
const FILE_TOOLS = new Set(['list_files', 'read_file', 'write_file', 'append_file', 'edit_file', 'delete_file', 'make_dir', 'view_image']);
const WRITE_TOOLS = new Set(['write_file', 'append_file', 'edit_file', 'delete_file', 'move_file', 'make_dir', 'save_memory', 'generate_image']);
const BIG = new Set(['content', 'old', 'new']);
const TOOL_ALT = TOOLS.join('|');
const START = new RegExp('<(?:[a-z]+:)?(?:tool_call|function_calls|invoke|' + TOOL_ALT + ')(?=[\\s>/])');
const TOOL_PROMPT = `
# Agent mode (tools)
You work inside a persistent per-user WORKSPACE (files & folders). It survives across chats and API keys — it is your long-term project memory.
You can NOT create or save files by just writing text. The ONLY way to create/modify files is to output a tool call in EXACTLY this XML format, then STOP and wait. The system runs it and sends you the result:

<tool_call name="TOOL_NAME">
<arg_name>value</arg_name>
</tool_call>

Tools:
- list_files        <path>folder (optional)</path>
- read_file         <path>file</path> <start_line>opt</start_line> <end_line>opt</end_line>
- write_file        <path>file</path> <content>FULL raw file content</content>   (creates folders automatically, overwrites)
- append_file       <path>file</path> <content>text</content>
- edit_file         <path>file</path> <old>exact text to replace (must be unique)</old> <new>replacement</new>
- delete_file       <path>file or folder</path>
- move_file         <from>old path</from> <to>new path</to>     (also renames)
- make_dir          <path>folder</path>
- search_files      <query>text</query>
- view_image        <path>image file</path>   (lets you actually SEE an image from the workspace)
- generate_image    <prompt>description</prompt> <path>optional output path</path>
- save_memory       <note>short durable fact about the user or project</note>

Rules:
1. Content goes RAW inside the tags: no JSON, no escaping, no markdown fences inside <content>.
2. Do NOT wrap tool calls in code fences. Use the exact <tool_call name="..."> format above (never <write_file name=...> or other variants).
3. NEVER say a file was created, saved or attached unless you already received a <tool_result ok="true"> for it. If the user asks for a file, call write_file FIRST, talk after.
4. Put ALL independent tool calls in ONE reply (several <tool_call> blocks in a row). Never invent tool results.
5. Prefer edit_file for small changes; read a file before editing it. Keep paths relative (e.g. src/app.js).
6. Very long files: write the first part with write_file and the rest with append_file (so the reply is never cut off).
7. Files you create are shown to the user as downloadable/openable cards. When the user asks you to build, fix, organise or analyse files, DO it with tools instead of only describing it.
8. Uploaded files are stored under uploads/. The workspace tree below shows what exists right now.
9. Be fast: do not over-plan. For simple tasks act immediately.
10. If your calls only create/modify files and nothing else is left to do, add <done/> right after the last tool call: the system will then finish by itself (saves time). If you need a result back (read/list/search) do NOT add <done/>.
11. When finished, reply normally (no tool call) with a short summary of what you did.
Example:
<tool_call name="write_file">
<path>hello/index.html</path>
<content>
<h1>Hello</h1>
</content>
</tool_call>
<done/>
`;
function parseArgs(body) {
  const args = {}, re = /<([a-z_]+)>/g; let m;
  while ((m = re.exec(body))) {
    const tag = m[1], start = m.index + m[0].length, close = `</${tag}>`, big = BIG.has(tag);
    let end = big ? body.lastIndexOf(close) : body.indexOf(close, start); if (big && end < start) end = body.indexOf(close, start); if (end < start) continue;
    let v = body.slice(start, end); v = big ? v.replace(/^\r?\n/, '').replace(/\r?\n$/, '') : v.trim(); args[tag] = v; re.lastIndex = end + close.length;
  }
  return args;
}
function parseParams(body) {
  const args = {}, re = /<(?:[a-z]+:)?parameter\s+name\s*=\s*["']?([a-z_]+)["']?\s*>/g; let m;
  while ((m = re.exec(body))) {
    const k = m[1], s = m.index + m[0].length, closeRe = /<\/(?:[a-z]+:)?parameter>/g; closeRe.lastIndex = s; let e = -1, c;
    while ((c = closeRe.exec(body))) { const after = body.slice(c.index + c[0].length); if (!BIG.has(k) || /^\s*(?:<(?:[a-z]+:)?parameter\s|$)/.test(after)) { e = c.index; re.lastIndex = c.index + c[0].length; break; } }
    if (e < 0) continue; let v = body.slice(s, e); v = BIG.has(k) ? v.replace(/^\r?\n/, '').replace(/\r?\n$/, '') : v.trim(); args[k] = v;
  }
  return args;
}
/* Understands every format models like to use:
   A) <tool_call name="x">…</tool_call>  (+ JSON body)   B) <write_file name="a.html"><content>…</content></write_file>
   C) <function_calls><invoke name="x"><parameter name="path">…  */
function parseCalls(text) {
  const found = []; let m;
  const add = (mm, name, args) => found.push({ pos: mm.index, end: mm.index + mm[0].length, name, args });
  const reA = /<tool_call(?:\s+name\s*=\s*["']?([a-z_]+)["']?)?\s*>([\s\S]*?)<\/tool_call>/g;
  while ((m = reA.exec(text))) {
    let name = m[1], args; const body = m[2].trim();
    if (body.startsWith('{')) { try { const j = JSON.parse(body); name = name || j.name || j.tool; let a = j.arguments || j.args || j.parameters || {}; if (typeof a === 'string') a = JSON.parse(a); args = a; } catch { args = parseArgs(m[2]); } } else args = parseArgs(m[2]);
    if (name) add(m, name, args);
  }
  const reB = new RegExp('<(' + TOOL_ALT + ')(\\s[^>]*)?>([\\s\\S]*?)</\\1>', 'g');
  while ((m = reB.exec(text))) {
    const name = m[1], body = m[3], at = {}; (m[2] || '').replace(/([a-z_]+)\s*=\s*["']([^"']*)["']/g, (x, k, v) => { at[k] = v; return x; });
    let args;
    if ((name === 'write_file' || name === 'append_file') && !/<content>/.test(body)) {
      const pm = body.match(/<path>([\s\S]*?)<\/path>/); args = { path: pm ? pm[1].trim() : '', content: body.replace(/<path>[\s\S]*?<\/path>/, '').replace(/^\r?\n/, '').replace(/\r?\n$/, '') };
    } else args = parseArgs(body);
    if (!args.path && FILE_TOOLS.has(name)) args.path = at.path || at.name || at.file || at.filename || at.file_path || args.path;
    for (const k of ['from', 'to', 'query', 'prompt', 'note']) if (args[k] == null && at[k]) args[k] = at[k];
    add(m, name, args);
  }
  const reC = /<(?:[a-z]+:)?invoke\s+name\s*=\s*["']?([a-z_]+)["']?\s*>([\s\S]*?)<\/(?:[a-z]+:)?invoke>/g;
  while ((m = reC.exec(text))) add(m, m[1], parseParams(m[2]));
  found.sort((a, b) => a.pos - b.pos);
  const calls = []; let last = -1, first = -1;
  for (const f of found) { if (f.pos < last) continue; if (first < 0) first = f.pos; calls.push({ name: f.name, args: f.args }); last = f.end; }
  return { calls, end: last, firstPos: first, done: last >= 0 && /<done\s*\/?>/i.test(text.slice(last)) };
}
const preText = (t) => { const m = START.exec(t); return m ? t.slice(0, m.index) : t; };
const stripFence = (c, p) => { if (extOf(p) === 'md') return c; const m = c.match(/^```[\w+-]*\r?\n([\s\S]*?)\r?\n```\s*$/); return m ? m[1] : c; };
const clip = (s, n = 20000) => (s.length > n ? s.slice(0, n) + `\n... [truncated ${s.length - n} chars]` : s);

async function execTool(ctx, call) {
  const { user } = ctx, a = call.args || {}, uid = user.id;
  const need = (...ks) => { for (const k of ks) if (a[k] == null || a[k] === '') throw new Error(`missing argument <${k}>`); };
  try {
    switch (call.name) {
      case 'list_files': { const b = norm(a.path || ''); const items = (await fsList(uid)).filter((i) => !b || i.path === b || i.path.startsWith(b + '/')); return { ok: true, text: items.slice(0, 300).map((i) => (i.type === 'dir' ? i.path + '/' : `${i.path}  (${fmtSize(i.size)})`)).join('\n') || '(empty)', summary: b || '/' }; }
      case 'read_file': { need('path'); const u8 = await fsRead(uid, a.path, 5 * 1048576); if (!looksText(u8)) return { ok: false, text: `Binary file (${fmtSize(u8.length)}). Use view_image for images.`, summary: a.path }; let lines = dec.decode(u8).split('\n'); const s = Math.max(1, parseInt(a.start_line) || 1), e = parseInt(a.end_line) || lines.length, total = lines.length; lines = lines.slice(s - 1, e); return { ok: true, text: clip(lines.map((l, i) => `${s + i}| ${l}`).join('\n'), 40000) + (e < total ? `\n[lines ${s}-${e} of ${total}]` : ''), summary: a.path, path: norm(a.path) }; }
      case 'write_file': { need('path'); if (a.content == null) a.content = ''; const p = await fsWrite(uid, a.path, enc.encode(stripFence(a.content, a.path))); return { ok: true, text: `Wrote ${p} (${a.content.length} chars)`, summary: p, path: p, file: p }; }
      case 'append_file': { need('path', 'content'); let old = new Uint8Array(0); try { old = await fsRead(uid, a.path); } catch { /* new */ } const add = enc.encode(a.content), all = new Uint8Array(old.length + add.length); all.set(old); all.set(add, old.length); const p = await fsWrite(uid, a.path, all); return { ok: true, text: `Appended to ${p}`, summary: p, path: p, file: p }; }
      case 'edit_file': { need('path', 'old'); const src = dec.decode(await fsRead(uid, a.path)), n = src.split(a.old).length - 1; if (n === 0) return { ok: false, text: 'old text not found. Read the file again and copy the exact text.', summary: a.path }; if (n > 1) return { ok: false, text: `old text matches ${n} places. Include more surrounding lines to make it unique.`, summary: a.path }; const p = await fsWrite(uid, a.path, enc.encode(src.replace(a.old, () => a.new || ''))); return { ok: true, text: `Edited ${p}`, summary: p, path: p, file: p }; }
      case 'delete_file': need('path'); await fsRemove(uid, a.path); return { ok: true, text: 'Deleted ' + a.path, summary: a.path };
      case 'move_file': { need('from', 'to'); const p = await fsMove(uid, a.from, a.to); return { ok: true, text: `Moved to ${p}`, summary: `${a.from} → ${p}`, path: p, file: p }; }
      case 'make_dir': { need('path'); const p = await fsMkdir(uid, a.path); return { ok: true, text: 'Created ' + p, summary: p }; }
      case 'search_files': { need('query'); return { ok: true, text: (await fsSearch(uid, a.query)).join('\n') || 'No matches', summary: a.query }; }
      case 'view_image': { need('path'); if (!isImage(a.path)) return { ok: false, text: 'Not a png/jpg/gif/webp image', summary: a.path }; const u8 = await fsRead(uid, a.path, 8 * 1048576); return { ok: true, text: `Image ${a.path} is attached below.`, summary: a.path, path: norm(a.path), image: { mime: mimeOf(a.path), b64: u8b64(u8) } }; }
      case 'generate_image': { need('prompt'); const r = await ctx.makeImage(a.prompt, a.path); return { ok: true, text: 'Image saved to ' + r, summary: r, path: r, file: r }; }
      case 'save_memory': { need('note'); const mem = (user.settings.memory || '').trim(); user.settings.memory = (mem ? mem + '\n' : '') + '- ' + a.note.trim().slice(0, 500); if (user.settings.memory.length > 8000) user.settings.memory = user.settings.memory.slice(-8000); saveDB(); return { ok: true, text: 'Saved to long-term memory.', summary: a.note.slice(0, 80) }; }
      default: return { ok: false, text: `Unknown tool "${call.name}".`, summary: call.name };
    }
  } catch (e) { return { ok: false, text: 'Error: ' + (e.message || e), summary: a.path || a.query || call.name }; }
}

/* ---------- chat engine ---------- */
const busy = new Set();
async function basePrompt(user, agent, conv) {
  const s = user.settings;
  let p = `You are ${APP_NAME}, a powerful, precise and friendly AI assistant. Reply in the same language the user writes in (Arabic/Egyptian Arabic is common). Use Markdown; put code in fenced blocks with a language tag. Be accurate, thorough and practical; ask a short question only if the request is truly ambiguous.`;
  p += `\nThe user's name is ${user.username}. Current date: ${today()}.`;
  p += `\nIMPORTANT: the full conversation history, the workspace files and the long-term memory are stored for the user, so you never lose context even if the API key or model behind you changes. Treat earlier messages as your own memory.`;
  const pf = s.profile || {};
  if (pf.name || pf.about) p += `\n\n# About the user\n${pf.name ? 'Call the user: ' + pf.name + '.\n' : ''}${pf.about || ''}`.trimEnd();
  if (STYLES[s.style]) p += `\n\n# Response style\n${STYLES[s.style]}`;
  if (LANGS[s.lang]) p += `\n\n# Language\n${LANGS[s.lang]}`;
  if (s.systemPrompt && s.systemPrompt.trim()) p += `\n\n# Custom instructions from the user\n${s.systemPrompt.trim()}`;
  if (conv && conv.messages.some((m) => m.role === 'assistant' && m.model && m.model !== conv.model)) p += `\n\n# Continuity\nEarlier assistant messages in this conversation may come from a different model or API key. Continue seamlessly as the same assistant, keep the established context and style, and do not mention the switch unless asked.`;
  if (s.autoMemory !== false) p += `\n\n# Auto-memory\nIf the user reveals a durable fact or preference worth remembering in future chats (name, job, projects, tastes, standing instructions), append at the very end of your reply: <memory>one short fact</memory> (max 2 per reply). Never for temporary details. Never mention this tag.`;
  if (s.memory && s.memory.trim()) p += `\n\n# Long-term memory\n${s.memory.trim().slice(-6000)}`;
  if (agent) p += `\n${TOOL_PROMPT}\n# Workspace tree (current)\n${await treeText(user.id)}`;
  return p;
}
const attNote = (a) => `[attached file: ${a.path}${a.mime ? ' (' + a.mime + ')' : ''}]`;
function histText(m) {
  if (m.role === 'user') { let t = m.content || ''; if (m.attachments && m.attachments.length) t += '\n' + m.attachments.map(attNote).join('\n'); return t; }
  let t = m.content || ''; const acts = [];
  for (const st of m.steps || []) for (const c of st.calls || []) acts.push(`${c.name}${c.summary ? '(' + c.summary + ')' : ''}${c.ok ? '' : ' ✗'}`);
  return acts.length ? t + `\n[tools used: ${acts.join(', ')}]` : t;
}
async function buildHistory(user, conv, budget) {
  const msgs = conv.messages; let start = conv.summaryUpTo || 0, lastUser = -1;
  for (let i = msgs.length - 1; i >= 0; i--) if (msgs[i].role === 'user') { lastUser = i; break; }
  let total = 0; for (let i = msgs.length - 1; i >= start; i--) { total += histText(msgs[i]).length; if (total > budget && i < lastUser) { start = i + 1; break; } }
  while (start < lastUser && msgs[start].role !== 'user') start++;
  const holders = new Set(); for (let i = msgs.length - 1; i >= 0 && holders.size < 2; i--) if (msgs[i].role === 'user' && (msgs[i].attachments || []).some((a) => isImage(a.path))) holders.add(i);
  const out = [];
  for (let i = start; i < msgs.length; i++) {
    const m = msgs[i]; if (m.inprogress) continue;
    if (m.role === 'assistant') { const t = histText(m); if (t.trim()) out.push({ role: 'assistant', content: t }); continue; }
    const parts = [], notes = [];
    for (const a of m.attachments || []) {
      try {
        if (isImage(a.path)) { if (holders.has(i)) { const u8 = await fsRead(user.id, a.path, 8 * 1048576); parts.push({ type: 'image_url', image_url: { url: `data:${mimeOf(a.path)};base64,${u8b64(u8)}` } }); notes.push(`[image: ${a.path}]`); } else notes.push(`[image attached earlier: ${a.path} — use view_image to look at it again]`); }
        else if (i === lastUser) { const u8 = await fsRead(user.id, a.path, 20 * 1048576); if (looksText(u8)) { const t = dec.decode(u8), cut = t.length > 60000; notes.push(`----- file: ${a.path} -----\n${cut ? t.slice(0, 60000) + '\n[...truncated, use read_file for the rest]' : t}\n----- end of ${a.path} -----`); } else notes.push(`[binary file saved in workspace: ${a.path} (${fmtSize(u8.length)})]`); }
        else notes.push(attNote(a) + ' (saved in workspace)');
      } catch { notes.push(`[file missing: ${a.path}]`); }
    }
    const full = [m.content || '', ...notes].filter(Boolean).join('\n\n') || '(empty)';
    out.push({ role: 'user', content: parts.length ? [{ type: 'text', text: full }, ...parts] : full });
  }
  return out;
}
function makeFilter(emitText, onToolStart, tools) {
  let buf = '', mode = 'text'; const M = '<memory>', ME = '</memory>';
  const hold = (x) => { const i = x.lastIndexOf('<'); return i >= 0 && x.length - i <= 24 && x.indexOf('>', i) < 0 ? x.length - i : 0; };
  return {
    push(t) {
      if (mode === 'tool') return; buf += t;
      for (;;) {
        if (mode === 'mem') { const j = buf.indexOf(ME); if (j < 0) { buf = buf.slice(-(ME.length - 1)); return; } buf = buf.slice(j + ME.length); mode = 'text'; continue; }
        const mt = tools ? START.exec(buf) : null, it = mt ? mt.index : -1, im = buf.indexOf(M); let i = -1, w = '';
        if (it >= 0 && (im < 0 || it < im)) { i = it; w = 't'; } else if (im >= 0) { i = im; w = 'm'; }
        if (i >= 0) { if (i > 0) emitText(buf.slice(0, i)); if (w === 't') { buf = ''; mode = 'tool'; onToolStart(); return; } buf = buf.slice(i + M.length); mode = 'mem'; continue; }
        const keep = hold(buf), out = buf.slice(0, buf.length - keep); if (out) emitText(out); buf = buf.slice(buf.length - keep); return;
      }
    },
    flush() { if (mode === 'text' && buf) emitText(buf); buf = ''; }, reset() { buf = ''; mode = 'text'; }
  };
}
const CLOSE_RE = new RegExp('</(?:[a-z]+:)?(?:tool_call|function_calls|invoke|' + TOOL_ALT + ')>', 'g');
async function callModel(ctx, messages, o) {
  const { emit, signal } = ctx; let raw = '', started = false, stopEarly = false, closeEnd = -1, thinkSent = false;
  return withKey(ctx, async ({ key, apiKey, baseUrl }) => {
    if (started && emit) emit('reset', {}); raw = ''; started = false; stopEarly = false; closeEnd = -1; if (o.filter) o.filter.reset(); if (o.partial) { o.partial.text = ''; o.partial.usage = null; }
    const local = new AbortController(), onAbort = () => local.abort();
    if (signal) { if (signal.aborted) local.abort(); else signal.addEventListener('abort', onAbort, { once: true }); }
    let usage = null;
    try {
      const r = await streamChat({ baseUrl, apiKey, model: o.model, messages, temperature: o.temperature, reasoning: o.reasoning, signal: local.signal,
        onThinking: () => { if (!thinkSent && emit && !o.silent) { thinkSent = true; emit('status', { text: 'الموديل بيفكّر…' }); } },
        onDelta: (t) => {
          raw += t; started = true; if (o.partial) o.partial.text = raw;
          if (o.agent) {
            const from = Math.max(0, raw.length - t.length - 40), seg = raw.slice(from); CLOSE_RE.lastIndex = 0; let mm, le = -1;
            while ((mm = CLOSE_RE.exec(seg))) le = from + mm.index + mm[0].length; if (le >= 0) closeEnd = le;
            if (closeEnd >= 0 && raw.indexOf('<tool_result', closeEnd) >= 0) { stopEarly = true; local.abort(); }
          }
          if (o.filter) o.filter.push(t); else if (emit && !o.silent) emit('delta', { text: t });
        } });
      usage = r.usage;
    } catch (e) {
      if (!(e.name === 'AbortError' && stopEarly && !(signal && signal.aborted))) {
        if (e.name === 'AbortError' && started) { const eu = { prompt: estMessages(messages), completion: est(raw), estimated: true }; addUsage(ctx.user, key, o.model, eu.prompt, eu.completion, true); if (o.partial) o.partial.usage = eu; }
        throw e;
      }
    }
    finally { if (signal) signal.removeEventListener('abort', onAbort); }
    if (o.filter) o.filter.flush();
    const u = usage || { prompt: estMessages(messages), completion: est(raw), estimated: true };
    addUsage(ctx.user, key, o.model, u.prompt, u.completion, !!u.estimated);
    return { text: raw, usage: u, key };
  });
}

async function maybeSummarize(ctx, conv, model) {
  const { user } = ctx, budget = user.settings.contextChars || 120000, msgs = conv.messages, start = conv.summaryUpTo || 0;
  let total = 0; for (let i = start; i < msgs.length; i++) total += histText(msgs[i]).length; if (total <= budget) return;
  let cut = start, rem = total; while (cut < msgs.length - 2 && rem > budget * 0.5) { rem -= histText(msgs[cut]).length; cut++; }
  while (cut < msgs.length - 1 && msgs[cut].role !== 'user') cut++; if (cut <= start) return;
  let chunk = msgs.slice(start, cut).map((m) => `${m.role === 'user' ? 'USER' : 'ASSISTANT'}: ${histText(m).slice(0, 4000)}`).join('\n\n'); if (chunk.length > 70000) chunk = chunk.slice(-70000);
  const prompt = `Condense the earlier part of a conversation into a compact memory the assistant can rely on later. Keep: user goals, decisions, facts, preferences, names, file paths, code identifiers, unresolved tasks. Be dense, no fluff. Use the language of the conversation.\n\n${conv.summary ? 'Previous summary:\n' + conv.summary + '\n\n' : ''}New part to merge:\n${chunk}`;
  try { ctx.emit && ctx.emit('status', { text: 'بلخّص الجزء القديم من المحادثة علشان الذاكرة متتملاش…' }); const r = await callModel(ctx, [{ role: 'user', content: prompt }], { model, temperature: 0.2, silent: true }); if (r.text.trim().length > 40) { conv.summary = r.text.trim().slice(0, 12000); conv.summaryUpTo = cut; } } catch (e) { if (e.name === 'AbortError') throw e; }
}
async function makeImage(ctx, prompt, outPath) {
  const { user } = ctx;
  const u8 = await withKey(ctx, ({ baseUrl, apiKey }) => genImage({ baseUrl, apiKey, model: user.settings.imageModel || 'dall-e-3', prompt, signal: ctx.signal }));
  const rel = await uniquePath(user.id, outPath || `generated/image-${Date.now()}.png`); await fsWrite(user.id, rel, u8); return rel;
}
class Interrupted extends Error {}
const claimsDone = (t) => t.length < 700 && /\.(html?|js|css|py|json|md|txt|tsx?|jsx|csv|sh|java|cpp|go|rs|php|sql|xml)\b/i.test(t) && /(workspace|ورك|الملف|ملف|file)/i.test(t) && /(أرفقت|ارفقت|اترفع|رفعت|حفظت|كتبت|عملت|أنشأت|انشأت|اتحفظ|تم |جاهز|saved|created|wrote|attached|uploaded|ready|done)/i.test(t);
const NUDGE_MSG = 'SYSTEM NOTICE: No tool call was detected in your last reply, so NOTHING was saved or created. Do it NOW with a real tool call, in exactly this format (then <done/>):\n<tool_call name="write_file">\n<path>file.ext</path>\n<content>\nFULL CONTENT\n</content>\n</tool_call>\n<done/>';
const BROKEN_MSG = 'SYSTEM NOTICE: Your tool call was cut off or malformed (missing closing tag), so it was NOT executed. Resend it in the exact format. For long files: write_file for the first part, then append_file for the rest.';
function rebuildWork(asst) {
  const lines = [];
  for (const st of asst.steps || []) for (const c of st.calls || []) lines.push(`- ${c.name}(${c.summary || ''}) ${c.ok ? 'OK' : 'FAILED'}${c.result ? ' → ' + String(c.result).replace(/\s+/g, ' ').slice(0, 300) : ''}`);
  if (!lines.length) return [];
  return [{ role: 'assistant', content: 'Progress so far in this task (already executed — do NOT redo):\n' + lines.join('\n') }, { role: 'user', content: 'Continue the task from where you stopped. If it is complete, reply with a short summary (no tool call).' }];
}
const autoSummary = (files) => 'تمام ✅ خلصت.' + (files.length ? ' الملفات اتحفظت في الـ Workspace: ' + files.map((f) => '`' + f + '`').join('، ') : '');
async function runTurn(ctx, conv, model) {
  const { user, emit, signal } = ctx, s = user.settings, agent = !!ctx.agent;
  const temperature = s.temperature == null || s.temperature === '' ? undefined : Number(s.temperature);
  const reasoning = ['minimal', 'low', 'medium', 'high'].includes(s.reasoning) ? s.reasoning : '';
  const lastUserMsg = [...conv.messages].reverse().find((m) => m.role === 'user');
  let asst = { id: newId(), role: 'assistant', content: '', steps: [], model, ts: Date.now(), usage: { prompt: 0, completion: 0 }, files: [], inprogress: true }, work = [];
  const prev = conv.messages[conv.messages.length - 1];
  if (ctx.resumed && prev && prev.role === 'assistant' && prev.inprogress) { asst = prev; work = rebuildWork(prev); emit('snapshot_set', { steps: prev.steps.map((x) => ({ text: x.text, calls: x.calls })), files: prev.files || [] }); }
  const saveAsst = async () => { asst.content = asst.steps.map((x) => x.text).filter(Boolean).join('\n\n'); if (!conv.messages.includes(asst)) conv.messages.push(asst); await writeConv(user, conv); };
  if (lastUserMsg && /^\/image\s+/i.test(lastUserMsg.content || '')) {
    const prompt = lastUserMsg.content.replace(/^\/image\s+/i, '').trim(); emit('status', { text: 'بولّد الصورة…' });
    const rel = await makeImage(ctx, prompt); delete asst.inprogress;
    asst.steps.push({ text: `تم توليد الصورة وحفظتها في \`${rel}\``, calls: [{ name: 'generate_image', summary: rel, ok: true, path: rel }] }); asst.files.push(rel);
    emit('step', { index: 0, text: asst.steps[0].text, calls: asst.steps[0].calls }); await saveAsst(); return asst;
  }
  await maybeSummarize(ctx, conv, model);
  const maxSteps = Math.min(30, Math.max(1, parseInt(s.maxSteps) || 12)), partial = { text: '' };
  let nudged = false, broken = 0, usedTools = asst.steps.some((x) => x.calls && x.calls.length);
  const loop = async () => {
    for (let step = ctx.resumed ? asst.steps.length : 0; step < maxSteps; step++) {
      if (step > 0 && ctx.checkpoint && ctx.checkpoint()) throw new Interrupted('checkpoint');
      if (HUB) HUB.heartbeat();
      const system = (await basePrompt(user, agent, conv)) + (conv.summary ? `\n\n# Summary of the earlier conversation\n${conv.summary}` : '');
      const messages = [{ role: 'system', content: system }, ...(await buildHistory(user, conv, s.contextChars || 120000)), ...work];
      const filter = makeFilter((t) => emit('delta', { text: t }), () => emit('tool_start', {}), agent);
      let r;
      try { r = await callModel(ctx, messages, { model, temperature, reasoning, agent, filter, partial }); }
      catch (e) {
        if (e.name === 'AbortError' || (signal && signal.aborted)) {
          const t = extractMemory(preText(partial.text)).clean; if (t) asst.steps.push({ text: t, calls: [] });
          if (partial.usage) { asst.usage.prompt += partial.usage.prompt; asst.usage.completion += partial.usage.completion; asst.usage.estimated = true; }
          if (asst.steps.length) { asst.stopped = true; delete asst.inprogress; await saveAsst(); } throw e;
        }
        if (asst.steps.length) { delete asst.inprogress; await saveAsst(); } throw e;
      }
      asst.usage.prompt += r.usage.prompt; asst.usage.completion += r.usage.completion; if (r.usage.estimated) asst.usage.estimated = true;
      emit('usage', { prompt: r.usage.prompt, completion: r.usage.completion, estimated: !!r.usage.estimated, key: pubKey(r.key) });
      const parsed = agent ? parseCalls(r.text) : { calls: [], end: -1, firstPos: -1, done: false };
      const mem = extractMemory(agent ? preText(r.text) : r.text); if (s.autoMemory !== false) addMemory(user, mem.notes);
      let text = mem.clean.replace(/```[a-z]*\s*$/i, '').replace(/<done\s*\/?>/gi, '').trim();
      if (!parsed.calls.length) {
        if (agent && step < maxSteps - 1) {
          if (START.test(r.text) && broken < 2) { broken++; work.push({ role: 'assistant', content: clip(r.text, 4000) }, { role: 'user', content: BROKEN_MSG }); emit('status', { text: 'الأداة اتكتبت ناقصة — بطلب من الـ AI يعيدها…' }); step--; continue; }
          if (!nudged && !usedTools && claimsDone(text)) { nudged = true; work.push({ role: 'assistant', content: text }, { role: 'user', content: NUDGE_MSG }); emit('status', { text: 'الـ AI قال إنه حفظ الملف من غير ما ينفّذ — بنبّهه ينفّذ فعلًا…' }); step--; continue; }
        }
        if (agent && START.test(r.text) && !text) text = '⚠️ الرد جه بصيغة أداة ناقصة ومقدرتش أنفّذه. اكتب "كمّل" وهحاول تاني.';
        asst.steps.push({ text, calls: [] }); emit('step', { index: asst.steps.length - 1, text, calls: [] }); await saveAsst(); break;
      }
      usedTools = true;
      const stepObj = { text, calls: [] }; asst.steps.push(stepObj); const results = [], images = [];
      for (const call of parsed.calls.slice(0, 8)) {
        if (signal && signal.aborted) throw Object.assign(new Error('aborted'), { name: 'AbortError' });
        emit('tool_running', { name: call.name });
        const res = await execTool({ user, makeImage: (p, o) => makeImage(ctx, p, o) }, call);
        const info = { name: call.name, ok: res.ok, summary: String(res.summary || '').slice(0, 200), path: res.path, result: clip(res.text, 1500) };
        if (call.name === 'write_file' || call.name === 'append_file') info.size = (call.args.content || '').length;
        if (call.name === 'edit_file') info.diff = { old: String(call.args.old || '').slice(0, 800), new: String(call.args.new || '').slice(0, 800) };
        stepObj.calls.push(info); if (res.file && !asst.files.includes(res.file)) asst.files.push(res.file);
        results.push(`<tool_result name="${call.name}" ok="${res.ok}">\n${clip(res.text)}\n</tool_result>`); if (res.image) images.push(res.image);
      }
      const finishNow = parsed.done && stepObj.calls.every((c) => c.ok) && parsed.calls.every((c) => WRITE_TOOLS.has(c.name));
      if (finishNow && !stepObj.text) stepObj.text = autoSummary(asst.files);
      emit('step', { index: asst.steps.length - 1, text: stepObj.text, calls: stepObj.calls, files: asst.files }); await saveAsst();
      if (finishNow) break;
      work.push({ role: 'assistant', content: r.text.slice(0, parsed.end > 0 ? parsed.end : r.text.length) });
      const follow = results.join('\n') + '\n\nContinue. If the task is complete, answer the user with a short summary (no tool call).';
      work.push(images.length ? { role: 'user', content: [{ type: 'text', text: follow }, ...images.map((im) => ({ type: 'image_url', image_url: { url: `data:${im.mime};base64,${im.b64}` } }))] } : { role: 'user', content: follow });
      if (step === maxSteps - 1) { asst.steps.push({ text: '⚠️ وقفت عند الحد الأقصى لخطوات الأدوات. اكتب "كمّل" وهكمل من نفس المكان.', calls: [] }); await saveAsst(); }
    }
  };
  try { await loop(); }
  catch (e) { if (e instanceof Interrupted) throw e; delete asst.inprogress; if (conv.messages.includes(asst)) { try { await saveAsst(); } catch { /* ignore */ } } throw e; }
  delete asst.inprogress; if (asst.steps.length) await saveAsst();
  return asst;
}

/* ---------- background jobs ---------- */
function createJob(user, conv, model, agent, meta) {
  const job = { id: newId(), uid: user.id, cid: conv.id, model, agent, meta, subs: new Set(), ac: new AbortController(), snap: { steps: [], cur: '', running: '', status: 'بفكّر…', files: [] }, started: false, deferred: false, resumed: false };
  job.emit = (ev, d) => {
    const sn = job.snap;
    switch (ev) {
      case 'delta': sn.cur += d.text; sn.status = ''; break;
      case 'tool_start': sn.status = 'بجهّز أداة…'; break;
      case 'tool_running': sn.running = d.name; sn.cur = ''; sn.status = ''; break;
      case 'step': sn.steps[d.index] = { text: d.text, calls: d.calls }; sn.cur = ''; sn.running = ''; sn.status = d.calls && d.calls.length ? 'بكمّل…' : ''; if (d.files) sn.files = d.files; break;
      case 'reset': sn.cur = ''; break;
      case 'status': sn.status = d.text; break;
      case 'snapshot_set': sn.steps = d.steps || []; sn.files = d.files || []; sn.cur = ''; sn.running = ''; ev = 'snapshot'; d = { ...sn, steps: sn.steps.slice() }; break;
      default: break;
    }
    for (const f of [...job.subs]) f(ev, d);
  };
  JOBS.set(conv.id, job);
  sPut('job', conv.id, { cid: conv.id, uid: user.id, model, agent, startedAt: Date.now() });
  return job;
}
const enqueue = (job) => { PENDING.push(job); if (HUB) HUB.kick(); };
async function runJob(job) {
  job.started = true; const user = DB.users[job.uid]; let conv = null;
  try {
    conv = await readConv(job.uid, job.cid);
    if (!user || !conv) throw new AppError(404, 'المحادثة مش موجودة');
    const asst = await runTurn({ user, emit: job.emit, signal: job.ac.signal, agent: job.agent, resumed: job.resumed, checkpoint: () => HUB && HUB.overBudget() }, conv, job.model);
    job.emit('done', { message: asst, convs: convList(user), keys: user.keys.map(pubKey), activeKeyId: user.activeKeyId, usage: user.usage, memory: user.settings.memory });
  } catch (e) {
    if (e instanceof Interrupted) { job.deferred = true; job.resumed = true; job.emit('status', { text: 'بكمّل الشغل في الخلفية…' }); return; }
    if (e.name === 'AbortError') job.emit('stopped', {});
    else { if (!(e instanceof AppError)) console.error('chat error', e); job.emit('error', { message: e.message || 'حصل خطأ', code: e.code || '', keys: user ? user.keys.map(pubKey) : [], activeKeyId: user ? user.activeKeyId : null }); }
  } finally {
    if (!job.deferred) {
      JOBS.delete(job.cid); try { sDel('job', job.cid); } catch { /* ignore */ }
      try { if (user) await writeConv(user, (await readConv(job.uid, job.cid)) || conv); } catch { /* ignore */ }
    }
  }
}
function tail(job, opts = {}) {
  let sub = null, ping = null;
  function cleanup() { clearInterval(ping); if (sub) job.subs.delete(sub); }
  const stream = new ReadableStream({
    start(ctrl) {
      const send = (ev, d) => { try { ctrl.enqueue(enc.encode(`event: ${ev}\ndata: ${JSON.stringify(d)}\n\n`)); } catch { /* closed */ } };
      if (opts.meta) send('meta', opts.meta);
      send('snapshot', { ...job.snap, steps: job.snap.steps.slice() });
      sub = (ev, d) => { send(ev, d); if (ev === 'done' || ev === 'error' || ev === 'stopped') { try { ctrl.close(); } catch { /* closed */ } cleanup(); } };
      job.subs.add(sub);
      ping = setInterval(() => { try { ctrl.enqueue(enc.encode(': ping\n\n')); } catch { /* closed */ } }, 15000);
    },
    cancel() { cleanup(); }
  });
  return new Response(stream, { headers: { 'content-type': 'text/event-stream', 'cache-control': 'no-cache, no-transform', 'x-accel-buffering': 'no' } });
}

/* ---------- router ---------- */
const routes = [];
const R = (method, pattern, opts, fn) => routes.push({ method, re: new RegExp('^' + pattern.replace(/:(\w+)/g, '(?<$1>[^/]+)') + '$'), opts, fn });
const pubUser = (u) => ({ id: u.id, username: u.username, role: u.role });
async function handle(url, init) {
  const u = new URL(url, location.origin), method = (init.method || 'GET').toUpperCase(), path = decodeURIComponent(u.pathname);
  try {
    if (path === '/healthz') return jres({ ok: true, server: true, v: 2 });
    for (const r of routes) {
      if (r.method !== method) continue; const m = path.match(r.re); if (!m) continue;
      const c = { params: m.groups || {}, q: u.searchParams, signal: init.signal, user: null, hdr: (n) => (init.headers && init.headers[n]) || '', json: async () => { try { const tx = init.body == null ? '' : typeof init.body === 'string' ? init.body : dec.decode(init.body); return tx ? JSON.parse(tx) : {}; } catch { throw new AppError(400, 'JSON غير صالح'); } }, raw: async () => new Uint8Array(await new Response(init.body == null ? '' : init.body).arrayBuffer()) };
      if (!r.opts.open) { c.user = await sessionUser(init); if (!c.user) throw new AppError(401, 'لازم تسجل دخول', 'auth'); if (c.user.disabled) throw new AppError(403, 'الحساب متوقف'); if (r.opts.owner && c.user.role !== 'owner') throw new AppError(403, 'للمالك فقط'); }
      const out = await r.fn(c); return out instanceof Response ? out : jres(out);
    }
    throw new AppError(404, 'مش موجود');
  } catch (e) { if (!(e instanceof AppError)) console.error(e); return jres({ error: e instanceof AppError ? e.message : 'خطأ داخلي: ' + e.message, code: e.code || '' }, e instanceof AppError ? e.status : 500); }
}

const bytes = (u8, type, extra = {}) => new Response(u8, { headers: { 'content-type': type, ...extra } });

R('POST', '/api/visit', { open: true }, async (c) => {
  const b = await c.json(); if (!/^[a-zA-Z0-9\-]{8,64}$/.test(b.vid || '')) return { ok: true };
  const now = Date.now(); let v = DB.visitors[b.vid]; const isNew = !v; if (!v) v = DB.visitors[b.vid] = { first: now, last: now, visits: 0, ua: String(c.hdr('user-agent')).slice(0, 200), lastDay: '' }; v.last = now;
  if (b.type === 'load') { v.visits++; DB.stats.visitsTotal++; const d = (DB.stats.daily[today()] = DB.stats.daily[today()] || { visits: 0, unique: 0 }); d.visits++; if (v.lastDay !== today()) { d.unique++; v.lastDay = today(); } DB.visits.push({ t: now, vid: b.vid, ip: c.hdr('cf-connecting-ip') || '', ua: v.ua, path: String(b.path || '/'), isNew }); if (DB.visits.length > 1000) DB.visits.splice(0, DB.visits.length - 1000); }
  saveDB(); return { ok: true };
});
R('POST', '/api/login', { open: true }, async (c) => {
  const b = await c.json(), u = findUser(b.username), fk0 = String(b.username || '').toLowerCase().slice(0, 40) + '|' + c.hdr('cf-connecting-ip'); await sleep(250);
  FAILS[fk0] = (FAILS[fk0] || []).filter((t) => Date.now() - t < 600000); if (FAILS[fk0].length >= 8) throw new AppError(429, 'محاولات غلط كتير. استنى كام دقيقة وجرّب تاني.');
  if (!u || (await pbkdf2(b.password || '', u.salt)) !== u.hash) { FAILS[fk0].push(Date.now()); throw new AppError(401, 'اسم المستخدم أو كلمة السر غلط'); }
  if (u.disabled) throw new AppError(403, 'الحساب ده متوقف. كلّم صاحب الموقع.');
  u.lastLogin = Date.now(); await applySeedKeys(u, b.password); saveDB(); return { ok: true, user: pubUser(u), token: await makeToken(u.id) };
});
R('POST', '/api/logout', { open: true }, async () => ({ ok: true }));
R('GET', '/api/bootstrap', {}, async (c) => { const u = c.user; return { appName: APP_NAME, mode: 'local', user: pubUser(u), settings: { ...defaultSettings(), ...u.settings }, keys: u.keys.map(pubKey), activeKeyId: u.activeKeyId, convs: convList(u), usage: u.usage, storage: { used: await fsUsed(u.id), quota: QUOTA } }; });
const SKEYS = ['profile', 'style', 'lang', 'autoMemory', 'commands', 'defaultModel', 'imageModel', 'systemPrompt', 'temperature', 'agent', 'theme', 'contextChars', 'maxSteps', 'memory', 'models', 'reasoning'];
R('PUT', '/api/settings', {}, async (c) => {
  const b = await c.json(), s = c.user.settings; if (b.baseUrl != null) s.baseUrl = cleanBase(b.baseUrl); for (const k of SKEYS) if (k in b) s[k] = b[k];
  s.contextChars = Math.min(900000, Math.max(8000, parseInt(s.contextChars) || 120000)); s.maxSteps = Math.min(30, Math.max(1, parseInt(s.maxSteps) || 12));
  s.temperature = s.temperature === '' || s.temperature == null ? null : Math.min(2, Math.max(0, Number(s.temperature))); if (!Array.isArray(s.models)) s.models = [];
  s.memory = String(s.memory || '').slice(0, 20000); s.systemPrompt = String(s.systemPrompt || '').slice(0, 8000); cleanSettings(s); saveDB(); return { settings: { ...s } };
});
R('POST', '/api/password', {}, async (c) => {
  const b = await c.json(); if ((await pbkdf2(b.oldPassword || '', c.user.salt)) !== c.user.hash) throw new AppError(400, 'كلمة السر الحالية غلط');
  if (String(b.newPassword || '').length < 4) throw new AppError(400, 'كلمة السر الجديدة قصيرة');
  c.user.salt = newId(); c.user.hash = await pbkdf2(b.newPassword, c.user.salt); c.user.pwLocal = true; saveDB(); return { ok: true };
});
R('GET', '/api/keys', {}, async (c) => ({ keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId }));
R('POST', '/api/keys', {}, async (c) => { const k = addKey(c.user, await c.json()); return { key: pubKey(k), keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId }; });
R('PATCH', '/api/keys/:id', {}, async (c) => {
  const k = c.user.keys.find((x) => x.id === c.params.id); if (!k) throw new AppError(404, 'المفتاح مش موجود'); const b = await c.json();
  if (b.label != null) k.label = String(b.label).slice(0, 40); if (b.baseUrl != null) k.baseUrl = b.baseUrl ? cleanBase(b.baseUrl) : ''; if (b.limit != null) k.limit = 0;
  if (b.key) { const v = String(b.key).trim(); if (v.length < 8) throw new AppError(400, 'مفتاح غير صحيح'); k.key = v; k.last4 = v.slice(-4); k.status = 'active'; k.lastError = ''; k.cooldownUntil = 0; }
  if (b.resetUsage) k.used = 0;
  if (b.used != null) { k.used = Math.max(0, parseInt(b.used) || 0); if (k.limit > 0 && k.used < k.limit && k.status === 'exhausted' && /حددته/.test(k.lastError)) { k.status = 'active'; k.lastError = ''; } } if (b.reset) { k.status = 'active'; k.lastError = ''; k.cooldownUntil = 0; } if (b.disabled != null) k.status = b.disabled ? 'disabled' : 'active';
  if (b.activate) { k.status = 'active'; k.cooldownUntil = 0; c.user.activeKeyId = k.id; } saveDB(); return { keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId };
});
R('DELETE', '/api/keys/:id', {}, async (c) => {
  const i = c.user.keys.findIndex((x) => x.id === c.params.id); if (i < 0) throw new AppError(404, 'المفتاح مش موجود'); c.user.keys.splice(i, 1);
  if (c.user.activeKeyId === c.params.id) c.user.activeKeyId = (c.user.keys.find((k) => (k.status || 'active') === 'active') || c.user.keys[0] || {}).id || null; saveDB();
  return { keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId };
});
R('POST', '/api/keys/:id/test', {}, async (c) => {
  const k = c.user.keys.find((x) => x.id === c.params.id); if (!k) throw new AppError(404, 'المفتاح مش موجود');
  try { const models = await listModels(k.baseUrl || c.user.settings.baseUrl, k.key); if (k.status !== 'disabled') { k.status = 'active'; k.lastError = ''; k.cooldownUntil = 0; saveDB(); } return { ok: true, count: models.length, models }; }
  catch (e) { const kind = e instanceof UpstreamError ? classify(e) : 'fatal'; if (kind === 'invalid' || kind === 'exhausted') { k.status = kind; k.lastError = e.message.slice(0, 160); saveDB(); } return { ok: false, error: e.message, status: e.status || 0 }; }
});
R('GET', '/api/usage', {}, async (c) => ({ usage: c.user.usage, keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId }));
async function fetchBalance(baseUrl, apiKey) {
  const root = String(baseUrl).replace(/\/+$/, '');
  const get = async (p) => { try { const r = await realFetch(root + p, { headers: { authorization: 'Bearer ' + apiKey }, signal: AbortSignal.timeout(10000) }); return r.ok ? await r.json() : null; } catch { return null; } };
  const sub = await get('/dashboard/billing/subscription'); if (!sub) return null;
  const limit = Number(sub.hard_limit_usd != null ? sub.hard_limit_usd : sub.system_hard_limit_usd); if (!isFinite(limit)) return null;
  const end = new Date(Date.now() + 864e5).toISOString().slice(0, 10), use = await get('/dashboard/billing/usage?start_date=2020-01-01&end_date=' + end);
  const used = use && use.total_usage != null ? Number(use.total_usage) / 100 : null;
  return { limitUsd: limit, usedUsd: used, remainingUsd: used == null ? null : limit - used, unlimited: limit > 1e7, at: Date.now() };
}
R('POST', '/api/keys/:id/balance', {}, async (c) => {
  const k = c.user.keys.find((x) => x.id === c.params.id); if (!k) throw new AppError(404, 'المفتاح مش موجود');
  const b = await fetchBalance(k.baseUrl || c.user.settings.baseUrl, k.key); if (b) { k.balance = b; saveDB(); }
  return { ok: !!b, balance: b, keys: c.user.keys.map(pubKey), activeKeyId: c.user.activeKeyId };
});
R('GET', '/api/models', {}, async (c) => {
  const u = c.user, k = u.keys.find((x) => x.id === u.activeKeyId) || u.keys.find((x) => (x.status || 'active') === 'active'); if (!k) return { models: u.settings.models, error: 'no_key' };
  try { const models = await listModels(k.baseUrl || u.settings.baseUrl, k.key); if (models.length) { u.settings.models = models.slice(0, 500); saveDB(); } return { models: u.settings.models }; } catch (e) { return { models: u.settings.models, error: e.message }; }
});
R('GET', '/api/conversations', {}, async (c) => ({ convs: convList(c.user) }));
R('GET', '/api/search', {}, async (c) => {
  const q = String(c.q.get('q') || '').toLowerCase().trim(), out = []; if (!q) return { results: [] };
  for (const meta of Object.values(c.user.convs)) { let hit = meta.title.toLowerCase().includes(q) ? meta.title : null; if (!hit) { const cv = await readConv(c.user.id, meta.id); if (cv) for (const m of cv.messages) { const i = (m.content || '').toLowerCase().indexOf(q); if (i >= 0) { hit = m.content.slice(Math.max(0, i - 30), i + 80); break; } } } if (hit) out.push({ id: meta.id, title: meta.title, updated: meta.updated, snippet: hit }); if (out.length >= 30) break; }
  return { results: out.sort((a, b) => b.updated - a.updated) };
});
R('GET', '/api/conversations/:id', {}, async (c) => { const conv = await readConv(c.user.id, c.params.id); if (!conv) throw new AppError(404, 'المحادثة مش موجودة'); return { conv, running: JOBS.has(conv.id) }; });
R('PATCH', '/api/conversations/:id', {}, async (c) => { const conv = await readConv(c.user.id, c.params.id); if (!conv) throw new AppError(404, 'المحادثة مش موجودة'); const b = await c.json(); if (b.title != null) conv.title = String(b.title).trim().slice(0, 120) || conv.title; if (b.pinned != null) conv.pinned = !!b.pinned; if (b.model != null) conv.model = String(b.model).slice(0, 120); await writeConv(c.user, conv); return { convs: convList(c.user) }; });
R('POST', '/api/conversations/:id/truncate', {}, async (c) => {
  const conv = await readConv(c.user.id, c.params.id); if (!conv) throw new AppError(404, 'المحادثة مش موجودة'); const b = await c.json();
  const i = conv.messages.findIndex((m) => m.id === b.fromMessageId); if (i < 0) throw new AppError(404, 'الرسالة مش موجودة');
  conv.messages.length = i; if (conv.summaryUpTo > i) { conv.summaryUpTo = 0; conv.summary = ''; }
  if (!conv.messages.length) { await idbDel('convs', c.user.id + '/' + conv.id); delete c.user.convs[conv.id]; saveDB(); return { deleted: true, convs: convList(c.user) }; }
  await writeConv(c.user, conv); return { deleted: false, convs: convList(c.user) };
});
R('DELETE', '/api/conversations/:id', {}, async (c) => { { const j = JOBS.get(c.params.id); if (j && j.uid === c.user.id) j.ac.abort(); } await idbDel('convs', c.user.id + '/' + c.params.id); delete c.user.convs[c.params.id]; saveDB(); return { convs: convList(c.user) }; });
R('GET', '/api/conversations/:id/export', {}, async (c) => {
  const conv = await readConv(c.user.id, c.params.id); if (!conv) throw new AppError(404, 'المحادثة مش موجودة');
  const md = `# ${conv.title}\n\n` + conv.messages.map((m) => `**${m.role === 'user' ? c.user.username : 'AI'}:**\n\n${m.content || ''}\n`).join('\n---\n\n'); return bytes(enc.encode(md), 'text/markdown; charset=utf-8');
});

R('GET', '/api/fs/list', {}, async (c) => { const files = await fsList(c.user.id); return { files, used: files.reduce((n, m) => n + (m.size || 0), 0), quota: QUOTA }; });
R('GET', '/api/fs/file', {}, async (c) => { const p = norm(c.q.get('path') || ''); return bytes(await fsRead(c.user.id, p), mimeOf(p)); });
R('PUT', '/api/fs/file', {}, async (c) => { let p = c.q.get('path') || ''; if (c.q.get('unique') === '1') p = await uniquePath(c.user.id, p); const u8 = await c.raw(); const rel = await fsWrite(c.user.id, p, u8); return { path: rel, size: u8.length, mime: mimeOf(rel) }; });
R('POST', '/api/fs/mkdir', {}, async (c) => ({ path: await fsMkdir(c.user.id, (await c.json()).path) }));
R('POST', '/api/fs/move', {}, async (c) => { const b = await c.json(); return { path: await fsMove(c.user.id, b.from, b.to) }; });
R('DELETE', '/api/fs', {}, async (c) => { await fsRemove(c.user.id, c.q.get('path')); return { ok: true }; });
R('GET', '/api/fs/zip', {}, async (c) => bytes(await fsZip(c.user.id, c.q.get('path') || ''), 'application/zip'));

/* admin (owner) — numbers cover THIS browser only in standalone mode */
const ow = { owner: true };
R('GET', '/api/admin/overview', ow, async (c) => {
  const now = Date.now(), users = Object.values(DB.users), days = [];
  for (let i = 13; i >= 0; i--) { const d = new Date(now - i * 864e5).toISOString().slice(0, 10); days.push({ day: d, ...(DB.stats.daily[d] || { visits: 0, unique: 0 }) }); }
  let tokens = 0, requests = 0, convs = 0; for (const u of users) { tokens += u.usage.total.prompt + u.usage.total.completion; requests += u.usage.total.requests; convs += Object.keys(u.convs).length; }
  const t = today();
  return { local: true, uniqueVisitors: Object.keys(DB.visitors).length, totalVisits: DB.stats.visitsTotal, visitorsToday: (DB.stats.daily[t] || {}).unique || 0, visitsToday: (DB.stats.daily[t] || {}).visits || 0, onlineVisitors: Object.values(DB.visitors).filter((v) => now - v.last < 120000).length, onlineUsers: users.filter((u) => now - (LAST_SEEN[u.id] || 0) < 120000).map((u) => u.username), users: users.length, convs, tokens, requests, days };
});
R('GET', '/api/admin/users', ow, async () => ({ local: true, users: await Promise.all(Object.values(DB.users).map(async (u) => ({ id: u.id, username: u.username, role: u.role, disabled: u.disabled, createdAt: u.createdAt, lastLogin: u.lastLogin, convs: Object.keys(u.convs).length, keys: u.keys.map(pubKey), usage: u.usage.total, storage: await fsUsed(u.id), online: false, seeded: !!u.seeded }))) }));
R('POST', '/api/admin/users', ow, async (c) => {
  const b = await c.json(), name = String(b.username || '').trim();
  if (!/^[A-Za-z0-9_.\-]{3,32}$/.test(name)) throw new AppError(400, 'اسم المستخدم لازم يكون 3-32 حرف انجليزي/أرقام/_ فقط'); if (String(b.password || '').length < 4) throw new AppError(400, 'كلمة السر لازم تكون 4 حروف على الأقل'); if (findUser(name)) throw new AppError(409, 'اسم المستخدم موجود بالفعل');
  const salt = 'vip-' + newId(), hash = await pbkdf2(b.password, salt), u = newUser(name, 'user', salt, hash); u.seeded = true; u.seedKeys = []; DB.users[u.id] = u; saveDB();
  return { ok: true, id: u.id, seed: seedExport() };
});
R('PATCH', '/api/admin/users/:id', ow, async (c) => {
  const u = DB.users[c.params.id]; if (!u) throw new AppError(404, 'المستخدم مش موجود'); const b = await c.json();
  if (b.disabled != null) { if (u.role === 'owner') throw new AppError(400, 'مينفعش توقف حساب المالك'); u.disabled = !!b.disabled; }
  if (b.password) { if (String(b.password).length < 4) throw new AppError(400, 'كلمة السر قصيرة'); u.salt = 'vip-' + newId(); u.hash = await pbkdf2(b.password, u.salt); u.pwLocal = true; u.seedKeys = []; saveDB(); return { ok: true, seed: seedExport(), note: 'المفاتيح المشفّرة القديمة اتشالت لأن الباسورد اتغيّر — ضيفها تاني.' }; }
  saveDB(); return { ok: true };
});
R('DELETE', '/api/admin/users/:id', ow, async (c) => {
  const u = DB.users[c.params.id]; if (!u) throw new AppError(404, 'المستخدم مش موجود'); if (u.role === 'owner') throw new AppError(400, 'مينفعش تمسح حساب المالك');
  for (const k of await idbKeys('convs', u.id + '/')) await idbDel('convs', k); for (const k of await idbKeys('fmeta', u.id + '/')) { await idbDel('fmeta', k); await idbDel('fdata', k); } delete DB.users[u.id]; saveDB(); return { ok: true };
});
R('POST', '/api/admin/users/:id/keys', ow, async (c) => {
  const u = DB.users[c.params.id]; if (!u) throw new AppError(404, 'المستخدم مش موجود'); const b = await c.json();
  if (!b.userPassword) { addKey(u, b); return { ok: true }; }
  if ((await pbkdf2(b.userPassword, u.salt)) !== u.hash) throw new AppError(400, 'كلمة سر المستخدم غلط — لازم تكتبها صح علشان المفتاح يتشفّر بيها');
  const key = String(b.key || '').trim(); if (key.length < 8) throw new AppError(400, 'المفتاح قصير أو غير صحيح');
  u.seedKeys = u.seedKeys || []; u.seedKeys.push({ label: String(b.label || 'مفتاح من المالك').slice(0, 40), limit: Math.max(0, parseInt(b.limit) || 0), enc: await sealKey(b.userPassword, u.salt, key) });
  u.seeded = true; addKey(u, { label: b.label, key, limit: b.limit, activate: !u.activeKeyId }); u.appliedSeed = [...(u.appliedSeed || []), u.seedKeys[u.seedKeys.length - 1].enc.slice(0, 24)]; saveDB();
  return { ok: true, seed: seedExport() };
});
R('GET', '/api/admin/export', ow, async () => ({ json: seedExport() }));
R('GET', '/api/admin/visitors', ow, async (c) => ({ visits: DB.visits.slice(-Math.min(500, parseInt(c.q.get('limit')) || 100)).reverse() }));
R('POST', '/api/chat', {}, async (c) => {
  const { user } = c, b = await c.json(), text = String(b.text || '').slice(0, 200000);
  const atts = []; for (const a of (Array.isArray(b.attachments) ? b.attachments : []).slice(0, 12)) { const p = norm(a.path); if (!(await idbGet('fmeta', fk(user.id, p)))) throw new AppError(400, 'مرفق مش موجود: ' + p); atts.push({ path: p, name: String(a.name || p.split('/').pop()).slice(0, 120), mime: mimeOf(p) }); }
  if (!b.regenerate && !text.trim() && !atts.length) throw new AppError(400, 'اكتب رسالة أو ارفق ملف');
  if (!user.keys.length) throw new AppError(400, 'مفيش API Key. ضيف مفتاح من الإعدادات الأول.', 'no_key');
  let conv = b.conversationId ? await readConv(user.id, b.conversationId) : null; if (b.conversationId && !conv) throw new AppError(404, 'المحادثة مش موجودة');
  const model = String(b.model || (conv && conv.model) || user.settings.defaultModel || '').trim(); if (!model) throw new AppError(400, 'اختار موديل الأول');
  if (!conv) conv = newConv((text.trim() || (atts[0] && atts[0].name) || 'محادثة جديدة').replace(/\s+/g, ' ').slice(0, 48), model);
  conv.model = model; if (JOBS.has(conv.id)) throw new AppError(409, 'المحادثة دي شغالة دلوقتي في الخلفية، استنى لما تخلص.');
  if (b.regenerate) { while (conv.messages.length && conv.messages[conv.messages.length - 1].role === 'assistant') conv.messages.pop(); if (!conv.messages.length) throw new AppError(400, 'مفيش رسالة نعيد الرد عليها'); }
  else { if (b.editMessageId) { const i = conv.messages.findIndex((m) => m.id === b.editMessageId && m.role === 'user'); if (i < 0) throw new AppError(404, 'الرسالة مش موجودة'); conv.messages.length = i; if (conv.summaryUpTo > i) { conv.summaryUpTo = 0; conv.summary = ''; } } conv.messages.push({ id: newId(), role: 'user', content: text, attachments: atts, ts: Date.now() }); }
  await writeConv(user, conv);
  const meta = { conversationId: conv.id, title: conv.title, model, userMessage: [...conv.messages].reverse().find((m) => m.role === 'user') };
  const job = createJob(user, conv, model, b.agent !== false, meta);
  enqueue(job);
  setTimeout(() => { if (!job.started && HUB && !HUB.runner) HUB.alarm().catch(() => {}); }, 2500);
  return tail(job, { meta });
});
R('GET', '/api/chat/attach', {}, async (c) => {
  const job = JOBS.get(c.q.get('conversationId') || '');
  if (!job || job.uid !== c.user.id) return { running: false };
  return tail(job);
});
R('POST', '/api/chat/stop', {}, async (c) => {
  const b = await c.json(), job = JOBS.get(b.conversationId || '');
  if (job && job.uid === c.user.id) { job.ac.abort(); return { ok: true, running: true }; }
  return { ok: true, running: false };
});

/* ---------- Durable Object ---------- */
const CORS = { 'access-control-allow-origin': '*', 'access-control-allow-methods': 'GET,POST,PUT,PATCH,DELETE,OPTIONS', 'access-control-allow-headers': 'authorization,content-type', 'access-control-max-age': '86400' };
export class Hub {
  constructor(state, env) {
    this.state = state; this.env = env; this.runner = false; this.windowStart = Date.now(); HUB = this;
    USERS_URL = env && env.USERS_URL ? String(env.USERS_URL) : '';
    this.ready = state.blockConcurrencyWhile(async () => {
      sqlInit(state.storage.sql);
      await initLocal();
      if (!DB.secret) { DB.secret = hex(crypto.getRandomValues(new Uint8Array(32))); saveDB(); }
      SECRET = DB.secret;
      this.adoptOrphans(); if (PENDING.length) this.kick();
    });
  }
  adoptOrphans() {
    for (const rec of sAll('job', '')) {
      if (JOBS.has(rec.cid)) continue;
      const user = DB.users[rec.uid];
      if (!user || !user.convs[rec.cid]) { sDel('job', rec.cid); continue; }
      const job = createJob(user, { id: rec.cid }, rec.model, rec.agent, null); job.resumed = true; PENDING.push(job);
    }
  }
  overBudget() { return Date.now() - this.windowStart > 11 * 60 * 1000; }
  heartbeat() { try { this.state.storage.setAlarm(Date.now() + 120000).catch(() => {}); } catch { /* ignore */ } }
  kick() { if (!this.runner) { try { this.state.storage.setAlarm(Date.now() + 5).catch(() => {}); } catch { /* ignore */ } } }
  pump() {
    for (const job of [...PENDING]) {
      if (job.deferred || ACTIVE.has(job.cid)) continue;
      PENDING.splice(PENDING.indexOf(job), 1);
      ACTIVE.set(job.cid, runJob(job).catch((e) => console.error('job crashed', e)).then(() => { ACTIVE.delete(job.cid); if (job.deferred) PENDING.push(job); }));
    }
  }
  async alarm() {
    await this.ready;
    if (this.runner) return;
    this.runner = true; this.windowStart = Date.now();
    for (const j of PENDING) j.deferred = false;
    try {
      this.adoptOrphans(); this.pump();
      while (ACTIVE.size) { await Promise.race([...ACTIVE.values(), sleep(300)]); this.pump(); }
    } finally {
      this.runner = false;
      try { if (PENDING.length) await this.state.storage.setAlarm(Date.now() + 500); else await this.state.storage.deleteAlarm(); } catch { /* ignore */ }
    }
  }
  async fetch(req) {
    await this.ready;
    const url = new URL(req.url);
    try {
      const headers = {}; req.headers.forEach((v, k) => { headers[k.toLowerCase()] = v; });
      const token = String(headers.authorization || '').replace(/^Bearer\s+/i, '') || url.searchParams.get('token') || '';
      const body = req.method === 'GET' || req.method === 'HEAD' ? undefined : new Uint8Array(await req.arrayBuffer());
      const res = await handle(url.pathname + url.search, { method: req.method, headers, body, signal: req.signal, token });
      const h = new Headers(res.headers); for (const k in CORS) h.set(k, CORS[k]);
      return new Response(res.body, { status: res.status, headers: h });
    } catch (e) {
      console.error('hub fetch', e);
      return new Response(JSON.stringify({ error: 'خطأ في السيرفر: ' + (e && e.message) }), { status: 500, headers: { ...CORS, 'content-type': 'application/json' } });
    }
  }
}
export default {
  async fetch(req, env) {
    if (req.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });
    const u = new URL(req.url);
    if (u.pathname === '/') return new Response('VIP AI server is running ✅', { headers: { ...CORS, 'content-type': 'text/plain; charset=utf-8' } });
    try { return await env.HUB.get(env.HUB.idFromName('main')).fetch(req); }
    catch (e) { return new Response(JSON.stringify({ error: 'السيرفر مش جاهز: ' + (e && e.message) }), { status: 503, headers: { ...CORS, 'content-type': 'application/json' } }); }
  }
};
