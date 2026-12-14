// Cloudflare Worker: بروكسي بيضيف CORS ويمرّر الـ streaming
// 1) غيّر TARGET لرابط الـ API الحقيقي (نفس اللي في Base URL حاليًا)
// 2) Deploy على Cloudflare Workers (مجاني) وحط رابط الـ Worker كـ Base URL للمفتاح في VIP AI
const TARGET = "https://YOUR-API-HOST/v1";
const CORS = { "access-control-allow-origin": "*", "access-control-allow-methods": "*", "access-control-allow-headers": "*", "access-control-max-age": "86400" };
export default {
  async fetch(req) {
    if (req.method === "OPTIONS") return new Response(null, { status: 204, headers: CORS });
    const u = new URL(req.url);
    try {
      const r = await fetch(TARGET.replace(/\/+$/, "") + u.pathname + u.search, { method: req.method, headers: req.headers, body: ["GET", "HEAD"].includes(req.method) ? undefined : req.body });
      const h = new Headers(r.headers); for (const k in CORS) h.set(k, CORS[k]);
      return new Response(r.body, { status: r.status, headers: h });
    } catch (e) {
      return new Response(JSON.stringify({ error: { message: "proxy: " + e.message } }), { status: 502, headers: { ...CORS, "content-type": "application/json" } });
    }
  }
};
