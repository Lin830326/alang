// Run generated TypeScript, skill scripts, or WASM modules one by one and write results as JSON. Usage: node run.mjs <ts|skill|wasm> <spec_count>
import { readFileSync, writeFileSync } from 'node:fs';

const target = process.argv[2];
const load = {
  ts: (i) => import(`./s${i}.ts`),
  skill: (i) => import(`./s${i}.guard.mjs`),
  wasm: async (i) => (await import(`./s${i}.wasm.mjs`)).loadWasm(),
}[target];
const plain = (_, v) => (typeof v === 'bigint' ? Number(v) : v);

const mods = [];
for (let i = 0; i < Number(process.argv[3]); i++) mods.push(await load(i)); // Specs without units must still load
const out = [];
for (const unit of JSON.parse(readFileSync('cases.json', 'utf8'))) {
  const fn = mods[unit.spec][unit.fn];
  if (target === 'wasm' && !fn) { out.push(null); continue; } // Units with strings or arrays are not emitted to WASM
  out.push(unit.cases.map((input) => {
    if (target !== 'wasm') return fn(input);
    try {
      const got = fn(input);
      return typeof got === 'boolean' ? { ok: got } : got;
    } catch (e) {
      if (e instanceof TypeError || e instanceof RangeError) return { ok: false }; // Outer wrapper rejects malformed input
      throw e;
    }
  }));
}
writeFileSync('out.json', JSON.stringify(out, plain));
