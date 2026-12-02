// Packs this branch's readable main.ts into the shipped entry on main: esbuild strips types and minifies it,
// Brotli (quality 11) compresses it into z, and main.ts there is a one-line loader that evaluates z.
//   ESBUILD=<path to esbuild 0.27> node pack.mjs <out dir>
import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { brotliCompressSync, constants as C } from 'node:zlib';
const out = process.argv[2];
const js = execFileSync(process.env.ESBUILD ?? 'esbuild', ['main.ts', '--minify', '--format=cjs', '--platform=node', '--target=node22']);
const z = brotliCompressSync(js, { params: { [C.BROTLI_PARAM_QUALITY]: 11, [C.BROTLI_PARAM_MODE]: C.BROTLI_MODE_TEXT, [C.BROTLI_PARAM_LGWIN]: 24 } });
writeFileSync(`${out}/z`, z);
writeFileSync(`${out}/main.ts`, "eval(require('zlib').brotliDecompressSync(require('fs').readFileSync(__dirname+'/z'))+'')");
console.log(`minified ${js.length} bytes, z ${z.length} bytes`);
