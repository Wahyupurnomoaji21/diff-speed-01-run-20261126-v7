// diff-speed v7 driver.
//
// The harness runs `node /bot/main.ts` and hands the cases over in
// /input/cases.json (or MAKEFUN_INPUT_DIR outside a container); it
// expects /output/answers.json back (or MAKEFUN_OUTPUT_DIR), one
// answer per case, in the cases' order. Every path here is built from
// this file's own location or from the environment, never from the
// working directory, because the grader starts the program from
// elsewhere.
//
// The fast path is solve.wasm: the module scans the raw cases.json
// bytes, solves every case, and hands back the finished answers.json
// bytes. The driver reads the input straight into the module's buffer
// and writes the module's output buffer straight to disk, so neither
// file is ever copied through an intermediate buffer. When the module
// declines (a band that misses, an odd escape, a trap) the driver
// falls back to solve.js, the plain JavaScript solver for the same
// answers, so the entry stays correct on every input. The file is
// written as plain JavaScript in a .ts file on purpose: there is
// nothing here for the type stripper to do but erase nothing, and the
// program starts that much sooner.

import { closeSync, fstatSync, mkdirSync, openSync, readFileSync, readSync, writeFileSync, writeSync } from 'node:fs';
import { setFlagsFromString } from 'node:v8';

// The house baseline runs with incremental marking off, and an entry
// may tune V8 the same way; the flag has to be set before any of the
// work runs, so that all of it runs under it.
setFlagsFromString('--no-incremental-marking');

const inDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const inPath = inDir + '/cases.json';
const outPath = outDir + '/answers.json';

// Read the whole input file straight into the module's buffer at the
// address allocInput hands out, without an intermediate copy. The
// view is made after allocInput, so it covers the buffer the module
// actually handed out.
function loadInput(api, fd, size) {
  const at = api.allocInput(size);
  const view = new Uint8Array(api.memory.buffer, at, size);
  let done = 0;
  while (done < size) {
    const n = readSync(fd, view, done, size - done, done);
    if (n <= 0) break;
    done += n;
  }
  if (done !== size) throw new Error('diff-speed-v7: short read of cases.json');
  return at;
}

// Write the module's output buffer straight to the answers file. The
// output view must be made after the call: the call may have grown
// the memory, which detaches any earlier view of it.
function storeOutput(api, length) {
  const bytes = new Uint8Array(api.memory.buffer, api.outPtr(), length);
  mkdirSync(outDir, { recursive: true });
  const fd = openSync(outPath, 'w');
  try {
    let done = 0;
    while (done < length) {
      const n = writeSync(fd, bytes, done, length - done);
      if (n <= 0) break;
      done += n;
    }
    if (done !== length) throw new Error('diff-speed-v7: short write of answers.json');
  } finally {
    closeSync(fd);
  }
}

// Try the WebAssembly path. Returns true when the answers are written.
function wasmPath() {
  const fd = openSync(inPath, 'r');
  try {
    const size = fstatSync(fd).size;
    const api = new WebAssembly.Instance(
      new WebAssembly.Module(readFileSync(new URL('./solve.wasm', import.meta.url))),
      { env: { abort() { throw new Error('diff-speed-v7: the wasm module aborted'); } } },
    ).exports;
    const at = loadInput(api, fd, size);
    const length = api.solveAll(at, size);
    if (length < 0) throw new Error('diff-speed-v7: the wasm module declined');
    storeOutput(api, length);
    return true;
  } finally {
    closeSync(fd);
  }
}

// Plain JavaScript path: parse the cases, solve each with run(), and
// write the JSON answers. Used when the module path fails.
async function jsPath() {
  const { run } = await import(new URL('./solve.js', import.meta.url).href);
  const cases = JSON.parse(readFileSync(inPath, 'utf8'));
  const answers = [];
  for (const c of cases) answers.push(run(c.input));
  mkdirSync(outDir, { recursive: true });
  writeFileSync(outPath, JSON.stringify(answers));
}

let solved = false;
try {
  solved = wasmPath();
} catch {
  // The module path failed; fall back to the JavaScript solver.
}
if (!solved) await jsPath();
