import fs from 'fs';
import path from 'path';
import { fileURLToPath } from 'url';
import { PNG } from 'pngjs';
import {
  alphaBounds,
  assertSourcesExist,
  clamp,
  createAtomicPackWriter,
  createEmpty,
  extractLayerAlpha,
  hasNativeAlpha,
  loadRequiredPng,
  smoothstep,
} from '../rigkit/index.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PACK_ID = 'vampire';
const SRC_DIR = process.env.VAMPIRE_SRC_DIR || path.join(REPO_ROOT, 'assets-src', PACK_ID);
const TARGET_DIR = path.join(REPO_ROOT, 'public', 'characters', PACK_ID);
const SANITY_OUT = process.env.VAMPIRE_SANITY_OUT || path.join(SRC_DIR, 'sanity_composite.png');

const REQUIRED_SHEETS = [
  'master_front.png',
  'bat_wings.png',
  'back_hair.png',
  'skirt_coat_tails.png',
  'arms_sleeves.png',
  'body_inner.png',
  'skirt_pleated.png',
  'jacket_torso.png',
  'dangling_acc.png',
  'headdress_bonnet.png',
  'face_earless.png',
  'ears_only.png',
];

const W = 864;
const H = 1152;
const MID_X = 432;

// ---------------------------------------------------------------------------
// Pixel & Drawing Helpers
// ---------------------------------------------------------------------------

function clonePng(src) {
  const out = new PNG({ width: src.width, height: src.height });
  src.data.copy(out.data);
  return out;
}

function getPx(png, x, y) {
  const cx = clamp(Math.round(x), 0, png.width - 1);
  const cy = clamp(Math.round(y), 0, png.height - 1);
  const i = (cy * png.width + cx) * 4;
  return [png.data[i], png.data[i + 1], png.data[i + 2], png.data[i + 3]];
}

function setPx(png, x, y, r, g, b, a) {
  if (x < 0 || x >= png.width || y < 0 || y >= png.height) return;
  const i = (y * png.width + x) * 4;
  png.data[i] = clamp(Math.round(r), 0, 255);
  png.data[i + 1] = clamp(Math.round(g), 0, 255);
  png.data[i + 2] = clamp(Math.round(b), 0, 255);
  png.data[i + 3] = clamp(Math.round(a), 0, 255);
}

function blendPx(png, x, y, r, g, b, a) {
  if (x < 0 || x >= png.width || y < 0 || y >= png.height || a <= 0) return;
  const i = (y * png.width + x) * 4;
  const sa = a / 255;
  const da = png.data[i + 3] / 255;
  const oa = sa + da * (1 - sa);
  if (oa <= 1e-6) return;
  png.data[i] = clamp(Math.round((r * sa + png.data[i] * da * (1 - sa)) / oa), 0, 255);
  png.data[i + 1] = clamp(Math.round((g * sa + png.data[i + 1] * da * (1 - sa)) / oa), 0, 255);
  png.data[i + 2] = clamp(Math.round((b * sa + png.data[i + 2] * da * (1 - sa)) / oa), 0, 255);
  png.data[i + 3] = clamp(Math.round(oa * 255), 0, 255);
}

function copyRegion(src, filterFn) {
  const out = createEmpty(src.width, src.height);
  for (let y = 0; y < src.height; y++) {
    for (let x = 0; x < src.width; x++) {
      const i = (y * src.width + x) * 4;
      const a = src.data[i + 3];
      if (a === 0) continue;
      const r = src.data[i];
      const g = src.data[i + 1];
      const b = src.data[i + 2];
      const res = filterFn(x, y, r, g, b, a);
      if (!res) continue;
      if (typeof res === 'number') {
        out.data[i] = r;
        out.data[i + 1] = g;
        out.data[i + 2] = b;
        out.data[i + 3] = clamp(Math.round(a * res), 0, 255);
      } else if (Array.isArray(res)) {
        out.data[i] = clamp(Math.round(res[0]), 0, 255);
        out.data[i + 1] = clamp(Math.round(res[1]), 0, 255);
        out.data[i + 2] = clamp(Math.round(res[2]), 0, 255);
        out.data[i + 3] = clamp(Math.round(res[3]), 0, 255);
      } else {
        out.data[i] = r;
        out.data[i + 1] = g;
        out.data[i + 2] = b;
        out.data[i + 3] = a;
      }
    }
  }
  return out;
}

/** High-quality premultiplied bilinear/area resample from a sub-box of src into a target box on dst. */
function blitResampled(dst, src, sx0, sy0, sw, sh, dx0, dy0, dw, dh) {
  const ix0 = Math.max(0, Math.floor(dx0));
  const iy0 = Math.max(0, Math.floor(dy0));
  const ix1 = Math.min(dst.width - 1, Math.ceil(dx0 + dw));
  const iy1 = Math.min(dst.height - 1, Math.ceil(dy0 + dh));
  const sub = 3; // 3x3 area supersampling for crisp downscale
  for (let y = iy0; y <= iy1; y++) {
    for (let x = ix0; x <= ix1; x++) {
      let pr = 0, pg = 0, pb = 0, pa = 0;
      for (let oy = 0; oy < sub; oy++) {
        for (let ox = 0; ox < sub; ox++) {
          const u = (x + (ox + 0.5) / sub - dx0) / dw;
          const v = (y + (oy + 0.5) / sub - dy0) / dh;
          if (u < 0 || u > 1 || v < 0 || v > 1) continue;
          const fx = sx0 + u * sw;
          const fy = sy0 + v * sh;
          const x0 = clamp(Math.floor(fx), 0, src.width - 1);
          const y0 = clamp(Math.floor(fy), 0, src.height - 1);
          const x1 = clamp(x0 + 1, 0, src.width - 1);
          const y1 = clamp(y0 + 1, 0, src.height - 1);
          const tx = fx - x0;
          const ty = fy - y0;
          const c00 = getPx(src, x0, y0);
          const c10 = getPx(src, x1, y0);
          const c01 = getPx(src, x0, y1);
          const c11 = getPx(src, x1, y1);
          const w00 = (1 - tx) * (1 - ty);
          const w10 = tx * (1 - ty);
          const w01 = (1 - tx) * ty;
          const w11 = tx * ty;
          const a = c00[3] * w00 + c10[3] * w10 + c01[3] * w01 + c11[3] * w11;
          const r = c00[0] * c00[3] * w00 + c10[0] * c10[3] * w10 + c01[0] * c01[3] * w01 + c11[0] * c11[3] * w11;
          const g = c00[1] * c00[3] * w00 + c10[1] * c10[3] * w10 + c01[1] * c01[3] * w01 + c11[1] * c11[3] * w11;
          const b = c00[2] * c00[3] * w00 + c10[2] * c10[3] * w10 + c01[2] * c01[3] * w01 + c11[2] * c11[3] * w11;
          pr += r; pg += g; pb += b; pa += a;
        }
      }
      const n = sub * sub;
      const outA = pa / n;
      if (outA > 0.5) {
        blendPx(dst, x, y, pr / pa, pg / pa, pb / pa, outA);
      }
    }
  }
}

/** 4x4 supersampled procedural rasterizer over a bounding box. */
function rasterizeSS(png, x0, y0, x1, y1, sampleFn) {
  const SS = 4;
  const inv = 1 / (SS * SS);
  const ix0 = Math.max(0, Math.floor(x0));
  const iy0 = Math.max(0, Math.floor(y0));
  const ix1 = Math.min(png.width - 1, Math.ceil(x1));
  const iy1 = Math.min(png.height - 1, Math.ceil(y1));
  for (let y = iy0; y <= iy1; y++) {
    for (let x = ix0; x <= ix1; x++) {
      let pr = 0, pg = 0, pb = 0, pa = 0;
      for (let sy = 0; sy < SS; sy++) {
        const fy = y + (sy + 0.5) / SS;
        for (let sx = 0; sx < SS; sx++) {
          const fx = x + (sx + 0.5) / SS;
          const res = sampleFn(fx, fy);
          if (!res || res[3] <= 0) continue;
          const a = res[3] / 255;
          pr += res[0] * a;
          pg += res[1] * a;
          pb += res[2] * a;
          pa += a;
        }
      }
      if (pa > 1e-4) {
        const outA = clamp(pa * inv, 0, 1);
        blendPx(png, x, y, pr / pa, pg / pa, pb / pa, outA * 255);
      }
    }
  }
}

function quadBezier(p0, p1, p2, t) {
  const u = 1 - t;
  return [
    u * u * p0[0] + 2 * u * t * p1[0] + t * t * p2[0],
    u * u * p0[1] + 2 * u * t * p1[1] + t * t * p2[1],
  ];
}

function distToSegment(px, py, ax, ay, bx, by) {
  const vx = bx - ax;
  const vy = by - ay;
  const len2 = vx * vx + vy * vy || 1e-6;
  const t = clamp(((px - ax) * vx + (py - ay) * vy) / len2, 0, 1);
  const qx = ax + vx * t;
  const qy = ay + vy * t;
  return { dist: Math.hypot(px - qx, py - qy), t };
}

function samplePolylineDist(px, py, pts) {
  let bestDist = Infinity;
  let bestT = 0;
  const segs = pts.length - 1;
  for (let i = 0; i < segs; i++) {
    const r = distToSegment(px, py, pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1]);
    if (r.dist < bestDist) {
      bestDist = r.dist;
      bestT = (i + r.t) / segs;
    }
  }
  return { dist: bestDist, t: bestT };
}

function buildQuadPolyline(p0, p1, p2, steps = 28) {
  const pts = [];
  for (let i = 0; i <= steps; i++) pts.push(quadBezier(p0, p1, p2, i / steps));
  return pts;
}

// ---------------------------------------------------------------------------
// 1. Validate & Load All 12 Native RGBA NB3 Source Sheets
// ---------------------------------------------------------------------------

assertSourcesExist(SRC_DIR, REQUIRED_SHEETS);

function loadNativeSheet(filename) {
  const raw = loadRequiredPng(SRC_DIR, filename, W, H);
  if (!hasNativeAlpha(raw)) {
    throw new Error(`Expected native RGBA alpha on ${filename}`);
  }
  return extractLayerAlpha(raw, { mode: 'native', label: filename });
}

console.log(`Loading 12 native RGBA Nano Banana 3 sheets from ${SRC_DIR}...`);
const master = loadNativeSheet('master_front.png');
const batWings = loadNativeSheet('bat_wings.png');
const backHair = loadNativeSheet('back_hair.png');
const coatTailsRaw = loadNativeSheet('skirt_coat_tails.png');
const armsSleeves = loadNativeSheet('arms_sleeves.png');
const bodyInnerRaw = loadNativeSheet('body_inner.png');
const skirtPleatedRaw = loadNativeSheet('skirt_pleated.png');
const jacketTorso = loadNativeSheet('jacket_torso.png');
const danglingAcc = loadNativeSheet('dangling_acc.png');
const bonnetRaw = loadNativeSheet('headdress_bonnet.png');
const faceEarless = loadNativeSheet('face_earless.png');
const earsOnlyRaw = loadNativeSheet('ears_only.png');

// ---------------------------------------------------------------------------
// 2. Clean & Refine Body, Skirt, Coat-Tails, Wings, Arms, Accessories, Bonnet
// ---------------------------------------------------------------------------

// 2a. Bat wings split at MID_X
const wingR = copyRegion(batWings, (x) => x < MID_X);
const wingL = copyRegion(batWings, (x) => x >= MID_X);

// 2b. Arms & gothic bell sleeves split at MID_X
const armR = copyRegion(armsSleeves, (x) => x < MID_X);
const armL = copyRegion(armsSleeves, (x) => x >= MID_X);

// 2c. Body inner: remove the two detached bare outer arm stubs below shoulders
//     while preserving the entire extended neck tab, choker, corset, thighs, cross-garter, stockings & boots!
const bodyInner = copyRegion(bodyInnerRaw, (x, y) => {
  if (y >= 342 && y <= 445) {
    const t = clamp((y - 342) / 50, 0, 1);
    const cutL = 352 + t * 18;
    const cutR = 512 - t * 18;
    if (x < cutL - 2 || x > cutR + 2) return 0;
    if (x < cutL) return smoothstep(cutL - 2, cutL, x);
    if (x > cutR) return smoothstep(cutR + 2, cutR, x);
  }
  return 1;
});

// 2d. Dynamic Neck Shadow (soft cool-plum chin shadow clipped to body_inner)
const neckShadow = createEmpty(W, H);
{
  const ncx = 430, ncy = 276, nrx = 26, nry = 16;
  for (let y = ncy - 18; y <= ncy + 20; y++) {
    for (let x = ncx - 30; x <= ncx + 30; x++) {
      const bp = getPx(bodyInner, x, y);
      if (bp[3] < 100) continue;
      const d = Math.hypot((x - ncx) / nrx, (y - ncy) / nry);
      if (d < 1.0) {
        const falloff = Math.pow(1 - d, 1.55);
        setPx(neckShadow, x, y, 118, 72, 98, falloff * 130);
      }
    }
  }
}

// 2e. Skirt pleated: trim ONLY the extra inner grey/black/red lower petticoat
//     that hung below master_front's ruffled crimson skirt hem, restoring full thigh & cross-garter visibility!
const masterSkirtBottomY = new Int32Array(W).fill(740);
for (let x = 285; x <= 575; x++) {
  // Walk upward from thighs/legs to find the exact scalloped bottom edge of the front ruffled skirt in master_front
  let foundSkin = -1;
  for (let y = 595; y <= 690; y++) {
    const [r, g, b, a] = getPx(master, x, y);
    if (a > 200 && r > 218 && g > 192 && b > 192) {
      foundSkin = y;
      break;
    }
  }
  if (foundSkin > 0) {
    masterSkirtBottomY[x] = foundSkin - 1;
  } else {
    // Between the two thighs (x ~ 414..446) or at outer edges, interpolate a natural gothic ruffle arch
    const dCenter = Math.abs(x - 432);
    if (dCenter < 30) {
      masterSkirtBottomY[x] = Math.round(646 + (dCenter / 30) * 10);
    } else if (x < 365) {
      masterSkirtBottomY[x] = Math.round(662 + smoothstep(365, 290, x) * 58);
    } else if (x > 498) {
      masterSkirtBottomY[x] = Math.round(662 + smoothstep(498, 575, x) * 58);
    }
  }
}
// Smooth the skirt hem cut profile slightly so it follows the organic ruffled border without jitter
const smoothSkirtCut = new Float32Array(W);
for (let x = 0; x < W; x++) {
  let sum = 0, cnt = 0;
  for (let k = -5; k <= 5; k++) {
    const xx = clamp(x + k, 0, W - 1);
    sum += masterSkirtBottomY[xx];
    cnt++;
  }
  smoothSkirtCut[x] = sum / cnt;
}

const skirtPleated = copyRegion(skirtPleatedRaw, (x, y) => {
  if (x >= 285 && x <= 575) {
    // Pull cut slightly above the grey lower petticoat sliver in the center thigh window
    const centerBias = smoothstep(525, 485, x) * smoothstep(335, 375, x);
    const cutY = smoothSkirtCut[x] - centerBias * 18;
    if (y > cutY + 2) return 0;
    if (y > cutY - 2) return smoothstep(cutY + 2, cutY - 2, y);
  }
  return 1;
});

// Clean jacket_torso: clear stray upper silver chain crossing over body_inner's black velvet choker bow (y < 306, x in 404..456)
const jacketTorsoClean = copyRegion(jacketTorso, (x, y) => {
  if (y < 308 && x >= 402 && x <= 458) {
    const yFade = smoothstep(296, 308, y);
    const xFade = Math.max(smoothstep(412, 402, x), smoothstep(448, 458, x));
    return Math.max(yFade, xFade);
  }
  return 1;
});

/** Remove tiny disconnected alpha specks (e.g. < minArea pixels) so extracted hair/headgear parts are spotless. */
function pruneTinyComponents(png, minArea = 14) {
  const visited = new Uint8Array(W * H);
  const queue = new Int32Array(W * H);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const idx = y * W + x;
      if (visited[idx] || png.data[idx * 4 + 3] <= 12) continue;
      let head = 0, tail = 0;
      queue[tail++] = idx;
      visited[idx] = 1;
      while (head < tail) {
        const cur = queue[head++];
        const cx = cur % W;
        const cy = (cur - cx) / W;
        for (let dy = -1; dy <= 1; dy++) {
          const ny = cy + dy;
          if (ny < 0 || ny >= H) continue;
          for (let dx = -1; dx <= 1; dx++) {
            const nx = cx + dx;
            if (nx < 0 || nx >= W) continue;
            const nIdx = ny * W + nx;
            if (!visited[nIdx] && png.data[nIdx * 4 + 3] > 12) {
              visited[nIdx] = 1;
              queue[tail++] = nIdx;
            }
          }
        }
      }
      if (tail < minArea) {
        for (let k = 0; k < tail; k++) {
          const p = queue[k] * 4;
          png.data[p] = 0;
          png.data[p + 1] = 0;
          png.data[p + 2] = 0;
          png.data[p + 3] = 0;
        }
      }
    }
  }
  return png;
}

// 2f. Rear Crimson Coat-Tails: cleanly erase the two duplicate front silver cross chains
//     by sampling adjacent crimson lining / dark cloth pixels so strap_R & strap_L own the front chains!
const skirtBackTail = clonePng(coatTailsRaw);
{
  const chainMask = new Uint8Array(W * H);
  // Any pixel covered by danglingAcc's two hanging cross chains (y >= 585) is removed/inpainted on coat-tails
  for (let y = 585; y < 915; y++) {
    for (let x = 275; x < 575; x++) {
      let hit = false;
      for (let dy = -3; dy <= 3 && !hit; dy++) {
        for (let dx = -3; dx <= 3 && !hit; dx++) {
          if (getPx(danglingAcc, x + dx, y + dy)[3] > 25) hit = true;
        }
      }
      if (hit) chainMask[y * W + x] = 1;
    }
  }
  for (let y = 585; y < 860; y++) {
    for (let x = 285; x < 335; x++) {
      const [r, g, b, a] = getPx(coatTailsRaw, x, y);
      if (a > 30 && r > 125 && g > 110 && b > 115 && Math.abs(r - b) < 35) {
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) chainMask[(y + dy) * W + (x + dx)] = 1;
      }
    }
    for (let x = 528; x < 570; x++) {
      const [r, g, b, a] = getPx(coatTailsRaw, x, y);
      if (a > 30 && r > 125 && g > 110 && b > 115 && Math.abs(r - b) < 35) {
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) chainMask[(y + dy) * W + (x + dx)] = 1;
      }
    }
  }
  for (let y = 585; y < 915; y++) {
    for (let x = 275; x < 575; x++) {
      if (!chainMask[y * W + x]) continue;
      let lx = x - 1;
      while (lx > 250 && chainMask[y * W + lx]) lx--;
      let rx = x + 1;
      while (rx < 595 && chainMask[y * W + rx]) rx++;
      const lc = getPx(coatTailsRaw, lx, y);
      const rc = getPx(coatTailsRaw, rx, y);
      if (lc[3] < 40 && rc[3] < 40) {
        setPx(skirtBackTail, x, y, 0, 0, 0, 0);
      } else if (lc[3] >= 40 && rc[3] >= 40) {
        const t = (x - lx) / Math.max(1, rx - lx);
        setPx(
          skirtBackTail, x, y,
          lc[0] * (1 - t) + rc[0] * t,
          lc[1] * (1 - t) + rc[1] * t,
          lc[2] * (1 - t) + rc[2] * t,
          lc[3] * (1 - t) + rc[3] * t
        );
      } else {
        const valid = lc[3] >= 40 ? lc : rc;
        const dist = lc[3] >= 40 ? x - lx : rx - x;
        if (dist <= 6) {
          setPx(skirtBackTail, x, y, valid[0], valid[1], valid[2], valid[3] * (1 - dist / 7));
        } else {
          setPx(skirtBackTail, x, y, 0, 0, 0, 0);
        }
      }
    }
  }
}

// 2g. Dangling accessories: split cleanly into waist_ribbon (central crimson waist bow) + strap_R & strap_L (silver cross chains)
const waistRibbon = copyRegion(danglingAcc, (x, y) => {
  if (y < 608 && x > 325 && x < 480) return 1;
  if (y >= 608 && y < 626 && x > 325 && x < 480) return smoothstep(626, 608, y);
  return 0;
});
const strapR = copyRegion(danglingAcc, (x, y) => (x < 332 && y >= 595 ? 1 : 0));
const strapL = copyRegion(danglingAcc, (x, y) => (x > 522 && y >= 595 ? 1 : 0));

// 2h. Gothic Bonnet Headdress: split vertically along bow roots with smooth overlap (zero horizontal seam!)
//     Side bows + hanging crosses sit behind ears/side locks; top bonnet brim + silver crown sits over hair_bangs.
const bowHeadR = pruneTinyComponents(copyRegion(bonnetRaw, (x, y) => {
  if (x <= 354) return 1;
  if (x < 372 && y >= 112) return smoothstep(372, 354, x);
  return 0;
}), 18);
const bowHeadL = pruneTinyComponents(copyRegion(bonnetRaw, (x, y) => {
  if (x >= 506) return 1;
  if (x > 488 && y >= 112) return smoothstep(488, 506, x);
  return 0;
}), 18);
const headdressTop = pruneTinyComponents(copyRegion(bonnetRaw, (x, y) => {
  if (x >= 352 && x <= 508 && y < 165) {
    const fadeL = smoothstep(352, 366, x);
    const fadeR = smoothstep(508, 494, x);
    const fadeY = y > 130 ? smoothstep(165, 130, y) : 1;
    return fadeL * fadeR * fadeY;
  }
  return 0;
}), 18);

// ---------------------------------------------------------------------------
// 3. Pointed Vampire Ears (Resampled sub-pixel from crisp NB3 ears_only onto master ear coords!)
// ---------------------------------------------------------------------------

const earR = createEmpty(W, H);
const earL = createEmpty(W, H);
{
  blitResampled(earR, earsOnlyRaw, 140, 327, 176, 80, 306, 208, 70, 32);
  blitResampled(earL, earsOnlyRaw, 546, 319, 176, 80, 485, 207, 70, 32);
}

// ---------------------------------------------------------------------------
// 4. Nose & Closed Mouth (Exact difference-matted from master_front vs face_earless!)
// ---------------------------------------------------------------------------

const nose = createEmpty(W, H);
{
  for (let y = 220; y <= 232; y++) {
    for (let x = 423; x <= 435; x++) {
      const m = getPx(master, x, y);
      const f = getPx(faceEarless, x, y);
      const darkness = (f[0] - m[0]) + (f[1] - m[1]) + (f[2] - m[2]);
      if (darkness > 16) {
        const a = clamp((darkness - 12) * 4.5, 0, 220);
        setPx(nose, x, y, m[0] - 12, m[1] - 14, m[2] - 12, a);
      }
    }
  }
}

const mouthClosed = createEmpty(W, H);
{
  for (let y = 244; y <= 255; y++) {
    for (let x = 420; x <= 444; x++) {
      const m = getPx(master, x, y);
      const f = getPx(faceEarless, x, y);
      const diff = Math.abs(m[0] - f[0]) + Math.abs(m[1] - f[1]) + Math.abs(m[2] - f[2]);
      if (diff > 18) {
        const alpha = clamp((diff - 14) / 72, 0, 1);
        const rr = clamp((m[0] - (1 - alpha) * f[0]) / Math.max(0.18, alpha), 70, 210);
        const gg = clamp((m[1] - (1 - alpha) * f[1]) / Math.max(0.18, alpha), 45, 165);
        const bb = clamp((m[2] - (1 - alpha) * f[2]) / Math.max(0.18, alpha), 55, 175);
        setPx(mouthClosed, x, y, rr, gg, bb, alpha * 255);
      }
    }
  }
}

// ---------------------------------------------------------------------------
// 5. Commercial 11-Layer Ruby-Crimson Eyes (Pixel-Exact Sleek Gothic Proportions!)
// ---------------------------------------------------------------------------

function buildVampireEye(isLeft) {
  // Exact pixel-verified eye geometry from master_front ASCII pixel map:
  // Right Eye (viewer left): iris cx=398.5, cy=219.2, rx=10.6, ry=7.8; sclera opening x=381..414, y=212..226
  // Left Eye (viewer right): iris cx=463.0, cy=214.2, rx=10.6, ry=7.8; sclera opening x=447..480, y=207..221
  const cx = isLeft ? 463.0 : 398.5;
  const cy = isLeft ? 214.2 : 219.2;
  const irisRx = 10.6;
  const irisRy = 8.2;

  const scCx = isLeft ? 463.5 : 397.8;
  const scCy = cy + 0.2;
  const scRx = 16.4;
  const scRy = 7.4;

  const xMin = Math.floor(scCx - scRx - 8);
  const xMax = Math.ceil(scCx + scRx + 8);
  const yMin = Math.floor(scCy - scRy - 10);
  const yMax = Math.ceil(scCy + scRy + 5);

  const sclera = createEmpty(W, H);
  const iris = createEmpty(W, H);
  const pupil = createEmpty(W, H);
  const irisGlow = createEmpty(W, H);
  const hlSub = createEmpty(W, H);
  const hlMain = createEmpty(W, H);
  const starry = createEmpty(W, H);
  const lashesLower = createEmpty(W, H);
  const lashesUpper = createEmpty(W, H);
  const crease = createEmpty(W, H);
  const closed = createEmpty(W, H);

  // 5a. Sclera (Stencil Mask): sleek half-lidded gothic almond opening with cool upper lid shadow
  rasterizeSS(sclera, scCx - scRx - 3, scCy - scRy - 3, scCx + scRx + 3, scCy + scRy + 3, (fx, fy) => {
    const dir = isLeft ? 1 : -1;
    // Slight subtle gothic upward slant toward outer corner
    const slopeY = -(fx - scCx) * dir * 0.05;
    const dx = (fx - scCx) / scRx;
    const dy = (fy - (scCy + slopeY)) / scRy;
    if (Math.abs(dx) >= 1) return null;
    // Slightly flatter upper eyelid (characteristic aloof gothic anime gaze!) + soft curved lower lid
    const yArchTop = -Math.pow(Math.max(0, 1 - dx * dx), 0.42) * 0.86;
    const yArchBot = Math.pow(Math.max(0, 1 - dx * dx), 0.56) * 0.90;
    if (dy < yArchTop || dy > yArchBot) return null;
    const distTop = (dy - yArchTop) / Math.max(0.15, yArchBot - yArchTop);
    const edgeA = Math.min(
      smoothstep(0, 0.11, dy - yArchTop),
      smoothstep(0, 0.11, yArchBot - dy),
      smoothstep(1.0, 0.88, Math.abs(dx))
    );
    const upperShade = Math.max(0, 1 - distTop / 0.46);
    const r = 252 - upperShade * 48;
    const g = 248 - upperShade * 54;
    const b = 253 - upperShade * 36;
    return [r, g, b, edgeA * 255];
  });

  // 5b. Ruby-Crimson Iris (rich jewel depth + blended with actual master ruby pixels!)
  rasterizeSS(iris, cx - irisRx - 3, cy - irisRy - 3, cx + irisRx + 3, cy + irisRy + 3, (fx, fy) => {
    const dx = (fx - cx) / (irisRx * 1.02);
    const dy = (fy - (cy + 0.4)) / (irisRy * 1.06);
    const d = Math.hypot(dx, dy);
    if (d > 1.02) return null;
    const edgeA = d < 0.84 ? 1 : smoothstep(1.02, 0.84, d);

    const vNorm = clamp((dy + 1) * 0.5, 0, 1);
    const rimDark = smoothstep(0.68, 0.98, d);
    let r = 88 + vNorm * 144 - rimDark * 60;
    let g = 14 + Math.pow(vNorm, 1.85) * 52 - rimDark * 12;
    let b = 36 + Math.pow(vNorm, 1.5) * 58 - rimDark * 20;

    const ang = Math.atan2(dy, dx);
    const fiber = Math.sin(ang * 14) * 0.5 + 0.5;
    const fiberW = smoothstep(0.24, 0.54, d) * smoothstep(0.95, 0.65, d) * 15;
    r += fiber * fiberW;
    g += fiber * fiberW * 0.22;
    b += fiber * fiberW * 0.34;

    const mp = getPx(master, fx, fy);
    const mLum = 0.299 * mp[0] + 0.587 * mp[1] + 0.114 * mp[2];
    const isAuthenticRuby = mp[3] > 200 && mp[0] - mp[1] > 34 && mLum > 30 && mLum < 205 && d < 0.86 && dy > -0.58;
    if (isAuthenticRuby) {
      r = r * 0.35 + mp[0] * 0.65;
      g = g * 0.35 + mp[1] * 0.65;
      b = b * 0.35 + mp[2] * 0.65;
    }

    // Crisp upper lid cast shadow across top 35% of iris
    const topLid = smoothstep(-0.08, -0.78, dy);
    r *= 1 - topLid * 0.62;
    g *= 1 - topLid * 0.66;
    b *= 1 - topLid * 0.52;

    return [r, g, b, edgeA * 255];
  });

  // 5c. Independent Vampire Pupil (sleek dark obsidian-garnet vertical oval)
  const pRx = irisRx * 0.28;
  const pRy = irisRy * 0.44;
  rasterizeSS(pupil, cx - pRx - 3, cy - pRy - 3, cx + pRx + 3, cy + pRy + 3, (fx, fy) => {
    const dx = (fx - cx) / pRx;
    const dy = (fy - (cy + 0.4)) / pRy;
    const d = Math.hypot(dx, dy);
    if (d > 1.05) return null;
    const a = smoothstep(1.05, 0.5, d);
    return [32, 8, 18, a * 245];
  });

  // 5d. Luminous Crimson Lower Iris Crescent Glow
  rasterizeSS(irisGlow, cx - irisRx, cy - 1, cx + irisRx, cy + irisRy + 2, (fx, fy) => {
    const dx = (fx - cx) / (irisRx * 0.80);
    const dy = (fy - (cy + irisRy * 0.45)) / (irisRy * 0.42);
    const d = Math.hypot(dx, dy);
    if (d > 1.0) return null;
    const innerD = Math.hypot(dx * 1.12, (fy - (cy + irisRy * 0.14)) / (irisRy * 0.45));
    if (innerD < 0.60) return null;
    const a = smoothstep(1.0, 0.25, d) * smoothstep(0.60, 0.86, innerD);
    return [255, 88, 132, a * 215];
  });

  // 5e. Main Glossy Jelly Highlight (crisp upper-left anime glint)
  const hmX = cx - irisRx * 0.42;
  const hmY = cy - irisRy * 0.26;
  rasterizeSS(hlMain, hmX - 5, hmY - 5, hmX + 5, hmY + 5, (fx, fy) => {
    const d = Math.hypot((fx - hmX) / 2.6, (fy - hmY) / 2.1);
    if (d > 1.0) return null;
    const a = smoothstep(1.0, 0.30, d);
    return [255, 248, 252, a * 250];
  });

  // 5f. Secondary Highlight (delicate lower-right rosy sparkle)
  const hsX = cx + irisRx * 0.40;
  const hsY = cy + irisRy * 0.32;
  rasterizeSS(hlSub, hsX - 4, hsY - 4, hsX + 4, hsY + 4, (fx, fy) => {
    const d = Math.hypot((fx - hsX) / 1.7, (fy - hsY) / 1.5);
    if (d > 1.0) return null;
    const a = smoothstep(1.0, 0.32, d);
    return [255, 224, 238, a * 230];
  });

  // 5g. Gothic Crimson-Gold Starry Sparkle Overlay (✦)
  rasterizeSS(starry, cx - irisRx, cy - irisRy, cx + irisRx, cy + irisRy, (fx, fy) => {
    const dx = fx - cx;
    const dy = fy - (cy + 0.5);
    const ax = Math.abs(dx) / (irisRx * 0.68);
    const ay = Math.abs(dy) / (irisRy * 0.72);
    const starVal = Math.pow(ax, 0.52) + Math.pow(ay, 0.52);
    let col = null;
    if (starVal < 1.0) {
      const core = smoothstep(1.0, 0.35, starVal);
      col = [255, 220 + core * 35, 228 + core * 27, smoothstep(1.0, 0.60, starVal) * 248];
    }
    const g1 = Math.abs(fx - (cx - irisRx * 0.46)) + Math.abs(fy - (cy + irisRy * 0.36));
    if (g1 < 2.2) {
      const ga = smoothstep(2.2, 0.7, g1) * 235;
      if (!col || ga > col[3]) col = [255, 240, 246, ga];
    }
    return col;
  });

  // 5h. Upper Eyelashes: authentic gothic winged lash directly extracted from master_front + smooth unbroken arch!
  for (let y = Math.floor(scCy - scRy - 4); y <= Math.ceil(scCy + 1); y++) {
    for (let x = xMin; x <= xMax; x++) {
      const m = getPx(master, x, y);
      const f = getPx(faceEarless, x, y);
      if (m[3] < 30) continue;
      const lum = 0.299 * m[0] + 0.587 * m[1] + 0.114 * m[2];
      const isSilverHair = m[2] >= m[0] - 2 && lum > 112;
      const isRubyIris = m[0] - m[1] > 48 && y > scCy - 2.5;
      if (!isSilverHair && !isRubyIris && lum < 120) {
        const diff = Math.abs(m[0] - f[0]) + Math.abs(m[1] - f[1]) + Math.abs(m[2] - f[2]);
        if (diff > 75) {
          const a = clamp((125 - lum) * 3.0, 0, 255);
          setPx(lashesUpper, x, y, Math.min(m[0], 62), Math.min(m[1], 24), Math.min(m[2], 36), a);
        }
      }
    }
  }
  {
    const dir = isLeft ? 1 : -1;
    const pInner = [scCx - dir * scRx * 1.02, scCy - scRy * 0.22];
    const pMid = [scCx + dir * scRx * 0.08, scCy - scRy * 1.06];
    const pOuter = [scCx + dir * scRx * 1.24, scCy - scRy * 0.42];
    const upperPts = buildQuadPolyline(pInner, pMid, pOuter, 32);
    // Delicate gothic outer lash flick
    const flickPts = [
      [scCx + dir * scRx * 0.92, scCy - scRy * 0.62],
      [scCx + dir * scRx * 1.32, scCy - scRy * 0.88],
    ];
    rasterizeSS(lashesUpper, xMin - 2, yMin, xMax + 3, scCy + 2, (fx, fy) => {
      const r1 = samplePolylineDist(fx, fy, upperPts);
      const th1 = 1.15 + Math.sin(r1.t * Math.PI) * 1.45 + (r1.t > 0.7 ? (r1.t - 0.7) * 1.8 : 0);
      let a = r1.dist <= th1 + 0.9 ? smoothstep(th1 + 0.85, th1 * 0.4, r1.dist) : 0;

      const r2 = samplePolylineDist(fx, fy, flickPts);
      const th2 = 1.05 * (1 - r2.t * 0.75);
      if (r2.dist <= th2 + 0.8) {
        a = Math.max(a, smoothstep(th2 + 0.75, th2 * 0.25, r2.dist) * 0.92);
      }
      if (a <= 0.01) return null;
      return [48, 18, 30, a * 245];
    });
  }

  // 5i. Lower Eyelashes (delicate dark-rose rim + subtle crimson lower-lid shadow)
  {
    const dir = isLeft ? 1 : -1;
    const pInner = [scCx - dir * scRx * 0.72, scCy + scRy * 0.78];
    const pMid = [scCx, scCy + scRy * 0.98];
    const pOuter = [scCx + dir * scRx * 0.88, scCy + scRy * 0.66];
    const lowerPts = buildQuadPolyline(pInner, pMid, pOuter, 24);
    rasterizeSS(lashesLower, xMin, scCy, xMax, yMax + 2, (fx, fy) => {
      const { dist, t } = samplePolylineDist(fx, fy, lowerPts);
      const thickness = 0.48 + Math.sin(t * Math.PI) * 0.48;
      if (dist > thickness + 0.9) return null;
      const a = smoothstep(thickness + 0.8, thickness * 0.25, dist);
      return [112, 46, 64, a * 205];
    });
  }

  // 5j. Double Eyelid Crease (crisp delicate arc above upper lash)
  {
    const dir = isLeft ? 1 : -1;
    const pInner = [scCx - dir * scRx * 0.76, scCy - scRy * 1.24];
    const pMid = [scCx + dir * scRx * 0.04, scCy - scRy * 1.66];
    const pOuter = [scCx + dir * scRx * 0.82, scCy - scRy * 1.28];
    const creasePts = buildQuadPolyline(pInner, pMid, pOuter, 24);
    rasterizeSS(crease, xMin, yMin - 5, xMax, scCy, (fx, fy) => {
      const { dist, t } = samplePolylineDist(fx, fy, creasePts);
      const thickness = 0.36 + Math.sin(t * Math.PI) * 0.30;
      if (dist > thickness + 0.75) return null;
      const a = smoothstep(thickness + 0.7, thickness * 0.25, dist);
      return [132, 88, 102, a * 180];
    });
  }

  // 5k. Happy Curved Closed-Smile Eye (matching the reference EXPRESSION middle panel!)
  {
    const dir = isLeft ? 1 : -1;
    const pInner = [scCx - dir * scRx * 0.92, scCy + scRy * 0.24];
    const pMid = [scCx + dir * scRx * 0.04, scCy - scRy * 0.82];
    const pOuter = [scCx + dir * scRx * 1.15, scCy + scRy * 0.12];
    const closedPts = buildQuadPolyline(pInner, pMid, pOuter, 32);
    const wingPts = [
      [scCx + dir * scRx * 0.92, scCy - scRy * 0.06],
      [scCx + dir * scRx * 1.24, scCy - scRy * 0.34],
    ];
    rasterizeSS(closed, xMin - 3, yMin, xMax + 3, yMax, (fx, fy) => {
      const r1 = samplePolylineDist(fx, fy, closedPts);
      const th1 = 1.05 + Math.sin(r1.t * Math.PI) * 1.35;
      let a = r1.dist <= th1 + 0.9 ? smoothstep(th1 + 0.8, th1 * 0.38, r1.dist) : 0;

      const r2 = samplePolylineDist(fx, fy, wingPts);
      const th2 = 0.95 * (1 - r2.t * 0.68);
      if (r2.dist <= th2 + 0.8) {
        a = Math.max(a, smoothstep(th2 + 0.75, th2 * 0.28, r2.dist) * 0.92);
      }
      if (a <= 0.01) return null;
      return [48, 20, 32, a * 245];
    });
  }

  return {
    sclera, iris, pupil, irisGlow, hlSub, hlMain, starry,
    lashesLower, lashesUpper, crease, closed,
    center: [cx, cy],
  };
}

const eyeR = buildVampireEye(false);
const eyeL = buildVampireEye(true);

// ---------------------------------------------------------------------------
// 6. Eyebrows (Clean unbroken tapered silver-charcoal curves for 透眉 over bangs!)
// ---------------------------------------------------------------------------

function buildBrow(isLeft) {
  const brow = createEmpty(W, H);
  const dir = isLeft ? 1 : -1;
  const cx = isLeft ? 464 : 395;
  const cy = isLeft ? 185.0 : 187.0;
  const pInner = [cx - dir * 17, cy + 2.2];
  const pMid = [cx, cy - 1.5];
  const pOuter = [cx + dir * 17, cy + 2.0];
  const pts = buildQuadPolyline(pInner, pMid, pOuter, 24);
  rasterizeSS(brow, cx - 22, cy - 8, cx + 22, cy + 10, (fx, fy) => {
    const { dist, t } = samplePolylineDist(fx, fy, pts);
    const thickness = 0.58 + Math.sin(t * Math.PI) * 0.65;
    if (dist > thickness + 0.85) return null;
    const a = smoothstep(thickness + 0.75, thickness * 0.3, dist);
    return [92, 82, 96, a * 225];
  });
  return brow;
}

const browR = buildBrow(false);
const browL = buildBrow(true);

// ---------------------------------------------------------------------------
// 7. Commercial 6-Layer AIUEO / VBridger Mouth with Signature Vampire Fangs!
// ---------------------------------------------------------------------------

const mouthCenter = [432.0, 249.5];
const mouthCavity = createEmpty(W, H);
const mouthTongue = createEmpty(W, H);
const mouthTeeth = createEmpty(W, H);
const mouthLipOpen = createEmpty(W, H);
const mouthPout = createEmpty(W, H);

{
  const mcx = mouthCenter[0];
  const mcy = mouthCenter[1] + 2.5;
  const rx = 14.0;
  const ry = 10.2;

  function mouthSignedDist(fx, fy) {
    const nx = (fx - mcx) / rx;
    if (Math.abs(nx) >= 1.05) return 99;
    const upperY = mcy - ry * 0.42 - Math.cos(nx * Math.PI * 0.5) * 1.4 + nx * nx * 2.2;
    const lowerY = mcy + ry * 0.92 * Math.sqrt(Math.max(0, 1 - nx * nx * 0.96));
    if (fy < upperY) return upperY - fy;
    if (fy > lowerY) return fy - lowerY;
    const distTop = fy - upperY;
    const distBot = lowerY - fy;
    const distSide = (1 - Math.abs(nx)) * rx;
    return -Math.min(distTop, distBot, distSide);
  }

  rasterizeSS(mouthCavity, mcx - rx - 3, mcy - ry - 3, mcx + rx + 3, mcy + ry + 3, (fx, fy) => {
    const sd = mouthSignedDist(fx, fy);
    if (sd > 0.8) return null;
    const a = smoothstep(0.8, -0.7, sd);
    const vNorm = clamp((fy - (mcy - ry * 0.5)) / (ry * 1.5), 0, 1);
    return [74 + vNorm * 58, 22 + vNorm * 22, 36 + vNorm * 26, a * 255];
  });

  rasterizeSS(mouthTongue, mcx - rx, mcy - 2, mcx + rx, mcy + ry + 3, (fx, fy) => {
    const dx = (fx - mcx) / (rx * 0.78);
    const dy = (fy - (mcy + ry * 0.56)) / (ry * 0.56);
    const d = Math.hypot(dx, dy);
    if (d > 1.05) return null;
    const a = smoothstep(1.05, 0.72, d);
    const hi = smoothstep(0.65, 0.0, Math.hypot(dx * 1.1, (dy + 0.35) * 1.4));
    return [228 + hi * 22, 114 + hi * 46, 136 + hi * 38, a * 248];
  });

  rasterizeSS(mouthTeeth, mcx - rx, mcy - ry, mcx + rx, mcy + 6, (fx, fy) => {
    const nx = (fx - mcx) / (rx * 0.95);
    if (Math.abs(nx) > 1.0) return null;
    const gumY = mcy - ry * 0.62;
    const fangL = Math.max(0, 1 - Math.abs(nx - 0.52) / 0.20) * 4.4;
    const fangR = Math.max(0, 1 - Math.abs(nx + 0.52) / 0.20) * 4.4;
    const edgeY = mcy - ry * 0.14 + Math.max(fangL, fangR) - nx * nx * 0.8;
    if (fy < gumY - 1 || fy > edgeY + 0.8) return null;
    const a = Math.min(
      smoothstep(gumY - 0.8, gumY + 0.5, fy),
      smoothstep(edgeY + 0.7, edgeY - 0.6, fy)
    );
    const tipT = clamp((fy - gumY) / Math.max(1, edgeY - gumY), 0, 1);
    return [240 + tipT * 15, 236 + tipT * 19, 246 + tipT * 9, a * 255];
  });

  rasterizeSS(mouthLipOpen, mcx - rx - 3, mcy - ry - 3, mcx + rx + 3, mcy + ry + 3, (fx, fy) => {
    const sd = mouthSignedDist(fx, fy);
    const isUpper = fy < mcy - 0.5;
    const thick = isUpper ? 1.15 : 0.72;
    const dRing = Math.abs(sd);
    if (dRing > thick + 0.8) return null;
    const a = smoothstep(thick + 0.7, thick * 0.25, dRing);
    return [72, 32, 46, a * (isUpper ? 240 : 185)];
  });

  const prx = 6.2;
  const pry = 6.0;
  const pcy = mouthCenter[1] + 1.2;
  rasterizeSS(mouthPout, mcx - prx - 3, pcy - pry - 3, mcx + prx + 3, pcy + pry + 3, (fx, fy) => {
    const d = Math.hypot((fx - mcx) / prx, (fy - pcy) / pry);
    if (d > 1.22) return null;
    if (d <= 0.88) {
      const vNorm = clamp((fy - (pcy - pry)) / (2 * pry), 0, 1);
      let r = 82 + vNorm * 120;
      let g = 26 + Math.pow(vNorm, 1.8) * 76;
      let b = 42 + Math.pow(vNorm, 1.5) * 78;
      if (fy < pcy - pry * 0.35 && Math.abs(fx - mcx) < prx * 0.55) {
        r = 246; g = 242; b = 250;
      }
      return [r, g, b, 250];
    }
    const ring = Math.abs(d - 0.96);
    const a = smoothstep(0.24, 0.04, ring);
    return [78, 36, 50, a * 235];
  });
}

// ---------------------------------------------------------------------------
// 8. Front Hair Bangs & Cheek-Framing Side Locks (Exact Pixel-Matted from master_front!)
// ---------------------------------------------------------------------------

function isCoolSilverHairPixel(r, g, b) {
  const lum = 0.299 * r + 0.587 * g + 0.114 * b;
  const warmRed = r - g;
  const coolDiff = b - r;
  if (warmRed > 24 && r > 70) return false;
  if (r > 236 && r - b >= 7 && g > 210) return false;
  if (coolDiff >= -5 && lum >= 95 && lum <= 252) return true;
  if (lum < 115 && Math.abs(r - b) <= 22 && warmRed <= 18) return true;
  return false;
}

const hairBangs = createEmpty(W, H);
{
  for (let y = 84; y <= 226; y++) {
    for (let x = 354; x <= 506; x++) {
      const leftEdge = y < 148 ? 354 : 368 + smoothstep(148, 226, y) * 6;
      const rightEdge = y < 148 ? 506 : 492 - smoothstep(148, 226, y) * 6;
      if (x < leftEdge || x > rightEdge) continue;

      // Only exclude pixels strictly inside the actual eye opening/lashes (keeping all wispy bang tips above y=208 / 202!)
      const inEyeR = x >= 373 && x <= 415 && y >= 208 && y <= 227;
      const inEyeL = x >= 445 && x <= 486 && y >= 202 && y <= 223;
      if (inEyeR || inEyeL) continue;

      const m = getPx(master, x, y);
      const f = getPx(faceEarless, x, y);
      const bn = getPx(bonnetRaw, x, y);

      if (y < 126 && bn[3] > 140) {
        const bh = getPx(backHair, x, y);
        if (bh[3] > 60) {
          const edgeFade = smoothstep(84, 96, y);
          setPx(hairBangs, x, y, bh[0], bh[1], bh[2], bh[3] * edgeFade);
        }
        continue;
      }

      if (m[3] < 20) continue;

      const diff = Math.abs(m[0] - f[0]) + Math.abs(m[1] - f[1]) + Math.abs(m[2] - f[2]);
      if (f[3] < 60) {
        if (isCoolSilverHairPixel(m[0], m[1], m[2])) {
          setPx(hairBangs, x, y, m[0], m[1], m[2], m[3]);
        }
        continue;
      }

      const inBrowZone =
        y >= 180 && y <= 192 && ((x >= 375 && x <= 412) || (x >= 446 && x <= 483));
      const mLum = 0.299 * m[0] + 0.587 * m[1] + 0.114 * m[2];
      if (inBrowZone && mLum < 155) {
        const up = getPx(master, x, y - 3);
        const dn = getPx(master, x, y + 3);
        const upSkin = up[0] > 235 && up[0] - up[2] >= 5;
        const dnSkin = dn[0] > 235 && dn[0] - dn[2] >= 5;
        if (upSkin && dnSkin) continue;
        if (isCoolSilverHairPixel(up[0], up[1], up[2])) {
          setPx(hairBangs, x, y, up[0], up[1], up[2], 245);
          continue;
        }
      }

      if (diff > 10 && isCoolSilverHairPixel(m[0], m[1], m[2])) {
        const alpha = y < 162 ? clamp(diff / 20, 0, 1) : clamp((diff - 8) / 28, 0, 1);
        if (alpha > 0.04) {
          const sideFade = Math.min(
            smoothstep(leftEdge, leftEdge + 5, x),
            smoothstep(rightEdge, rightEdge - 5, x)
          );
          const unmixA = Math.max(0.28, alpha);
          const hr = clamp((m[0] - (1 - alpha) * f[0]) / unmixA, 45, 242);
          const hg = clamp((m[1] - (1 - alpha) * f[1]) / unmixA, 45, 242);
          const hb = clamp((m[2] - (1 - alpha) * f[2]) / unmixA, 55, 250);
          setPx(hairBangs, x, y, hr, hg, hb, alpha * sideFade * 255);
        }
      }
    }
  }
}
pruneTinyComponents(hairBangs, 10);

function buildSideHair(isLeft) {
  const side = createEmpty(W, H);
  const x0 = isLeft ? 464 : 326;
  const x1 = isLeft ? 536 : 398;
  const y0 = 112;
  const y1 = 355;

  for (let y = y0; y <= y1; y++) {
    for (let x = x0; x <= x1; x++) {
      const m = getPx(master, x, y);
      if (m[3] < 20) continue;

      const bn = getPx(bonnetRaw, x, y);
      if (bn[3] > 100 && !isCoolSilverHairPixel(m[0], m[1], m[2])) continue;
      if (!isLeft && bn[3] > 140 && x < 366 && y > 165) continue;
      if (isLeft && bn[3] > 140 && x > 498 && y > 165) continue;

      if (y >= 206 && y <= 242) {
        if ((!isLeft && x < 354) || (isLeft && x > 506)) {
          if (m[0] > 215 && m[0] - m[2] >= 6) continue;
        }
      }

      const f = getPx(faceEarless, x, y);
      if (f[3] > 100) {
        const innerLimit = isLeft
          ? (y < 230 ? 482 : 468)
          : (y < 230 ? 380 : 392);
        if ((isLeft && x < innerLimit) || (!isLeft && x > innerLimit)) continue;
        const diff = Math.abs(m[0] - f[0]) + Math.abs(m[1] - f[1]) + Math.abs(m[2] - f[2]);
        if (diff < 12) continue;
      }

      const lum = 0.299 * m[0] + 0.587 * m[1] + 0.114 * m[2];
      // Exclude dark choker / collar / dress pixels along & below the lower jawline (keep ONLY bright silver hair!)
      if (y > 228 && lum < 138) continue;

      if (!isCoolSilverHairPixel(m[0], m[1], m[2])) continue;

      const topFade = smoothstep(112, 132, y);
      const botFade = smoothstep(355, 325, y);
      const alpha = (m[3] / 255) * topFade * botFade;
      if (alpha > 0.03) {
        setPx(side, x, y, m[0], m[1], m[2], alpha * 255);
      }
    }
  }
  return pruneTinyComponents(side, 14);
}

const hairSideR = buildSideHair(false);
const hairSideL = buildSideHair(true);

// ---------------------------------------------------------------------------
// 9. Build Crisp 256x256 Portrait Avatar (face + crown)
// ---------------------------------------------------------------------------

const avatarPng = createEmpty(256, 256);
blitResampled(avatarPng, master, 282, 24, 300, 300, 0, 0, 256, 256);

// ---------------------------------------------------------------------------
// 10. Register All 53 Commercial Live2D Parts Atomically (schema: 2)
// ---------------------------------------------------------------------------

const headPivot = [430.0, 270.0];
const neckPivot = [430.0, 298.0];

const writer = createAtomicPackWriter(TARGET_DIR, PACK_ID, W, H);

try {
  // Rear wings, back hair & jagged crimson coat-tails behind body/legs
  writer.registerPart({ id: 'wing_R', name: 'Right Bat Wing', nameZh: '右蝙蝠翼（呼吸振翅）', group: 'accessory', png: wingR, pivotPx: [345, 412], meshCols: 12, meshRows: 10 });
  writer.registerPart({ id: 'wing_L', name: 'Left Bat Wing', nameZh: '左蝙蝠翼（呼吸振翅）', group: 'accessory', png: wingL, pivotPx: [516, 412], meshCols: 12, meshRows: 10 });
  writer.registerPart({ id: 'back_hair', name: 'Silver Back Hair (3-Step)', nameZh: '银白波浪后发（三段摆锤）', group: 'hair', png: backHair, pivotPx: [430, 178], meshCols: 16, meshRows: 14 });
  writer.registerPart({ id: 'skirt_back_tail', name: 'Crimson Bat Coat-Tails', nameZh: '绯红蝠翼燕尾后摆', group: 'body', png: skirtBackTail, pivotPx: [430, 440], meshCols: 16, meshRows: 14 });

  // Arms, inner body (high-density 16x36 for unified Body->Neck->Head FK), neck shadow, tiered skirt & bodice
  writer.registerPart({ id: 'arm_R', name: 'Right Gothic Bell Sleeve', nameZh: '右哥特荷叶袖与手', group: 'body', png: armR, pivotPx: [350, 342], meshCols: 10, meshRows: 14 });
  writer.registerPart({ id: 'arm_L', name: 'Left Gothic Bell Sleeve', nameZh: '左哥特荷叶袖与手', group: 'body', png: armL, pivotPx: [510, 342], meshCols: 10, meshRows: 14 });
  writer.registerPart({ id: 'body_inner', name: 'Body, Extended Neck & Boots', nameZh: '延伸颈、躯干与哥特厚底靴', group: 'body', png: bodyInner, pivotPx: neckPivot, meshCols: 16, meshRows: 36 });
  writer.registerPart({ id: 'neck_shadow', name: 'Dynamic Chin Shadow', nameZh: '动态下颌颈影', group: 'body', png: neckShadow, pivotPx: [430, 276], meshCols: 6, meshRows: 4, clipBy: 'body_inner' });
  writer.registerPart({ id: 'skirt_pleated', name: 'Tiered Gothic Lolita Skirt', nameZh: '黑红哥特洛丽塔蓬蓬裙', group: 'body', png: skirtPleated, pivotPx: [430, 434], meshCols: 16, meshRows: 14 });
  writer.registerPart({ id: 'jacket_torso', name: 'Laced Gothic Corset Bodice', nameZh: '哥特束腰上衣与红宝石胸针', group: 'body', png: jacketTorsoClean, pivotPx: [430, 360], meshCols: 14, meshRows: 12 });

  // Independent swaying waist bow & dangling silver cross chains
  writer.registerPart({ id: 'waist_ribbon', name: 'Crimson Waist Bow & Ribbons', nameZh: '绯红腰间大蝴蝶结与飘带', group: 'accessory', png: waistRibbon, pivotPx: [396, 435], meshCols: 10, meshRows: 14 });
  writer.registerPart({ id: 'strap_R', name: 'Right Silver Cross Chain', nameZh: '右垂坠银十字架链', group: 'accessory', png: strapR, pivotPx: [306, 610], meshCols: 6, meshRows: 14 });
  writer.registerPart({ id: 'strap_L', name: 'Left Silver Cross Chain', nameZh: '左垂坠银十字架链', group: 'accessory', png: strapL, pivotPx: [544, 608], meshCols: 6, meshRows: 14 });

  // Headgear side velvet bows & dangling cross pendants (behind pointed ears & side locks!)
  writer.registerPart({ id: 'bow_head_R', name: 'Right Bonnet Bow & Cross', nameZh: '右蕾丝蝴蝶结与十字架吊坠', group: 'accessory', png: bowHeadR, pivotPx: [345, 145], meshCols: 8, meshRows: 12 });
  writer.registerPart({ id: 'bow_head_L', name: 'Left Bonnet Bow & Cross', nameZh: '左蕾丝蝴蝶结与十字架吊坠', group: 'accessory', png: bowHeadL, pivotPx: [515, 145], meshCols: 8, meshRows: 12 });

  // Pointed vampire ears (negative X parallax!), earless porcelain face (4x4 Bezier), nose
  writer.registerPart({ id: 'ear_R', name: 'Right Pointed Vampire Ear', nameZh: '右尖耳（反视差景深）', group: 'head', png: earR, pivotPx: [365, 224], meshCols: 6, meshRows: 4 });
  writer.registerPart({ id: 'ear_L', name: 'Left Pointed Vampire Ear', nameZh: '左尖耳（反视差景深）', group: 'head', png: earL, pivotPx: [495, 224], meshCols: 6, meshRows: 4 });
  writer.registerPart({ id: 'face_base', name: 'Earless Porcelain Face', nameZh: '无耳苍白脸部底模', group: 'head', png: faceEarless, pivotPx: headPivot, meshCols: 14, meshRows: 14 });
  writer.registerPart({ id: 'nose', name: 'Nose (+2.5D Parallax)', nameZh: '鼻尖（高景深视差）', group: 'face', png: nose, pivotPx: [429, 226], meshCols: 2, meshRows: 2 });

  // Commercial 11-Layer Ruby-Crimson Eye Jelly + Independent Pupil + Glow + Starry (22 parts)
  writer.registerPart({ id: 'eye_R_sclera', name: 'Right Sclera (Mask)', nameZh: '右眼眼白（蒙版）', group: 'face', png: eyeR.sclera, pivotPx: eyeR.center, meshCols: 8, meshRows: 4 });
  writer.registerPart({ id: 'eye_L_sclera', name: 'Left Sclera (Mask)', nameZh: '左眼眼白（蒙版）', group: 'face', png: eyeL.sclera, pivotPx: eyeL.center, meshCols: 8, meshRows: 4 });
  writer.registerPart({ id: 'eye_R_iris', name: 'Right Ruby Iris', nameZh: '右眼绯红虹膜', group: 'face', png: eyeR.iris, pivotPx: eyeR.center, meshCols: 6, meshRows: 6, clipBy: 'eye_R_sclera' });
  writer.registerPart({ id: 'eye_L_iris', name: 'Left Ruby Iris', nameZh: '左眼绯红虹膜', group: 'face', png: eyeL.iris, pivotPx: eyeL.center, meshCols: 6, meshRows: 6, clipBy: 'eye_L_sclera' });
  writer.registerPart({ id: 'eye_R_pupil', name: 'Right Independent Pupil', nameZh: '右眼独立深瞳孔', group: 'face', png: eyeR.pupil, pivotPx: eyeR.center, meshCols: 4, meshRows: 4, clipBy: 'eye_R_sclera' });
  writer.registerPart({ id: 'eye_L_pupil', name: 'Left Independent Pupil', nameZh: '左眼独立深瞳孔', group: 'face', png: eyeL.pupil, pivotPx: eyeL.center, meshCols: 4, meshRows: 4, clipBy: 'eye_L_sclera' });
  writer.registerPart({ id: 'eye_R_iris_glow', name: 'Right Crimson Crescent Glow', nameZh: '右眼绯红下缘微光', group: 'face', png: eyeR.irisGlow, pivotPx: eyeR.center, meshCols: 4, meshRows: 4, clipBy: 'eye_R_sclera' });
  writer.registerPart({ id: 'eye_L_iris_glow', name: 'Left Crimson Crescent Glow', nameZh: '左眼绯红下缘微光', group: 'face', png: eyeL.irisGlow, pivotPx: eyeL.center, meshCols: 4, meshRows: 4, clipBy: 'eye_L_sclera' });
  writer.registerPart({ id: 'eye_R_highlight_sub', name: 'Right Sub Highlight', nameZh: '右眼次高光', group: 'face', png: eyeR.hlSub, pivotPx: eyeR.center, meshCols: 4, meshRows: 4, clipBy: 'eye_R_sclera' });
  writer.registerPart({ id: 'eye_L_highlight_sub', name: 'Left Sub Highlight', nameZh: '左眼次高光', group: 'face', png: eyeL.hlSub, pivotPx: eyeL.center, meshCols: 4, meshRows: 4, clipBy: 'eye_L_sclera' });
  writer.registerPart({ id: 'eye_R_highlight_main', name: 'Right Main Jelly Highlight', nameZh: '右眼果冻主高光', group: 'face', png: eyeR.hlMain, pivotPx: eyeR.center, meshCols: 4, meshRows: 4, clipBy: 'eye_R_sclera' });
  writer.registerPart({ id: 'eye_L_highlight_main', name: 'Left Main Jelly Highlight', nameZh: '左眼果冻主高光', group: 'face', png: eyeL.hlMain, pivotPx: eyeL.center, meshCols: 4, meshRows: 4, clipBy: 'eye_L_sclera' });
  writer.registerPart({ id: 'eye_R_starry', name: 'Right Gothic Starry Glint', nameZh: '右眼哥特星芒（星星眼）', group: 'face', png: eyeR.starry, pivotPx: eyeR.center, meshCols: 4, meshRows: 4, clipBy: 'eye_R_sclera', includeInSanity: false });
  writer.registerPart({ id: 'eye_L_starry', name: 'Left Gothic Starry Glint', nameZh: '左眼哥特星芒（星星眼）', group: 'face', png: eyeL.starry, pivotPx: eyeL.center, meshCols: 4, meshRows: 4, clipBy: 'eye_L_sclera', includeInSanity: false });
  writer.registerPart({ id: 'eye_R_lashes_lower', name: 'Right Lower Lash', nameZh: '右眼下睫毛', group: 'face', png: eyeR.lashesLower, pivotPx: eyeR.center, meshCols: 6, meshRows: 2 });
  writer.registerPart({ id: 'eye_L_lashes_lower', name: 'Left Lower Lash', nameZh: '左眼下睫毛', group: 'face', png: eyeL.lashesLower, pivotPx: eyeL.center, meshCols: 6, meshRows: 2 });
  writer.registerPart({ id: 'eye_R_lashes_upper', name: 'Right Upper Lash (Path)', nameZh: '右眼上睫毛（路径变形）', group: 'face', png: eyeR.lashesUpper, pivotPx: eyeR.center, meshCols: 8, meshRows: 4 });
  writer.registerPart({ id: 'eye_L_lashes_upper', name: 'Left Upper Lash (Path)', nameZh: '左眼上睫毛（路径变形）', group: 'face', png: eyeL.lashesUpper, pivotPx: eyeL.center, meshCols: 8, meshRows: 4 });
  writer.registerPart({ id: 'eye_R_crease', name: 'Right Eyelid Crease', nameZh: '右眼双眼皮褶皱', group: 'face', png: eyeR.crease, pivotPx: eyeR.center, meshCols: 6, meshRows: 2 });
  writer.registerPart({ id: 'eye_L_crease', name: 'Left Eyelid Crease', nameZh: '左眼双眼皮褶皱', group: 'face', png: eyeL.crease, pivotPx: eyeL.center, meshCols: 6, meshRows: 2 });
  writer.registerPart({ id: 'eye_R_closed', name: 'Right Closed Smile Eye', nameZh: '右眼微笑闭眼', group: 'face', png: eyeR.closed, pivotPx: eyeR.center, meshCols: 8, meshRows: 4, includeInSanity: false });
  writer.registerPart({ id: 'eye_L_closed', name: 'Left Closed Smile Eye', nameZh: '左眼微笑闭眼', group: 'face', png: eyeL.closed, pivotPx: eyeL.center, meshCols: 8, meshRows: 4, includeInSanity: false });

  // Commercial 6-Layer AIUEO / VBridger Vampire Fang Mouth
  writer.registerPart({ id: 'mouth_cavity', name: 'Mouth Cavity (Mask)', nameZh: '口腔内壁（蒙版）', group: 'face', png: mouthCavity, pivotPx: mouthCenter, meshCols: 8, meshRows: 6, includeInSanity: false });
  writer.registerPart({ id: 'mouth_tongue', name: 'Mouth Tongue', nameZh: '舌头（蒙版裁剪）', group: 'face', png: mouthTongue, pivotPx: mouthCenter, meshCols: 6, meshRows: 4, clipBy: 'mouth_cavity', includeInSanity: false });
  writer.registerPart({ id: 'mouth_teeth', name: 'Vampire Fangs & Upper Teeth', nameZh: '吸血鬼小尖牙（蒙版裁剪）', group: 'face', png: mouthTeeth, pivotPx: mouthCenter, meshCols: 6, meshRows: 2, clipBy: 'mouth_cavity', includeInSanity: false });
  writer.registerPart({ id: 'mouth_lip_open', name: 'Open Lip Outline', nameZh: '张口唇线（A/I/E）', group: 'face', png: mouthLipOpen, pivotPx: mouthCenter, meshCols: 8, meshRows: 6, includeInSanity: false });
  writer.registerPart({ id: 'mouth_pout', name: 'Rounded Pout O/U', nameZh: '嘟嘴圆唇（O/U 专用）', group: 'face', png: mouthPout, pivotPx: mouthCenter, meshCols: 6, meshRows: 6, includeInSanity: false });
  writer.registerPart({ id: 'mouth_closed', name: 'Closed Lip Line', nameZh: '闭口唇线', group: 'face', png: mouthClosed, pivotPx: mouthCenter, meshCols: 8, meshRows: 4 });

  // Eyebrows (with 透眉 68% over bangs) & Multi-Layer Front Hair + Top Crown Bonnet
  writer.registerPart({ id: 'brow_R', name: 'Right Eyebrow (Path)', nameZh: '右眉毛（三点曲线）', group: 'face', png: browR, pivotPx: [395, 185], meshCols: 8, meshRows: 2 });
  writer.registerPart({ id: 'brow_L', name: 'Left Eyebrow (Path)', nameZh: '左眉毛（三点曲线）', group: 'face', png: browL, pivotPx: [464, 185], meshCols: 8, meshRows: 2 });
  writer.registerPart({ id: 'hair_side_R', name: 'Right Silver Side Lock', nameZh: '右侧发（三段物理摆）', group: 'hair', png: hairSideR, pivotPx: [364, 140], meshCols: 10, meshRows: 14 });
  writer.registerPart({ id: 'hair_side_L', name: 'Left Silver Side Lock', nameZh: '左侧发（三段物理摆）', group: 'hair', png: hairSideL, pivotPx: [496, 140], meshCols: 10, meshRows: 14 });
  writer.registerPart({ id: 'hair_bangs', name: 'Silver Front Bangs & Crown', nameZh: '银白前刘海与发冠', group: 'hair', png: hairBangs, pivotPx: [430, 118], meshCols: 14, meshRows: 12 });
  writer.registerPart({ id: 'maid_headdress_base', name: 'Gothic Bonnet & Silver Crown', nameZh: '哥特蕾丝帽檐与银皇冠', group: 'accessory', png: headdressTop, pivotPx: [430, 88], meshCols: 12, meshRows: 8 });

  writer.writeAvatar(avatarPng);

  const rig = writer.commit(
    {
      modelName: 'Vampire 绯夜 · Commercial NB3 Live2D v2',
      version: '2.0.0-commercial-nb3-rgba',
      headPivot,
      neckPivot,
      eyeLCenter: [Number(eyeL.center[0].toFixed(2)), Number(eyeL.center[1].toFixed(2))],
      eyeRCenter: [Number(eyeR.center[0].toFixed(2)), Number(eyeR.center[1].toFixed(2))],
      mouthCenter,
      bust: { left: [462, 372], right: [398, 372], radius: [36, 38], amount: 0.35 },
    },
    SANITY_OUT
  );

  console.log(`SUCCESS: Wrote ${rig.parts.length} parts + avatar.png + schema:2 rig.json to ${TARGET_DIR}`);
  console.log(`Sanity composite written to ${SANITY_OUT}`);

  // Also emit an expression verification contact sheet (Neutral vs Happy Vampire Fangs + Closed Smile vs Starry + Pout)
  const exprSheet = createEmpty(W * 2, H);
  for (let i = 0; i < exprSheet.data.length; i += 4) {
    exprSheet.data[i] = 22; exprSheet.data[i + 1] = 24; exprSheet.data[i + 2] = 34; exprSheet.data[i + 3] = 255;
  }
  const sanityImg = PNG.sync.read(fs.readFileSync(SANITY_OUT));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const sp = getPx(sanityImg, x, y);
      blendPx(exprSheet, x, y, sp[0], sp[1], sp[2], sp[3]);
    }
  }
  // Right half: Happy open vampire fangs + starry eyes test
  const happyIds = new Set([
    'wing_R', 'wing_L', 'back_hair', 'skirt_back_tail', 'arm_R', 'arm_L', 'body_inner', 'neck_shadow',
    'skirt_pleated', 'jacket_torso', 'waist_ribbon', 'strap_R', 'strap_L', 'bow_head_R', 'bow_head_L',
    'ear_R', 'ear_L', 'face_base', 'nose',
    'eye_R_sclera', 'eye_L_sclera', 'eye_R_iris', 'eye_L_iris', 'eye_R_pupil', 'eye_L_pupil',
    'eye_R_iris_glow', 'eye_L_iris_glow', 'eye_R_highlight_sub', 'eye_L_highlight_sub',
    'eye_R_highlight_main', 'eye_L_highlight_main', 'eye_R_starry', 'eye_L_starry',
    'eye_R_lashes_lower', 'eye_L_lashes_lower', 'eye_R_lashes_upper', 'eye_L_lashes_upper',
    'eye_R_crease', 'eye_L_crease',
    'mouth_cavity', 'mouth_tongue', 'mouth_teeth', 'mouth_lip_open',
    'brow_R', 'brow_L', 'hair_side_R', 'hair_side_L', 'hair_bangs', 'maid_headdress_base',
  ]);
  for (const part of rig.parts) {
    if (!happyIds.has(part.id)) continue;
    const pPng = PNG.sync.read(fs.readFileSync(path.join(TARGET_DIR, 'parts', `${part.id}.png`)));
    for (let y = 0; y < pPng.height; y++) {
      for (let x = 0; x < pPng.width; x++) {
        const px = getPx(pPng, x, y);
        if (px[3] > 0) blendPx(exprSheet, W + part.bounds.x + x, part.bounds.y + y, px[0], px[1], px[2], px[3]);
      }
    }
  }
  const exprOut = path.join(SRC_DIR, 'sanity_expressions.png');
  fs.writeFileSync(exprOut, PNG.sync.write(exprSheet));
  console.log(`Expression comparison sheet written to ${exprOut}`);
} catch (err) {
  writer.abort();
  throw err;
}
