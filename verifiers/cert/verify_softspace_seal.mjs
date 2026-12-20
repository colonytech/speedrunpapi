#!/usr/bin/env node
// Independent zero-dependency verifier for draft-lmtlssss-softspace-04
// IMP-9 224 B incremental seals (64 B 4-carrier Pass-H header + 160 B HWM1-ORACLE),
// 20 B Da'at Borromean envelopes, 160 B HWM1-ORACLE ('HWMO' & 'HWM1') frames,
// and FMA-independent ISO C11 differential compilation (-ffp-contract=off/on, -O0 == -O3).

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { createHash, timingSafeEqual } from 'node:crypto';
import { fileURLToPath } from 'node:url';

export const DAAT20_BYTES = 20;
export const HWM1_ORACLE160_BYTES = 160;
export const SS_SEAL_HEADER64_BYTES = 64;
export const SS_SEAL_224_BYTES = SS_SEAL_HEADER64_BYTES + HWM1_ORACLE160_BYTES;
export const OPTICS_SHARD_COUNT = 16;

export const MAGIC_DAAT20 = 0xda02;
export const MAGIC_HWMO = 0x4f4d5748; // "HWMO" LE
export const MAGIC_HWM1 = 0x314d5748; // "HWM1" LE

export const DEFAULT_DAAT_K0 = 0x7012cafe2026a5a5n;
export const DEFAULT_DAAT_K1 = 0x9e3779b97f4a7c15n;
export const DEFAULT_SEAL_DOMAIN = 0x50415632; // "PAV2"
export const DEFAULT_SEAL_KEY = Buffer.from('PA_SOFTSPACEV2_9', 'utf8');
export const DEFAULT_OPTICS_HOP_KEY = Buffer.from('AQUARIUSHWM12026', 'utf8');
export const DEFAULT_OPTICS_COMMIT_KEY = Buffer.from('SOFTSPACEOPTICS1', 'utf8');

const HWM1_TAG_PREFIX = Buffer.from('HWM1-TAG', 'utf8');
const OPTICS_HWM1_FLAG_REV1 = 0x0001;
const OPTICS_HWM1_FLAG_MODE1 = 0x0010;
const OPTICS_HWM1_FLAG_QPC_VALID = 0x0020;
const OPTICS_HWM1_N3A_SHIFT = 7;

const SS_PASS_H_PREFIX = 0x3f000000;
const SS_PASS_H_MANTISSA = 0x007fffff;
const MASK64 = 0xffffffffffffffffn;
const MASK56 = (1n << 56n) - 1n;

const rotl64 = (x, b) => ((x << b) | (x >> (64n - b))) & MASK64;
const rotr32 = (x, n) => (((x >>> 0) >>> n) | ((x >>> 0) << (32 - n))) >>> 0;
const add32 = (a, b) => ((a >>> 0) + (b >>> 0)) >>> 0;
const mul32 = (a, b) => Math.imul(a | 0, b | 0) >>> 0;

export const sha256 = data => createHash('sha256').update(data).digest();

export function ctEqual(a, b) {
  if (!(a instanceof Uint8Array) || !(b instanceof Uint8Array) || a.byteLength !== b.byteLength) {
    return false;
  }
  return timingSafeEqual(a, b);
}

export function siphash24_128(key16, message) {
  const k = Buffer.isBuffer(key16) ? key16 : Buffer.from(key16);
  const msg = Buffer.isBuffer(message) ? message : Buffer.from(message);
  if (k.length !== 16) throw new RangeError('siphash24_128 requires a 16-byte key');
  const k0 = k.readBigUInt64LE(0);
  const k1 = k.readBigUInt64LE(8);

  let v0 = 0x736f6d6570736575n ^ k0;
  let v1 = 0x646f72616e646f6dn ^ k1 ^ 0xeen;
  let v2 = 0x6c7967656e657261n ^ k0;
  let v3 = 0x7465646279746573n ^ k1;

  const round = () => {
    v0 = (v0 + v1) & MASK64; v1 = rotl64(v1, 13n) ^ v0; v0 = rotl64(v0, 32n);
    v2 = (v2 + v3) & MASK64; v3 = rotl64(v3, 16n) ^ v2;
    v0 = (v0 + v3) & MASK64; v3 = rotl64(v3, 21n) ^ v0;
    v2 = (v2 + v1) & MASK64; v1 = rotl64(v1, 17n) ^ v2; v2 = rotl64(v2, 32n);
  };
  const block = m => {
    v3 ^= m; round(); round(); v0 ^= m;
  };

  const whole = msg.length & ~7;
  for (let i = 0; i < whole; i += 8) block(msg.readBigUInt64LE(i));
  let last = BigInt(msg.length & 0xff) << 56n;
  for (let i = whole; i < msg.length; i++) {
    last |= BigInt(msg[i]) << BigInt(8 * (i - whole));
  }
  block(last);

  v2 ^= 0xeen;
  for (let i = 0; i < 4; i++) round();
  const h0 = v0 ^ v1 ^ v2 ^ v3;

  v1 ^= 0xddn;
  for (let i = 0; i < 4; i++) round();
  const h1 = v0 ^ v1 ^ v2 ^ v3;

  const out = Buffer.alloc(16);
  out.writeBigUInt64LE(h0, 0);
  out.writeBigUInt64LE(h1, 8);
  return out;
}

export function arxMix64(x, k) {
  let v = (BigInt(x) ^ BigInt(k)) & MASK64;
  v = (v * 0xbf58476d1ce4e5b9n) & MASK64;
  v = (v ^ (v >> 30n)) & MASK64;
  v = (v * 0x94d049bb133111ebn) & MASK64;
  v = (v ^ (v >> 31n)) & MASK64;
  return v;
}

export function arxMac32(k0, k1, pay56, tag8) {
  const in0 = (BigInt(pay56) & MASK56) ^ (BigInt(tag8 & 0xff) << 56n);
  let x = arxMix64(in0, BigInt(k0) & MASK64);
  x = arxMix64(x ^ rotl64(BigInt(k1) & MASK64, 17n), (BigInt(k1) & MASK64) ^ 0x9e3779b97f4a7c15n);
  return Number((x ^ (x >> 32n)) & 0xffffffffn) >>> 0;
}

export function merkle16Sha256(payload) {
  const buf = Buffer.isBuffer(payload) ? payload : Buffer.from(payload);
  const len = buf.length;
  const chunk = Math.ceil(len / 16);
  const lv = new Array(16);
  for (let i = 0; i < 16; i++) {
    const off = i * chunk;
    const slice = off < len ? buf.subarray(off, Math.min(off + chunk, len)) : Buffer.alloc(0);
    lv[i] = sha256(slice);
  }
  for (let n = 16; n > 1; n >>= 1) {
    for (let i = 0; i < (n >> 1); i++) {
      lv[i] = sha256(Buffer.concat([lv[2 * i], lv[2 * i + 1]]));
    }
  }
  return lv[0];
}

export function dkChainAdvance(key32) {
  const k = Buffer.isBuffer(key32) ? key32 : Buffer.from(key32);
  if (k.length !== 32) throw new RangeError('dkChainAdvance requires a 32-byte key');
  return sha256(Buffer.concat([Buffer.from('DKCH', 'utf8'), k]));
}

// ============================================================================
// 1. 20 B Da'at-20 & 3-Arity Borromean Triad Verification
// ============================================================================

export function sealDaat20(
  { tag = 0, arity = 3, refId = 0, epoch = 0, relCode = 0 } = {},
  { k0 = DEFAULT_DAAT_K0, k1 = DEFAULT_DAAT_K1 } = {}
) {
  const raw = Buffer.alloc(DAAT20_BYTES);
  raw.writeUInt16LE(MAGIC_DAAT20, 0);
  raw.writeUInt8(tag & 0xff, 2);
  raw.writeUInt8(arity & 0xff, 3);
  raw.writeUInt32LE(refId >>> 0, 4);
  raw.writeUInt32LE(epoch >>> 0, 8);
  raw.writeUInt32LE(relCode >>> 0, 12);
  const w0 = raw.readBigUInt64LE(0);
  const w1 = raw.readBigUInt64LE(8);
  const mix = arxMix64(w0 ^ (BigInt(k0) & MASK64), w1 ^ (BigInt(k1) & MASK64));
  const mac32 = Number((mix ^ (mix >> 32n)) & 0xffffffffn) >>> 0;
  raw.writeUInt32LE(mac32, 16);
  return raw;
}

export function readDaat20(frame) {
  if (!(frame instanceof Uint8Array) || frame.byteLength !== DAAT20_BYTES) return null;
  const buf = Buffer.from(frame.buffer, frame.byteOffset, frame.byteLength);
  const magic = buf.readUInt16LE(0);
  if (magic !== MAGIC_DAAT20) return null;
  return {
    magic,
    tag: buf.readUInt8(2),
    arity: buf.readUInt8(3),
    refId: buf.readUInt32LE(4),
    epoch: buf.readUInt32LE(8),
    relCode: buf.readUInt32LE(12),
    mac32: buf.readUInt32LE(16)
  };
}

export function verifyDaat20(
  frame,
  { k0 = DEFAULT_DAAT_K0, k1 = DEFAULT_DAAT_K1, expectedArity = null } = {}
) {
  if (!(frame instanceof Uint8Array) || frame.byteLength !== DAAT20_BYTES) {
    return { ok: false, status: 'nonconforming_peer', reason: 'daat20_length_mismatch', frame: null };
  }
  const buf = Buffer.from(frame.buffer, frame.byteOffset, frame.byteLength);
  if (buf.readUInt16LE(0) !== MAGIC_DAAT20) {
    return { ok: false, status: 'altered', reason: 'daat20_magic_mismatch', frame: null };
  }
  const parsed = readDaat20(buf);
  const expected = sealDaat20(parsed, { k0, k1 });
  if (!ctEqual(expected.subarray(16, 20), buf.subarray(16, 20))) {
    return { ok: false, status: 'altered', reason: 'daat20_mac32_mismatch', frame: parsed };
  }
  if (expectedArity !== null && parsed.arity !== expectedArity) {
    return { ok: false, status: 'state_mismatch', reason: 'daat20_arity_mismatch', frame: parsed };
  }
  return { ok: true, status: 'verified', reason: 'ok', frame: parsed };
}

export function evaluateBorromeanTriad(vectors, { maxPairwiseCos2 = 0.72, minGramDet = 0.12 } = {}) {
  if (!Array.isArray(vectors) || vectors.length !== 3) {
    return { ok: false, status: 'nonconforming_peer', reason: 'borromean_requires_arity_3', pairwiseOk: false, gramDet: 0 };
  }
  const [a, b, c] = vectors;
  if (!a?.length || a.length < 3 || b?.length !== a.length || c?.length !== a.length) {
    return { ok: false, status: 'nonconforming_peer', reason: 'borromean_dimension_mismatch', pairwiseOk: false, gramDet: 0 };
  }
  const cos = (u, v) => {
    let dot = 0, nu = 0, nv = 0;
    for (let i = 0; i < u.length; i++) {
      dot += u[i] * v[i]; nu += u[i] * u[i]; nv += v[i] * v[i];
    }
    return nu > 1e-18 && nv > 1e-18 ? Math.max(-1, Math.min(1, dot / Math.sqrt(nu * nv))) : NaN;
  };
  const cab = cos(a, b), cbc = cos(b, c), cca = cos(c, a);
  if (![cab, cbc, cca].every(Number.isFinite)) {
    return { ok: false, status: 'state_mismatch', reason: 'degenerate_vector', pairwiseOk: false, gramDet: 0 };
  }
  const cab2 = cab * cab, cbc2 = cbc * cbc, cca2 = cca * cca;
  const pairwiseOk = cab2 <= maxPairwiseCos2 && cbc2 <= maxPairwiseCos2 && cca2 <= maxPairwiseCos2;
  const gramDet = Math.max(0, Math.min(1, 1 + 2 * cab * cbc * cca - (cab2 + cbc2 + cca2)));
  if (!pairwiseOk) {
    return { ok: false, status: 'state_mismatch', reason: 'pairwise_dependence_rejected', pairwiseOk: false, gramDet };
  }
  if (gramDet < minGramDet) {
    return { ok: false, status: 'state_mismatch', reason: 'coplanar_borromean_forgery', pairwiseOk: true, gramDet };
  }
  return { ok: true, status: 'verified', reason: 'ok', pairwiseOk: true, gramDet };
}

// ============================================================================
// 2. 160 B HWM1-ORACLE ('HWMO' Quartet & 'HWM1' Optical Boundary Commitments)
// ============================================================================

export function sealHwm1Oracle160({
  flags = 0,
  epoch = 0n,
  dkChain,
  prevHash,
  worldRoot,
  payload,
  sipKey = DEFAULT_SEAL_KEY
}) {
  const dk = Buffer.from(dkChain), ph = Buffer.from(prevHash), wr = Buffer.from(worldRoot);
  if (dk.length !== 32 || ph.length !== 32 || wr.length !== 32) {
    throw new RangeError('dkChain, prevHash, and worldRoot must each be 32 bytes');
  }
  const raw = Buffer.alloc(HWM1_ORACLE160_BYTES);
  raw.writeUInt32LE(MAGIC_HWMO, 0);
  raw.writeUInt32LE(flags >>> 0, 4);
  raw.writeBigUInt64LE(BigInt(epoch) & MASK64, 8);
  dk.copy(raw, 16);
  ph.copy(raw, 48);
  wr.copy(raw, 80);
  merkle16Sha256(payload).copy(raw, 112);
  siphash24_128(sipKey, raw.subarray(0, 144)).copy(raw, 144);
  return raw;
}

export function readHwm1Oracle160(frame) {
  if (!(frame instanceof Uint8Array) || frame.byteLength !== HWM1_ORACLE160_BYTES) return null;
  const buf = Buffer.from(frame.buffer, frame.byteOffset, frame.byteLength);
  if (buf.readUInt32LE(0) !== MAGIC_HWMO) return null;
  return {
    flags: buf.readUInt32LE(4),
    epoch: buf.readBigUInt64LE(8),
    dkChain: Buffer.from(buf.subarray(16, 48)),
    prevHash: Buffer.from(buf.subarray(48, 80)),
    worldRoot: Buffer.from(buf.subarray(80, 112)),
    payloadMerkle16: Buffer.from(buf.subarray(112, 144)),
    siphash128: Buffer.from(buf.subarray(144, 160))
  };
}

export function verifyHwm1Oracle160(frame, payload, sipKey = DEFAULT_SEAL_KEY) {
  if (!(frame instanceof Uint8Array) || frame.byteLength !== HWM1_ORACLE160_BYTES) {
    return { ok: false, status: 'nonconforming_peer', reason: 'oracle160_length_mismatch', fields: null };
  }
  const buf = Buffer.from(frame.buffer, frame.byteOffset, frame.byteLength);
  const fields = readHwm1Oracle160(buf);
  if (!fields) {
    return { ok: false, status: 'altered', reason: 'oracle160_magic_mismatch', fields: null };
  }
  const expSip = siphash24_128(sipKey, buf.subarray(0, 144));
  if (!ctEqual(expSip, fields.siphash128)) {
    return { ok: false, status: 'altered', reason: 'oracle160_siphash128_mismatch', fields };
  }
  const expMerkle = merkle16Sha256(payload);
  if (!ctEqual(expMerkle, fields.payloadMerkle16)) {
    return { ok: false, status: 'altered', reason: 'oracle160_merkle16_mismatch', fields };
  }
  return { ok: true, status: 'verified', reason: 'ok', fields };
}

export function computeOpticsMerkleRoot16(shardDigests, frameTick, width, height, mode, sceneGen) {
  if (!Array.isArray(shardDigests) && !(shardDigests instanceof Uint32Array)) {
    throw new TypeError('shardDigests must contain 16 u32 entries');
  }
  if (shardDigests.length !== OPTICS_SHARD_COUNT) {
    throw new RangeError('shardDigests must have length 16');
  }
  const layer = new Array(OPTICS_SHARD_COUNT);
  const leafBuf = Buffer.alloc(25);
  leafBuf[0] = 0x00;
  leafBuf.writeUInt32LE(Number(BigInt(frameTick) & 0xffffffffn) >>> 0, 9);
  leafBuf.writeUInt32LE(((width & 0xffff) | ((height & 0xffff) << 16)) >>> 0, 13);
  leafBuf.writeUInt32LE(mode >>> 0, 17);
  leafBuf.writeUInt32LE(sceneGen >>> 0, 21);
  for (let i = 0; i < OPTICS_SHARD_COUNT; i++) {
    leafBuf.writeUInt32LE(i >>> 0, 1);
    leafBuf.writeUInt32LE(shardDigests[i] >>> 0, 5);
    layer[i] = sha256(leafBuf);
  }
  const pairBuf = Buffer.alloc(65);
  pairBuf[0] = 0x01;
  for (let w = OPTICS_SHARD_COUNT >> 1; w >= 1; w >>= 1) {
    for (let i = 0; i < w; i++) {
      layer[2 * i].copy(pairBuf, 1);
      layer[2 * i + 1].copy(pairBuf, 33);
      layer[i] = sha256(pairBuf);
    }
  }
  return layer[0];
}

function computeOpticsBeaconTag(prefix128, commitKey16) {
  return sha256(Buffer.concat([HWM1_TAG_PREFIX, commitKey16, prefix128])).subarray(0, 16);
}

export function sealOpticsHwm1Frame({
  frameTick = 1n,
  width = 1920,
  height = 1080,
  mode = 1,
  stage = 1,
  sceneGen = 1,
  dirtyShardMask = 0xffff,
  shardDigests = new Uint32Array(16),
  prevPulseHash128 = Buffer.alloc(16),
  deltaInputBytes = null,
  chainId = 1,
  hopKey = DEFAULT_OPTICS_HOP_KEY,
  commitKey = DEFAULT_OPTICS_COMMIT_KEY
} = {}) {
  const tick = BigInt(frameTick);
  const merkleRoot = computeOpticsMerkleRoot16(shardDigests, tick, width, height, mode, sceneGen);
  let deltaSrc = deltaInputBytes;
  if (!deltaSrc) {
    deltaSrc = Buffer.alloc(OPTICS_SHARD_COUNT * 4);
    for (let i = 0; i < OPTICS_SHARD_COUNT; i++) deltaSrc.writeUInt32LE(shardDigests[i] >>> 0, i * 4);
  }
  const deltaRoot = sha256(deltaSrc);
  const buf = Buffer.alloc(HWM1_ORACLE160_BYTES);
  const flags = OPTICS_HWM1_FLAG_REV1 | OPTICS_HWM1_FLAG_MODE1 | OPTICS_HWM1_FLAG_QPC_VALID | (1 << OPTICS_HWM1_N3A_SHIFT);
  buf.writeUInt32LE(MAGIC_HWM1, 0);
  buf.writeUInt16LE(flags, 4);
  buf.writeUInt16LE(1, 6);
  buf.writeUInt32LE(Number(tick & 0xffffffffn) >>> 0, 8);
  buf.writeUInt16LE(Number((tick >> 32n) & 0xffffn) >>> 0, 12);
  buf.writeUInt16LE(chainId & 0xffff, 14);
  buf.writeUInt16LE(width & 0xffff, 16);
  buf.writeUInt16LE(height & 0xffff, 18);
  const mss = ((mode & 0x0f) | ((stage & 0x0f) << 4) | ((sceneGen & 0x00ffffff) << 8)) >>> 0;
  buf.writeUInt32LE(mss, 20);
  merkleRoot.copy(buf, 24);
  Buffer.from(prevPulseHash128).copy(buf, 56, 0, 16);
  buf.writeUInt32LE((dirtyShardMask & 0xffff) >>> 0, 72);
  buf.writeUInt32LE(0, 76);
  deltaRoot.copy(buf, 80);
  sha256(commitKey).copy(buf, 112, 0, 16);
  computeOpticsBeaconTag(buf.subarray(0, 128), commitKey).copy(buf, 128);
  siphash24_128(hopKey, buf.subarray(0, 144)).copy(buf, 144);
  return {
    frameBytes: buf,
    merkleRoot,
    pulseHash128: Buffer.from(sha256(buf.subarray(0, 144)).subarray(0, 16))
  };
}

export function verifyOpticsHwm1Frame(
  frame,
  {
    hopKey = DEFAULT_OPTICS_HOP_KEY,
    commitKey = DEFAULT_OPTICS_COMMIT_KEY,
    expectedPrevPulseHash128 = null,
    expectedMerkleRoot = null
  } = {}
) {
  if (!(frame instanceof Uint8Array) || frame.byteLength !== HWM1_ORACLE160_BYTES) {
    return { ok: false, status: 'nonconforming_peer', reason: 'frame_length_mismatch' };
  }
  const buf = Buffer.from(frame.buffer, frame.byteOffset, frame.byteLength);
  if (buf.readUInt32LE(0) !== MAGIC_HWM1) {
    return { ok: false, status: 'altered', reason: 'magic_mismatch' };
  }
  const expHop = siphash24_128(hopKey, buf.subarray(0, 144));
  if (!ctEqual(expHop, buf.subarray(144, 160))) {
    return { ok: false, status: 'altered', reason: 'hop_mac_mismatch' };
  }
  const expBeacon = computeOpticsBeaconTag(buf.subarray(0, 128), commitKey);
  if (!ctEqual(expBeacon, buf.subarray(128, 144))) {
    return { ok: false, status: 'altered', reason: 'beacon_tag_mismatch' };
  }
  if ((buf.readUInt16LE(4) & OPTICS_HWM1_FLAG_REV1) === 0) {
    return { ok: false, status: 'altered', reason: 'rev1_flag_absent' };
  }
  if (expectedPrevPulseHash128 && !ctEqual(Buffer.from(expectedPrevPulseHash128), buf.subarray(56, 72))) {
    return { ok: false, status: 'state_mismatch', reason: 'prev_pulse_hash_mismatch' };
  }
  if (expectedMerkleRoot && !ctEqual(Buffer.from(expectedMerkleRoot), buf.subarray(24, 56))) {
    return { ok: false, status: 'state_mismatch', reason: 'merkle_root_mismatch' };
  }
  const tick = BigInt(buf.readUInt32LE(8)) | (BigInt(buf.readUInt16LE(12)) << 32n);
  return {
    ok: true,
    status: 'verified',
    reason: 'ok',
    frameTick: tick,
    dirtyShardMask: buf.readUInt32LE(72) & 0xffff,
    merkleRootHex: buf.subarray(24, 56).toString('hex')
  };
}

// ============================================================================
// 3. IMP-9: O(changed) 224 B Additive-PRF Incremental Seal Vault
// ============================================================================

export function ssPassHMac32(m0, m1, m2, idx, key) {
  let a = ((m0 >>> 0) ^ add32(key, 0x9e3779b9)) >>> 0;
  let b = ((m1 >>> 0) ^ add32(mul32(idx, 2654435761), 0x85ebca6b)) >>> 0;
  let c = ((m2 >>> 0) ^ add32(mul32((key ^ idx) >>> 0, 2246822519), 0xc2b2ae35)) >>> 0;
  a = add32(a, b);
  c = rotr32(c ^ a, 13);
  b = add32(b, c);
  a = rotr32(a ^ b, 7);
  c = add32(c, a);
  b = rotr32(b ^ c, 17);
  a = add32(a, b);
  c = rotr32(c ^ a, 11);
  return mul32((a ^ b ^ c) >>> 0, 0x27d4eb2f);
}

export function ssPackCarrier(bits56, trit, idx, key) {
  const b56 = BigInt(bits56) & MASK56;
  const lo = ((Number(b56 & 0xffffffffn) >>> 0) ^ add32(mul32(idx, 2654435761), 0x9e3779b9)) >>> 0;
  const hi = (((Number((b56 >> 32n) & 0xffffffn) >>> 0) ^ add32(mul32(idx, 2246822519), 0x85ebca6b)) & 0x00ffffff) >>> 0;
  const parity = ((lo ^ hi ^ mul32(trit, 0x5a5)) & 0x7ff) >>> 0;
  const a = (lo & SS_PASS_H_MANTISSA) >>> 0;
  const b = ((lo >>> 23) | ((hi & 0x3fff) << 9)) >>> 0;
  const c = ((hi >>> 14) | ((trit & 3) << 10) | (parity << 12)) >>> 0;
  return [
    (SS_PASS_H_PREFIX | a) >>> 0,
    (SS_PASS_H_PREFIX | b) >>> 0,
    (SS_PASS_H_PREFIX | c) >>> 0,
    ssPassHMac32(a, b, c, idx, key)
  ];
}

export function ssValidCarrier(w, trit, idx, key) {
  if (!Array.isArray(w) || w.length !== 4) return false;
  const w0 = w[0] >>> 0, w1 = w[1] >>> 0, w2 = w[2] >>> 0, w3 = w[3] >>> 0;
  const a = (w0 & SS_PASS_H_MANTISSA) >>> 0;
  const b = (w1 & SS_PASS_H_MANTISSA) >>> 0;
  const c = (w2 & SS_PASS_H_MANTISSA) >>> 0;
  const lo = (a | ((b << 23) >>> 0)) >>> 0;
  const hi = ((b >>> 9) | ((c & 1023) << 14)) >>> 0;
  const diff = (((w0 & ~SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX) |
                ((w1 & ~SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX) |
                ((w2 & ~SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX) |
                (((c >>> 10) & 3) ^ (trit >>> 0)) |
                ((c >>> 12) ^ ((lo ^ hi ^ mul32(trit, 0x5a5)) & 2047)) |
                (w3 ^ ssPassHMac32(a, b, c, idx, key))) >>> 0;
  return diff === 0;
}

export function ssExtractCarrier(w, idx) {
  const a = (w[0] & SS_PASS_H_MANTISSA) >>> 0;
  const b = (w[1] & SS_PASS_H_MANTISSA) >>> 0;
  const c = (w[2] & SS_PASS_H_MANTISSA) >>> 0;
  const lo = ((a | ((b << 23) >>> 0)) ^ add32(mul32(idx, 2654435761), 0x9e3779b9)) >>> 0;
  const hi = ((((b >>> 9) | ((c & 1023) << 14)) ^ add32(mul32(idx, 2246822519), 0x85ebca6b)) & 0x00ffffff) >>> 0;
  return BigInt(lo) | (BigInt(hi) << 32n);
}

function loadPayload7(slice) {
  let v = 0n;
  const n = Math.min(7, slice.length);
  for (let i = 0; i < n; i++) v |= BigInt(slice[i]) << BigInt(8 * i);
  return v;
}

function deriveSealSubkeys(key16, domain) {
  const msg = Buffer.alloc(16);
  msg.writeUInt32LE(domain >>> 0, 0);
  msg.write('LANE', 4, 4, 'utf8');
  msg.writeBigUInt64LE(0x5345414c32323439n, 8);
  const d01 = siphash24_128(key16, msg);
  msg.write('LAN2', 4, 4, 'utf8');
  const d23 = siphash24_128(key16, msg);
  msg.write('CARR', 4, 4, 'utf8');
  const dc = siphash24_128(key16, msg);
  const k = [
    d01.readBigUInt64LE(0),
    d01.readBigUInt64LE(8),
    d23.readBigUInt64LE(0),
    d23.readBigUInt64LE(8)
  ];
  const termKey = Buffer.alloc(16);
  termKey.writeBigUInt64LE((k[0] ^ k[2]) & MASK64, 0);
  termKey.writeBigUInt64LE((k[1] ^ k[3]) & MASK64, 8);
  return { k, termKey, carrierKey: dc.readUInt32LE(0) };
}

function sealTerm(termKey, idx, w) {
  const msg = Buffer.alloc(24);
  msg.writeBigUInt64LE(BigInt(idx), 0);
  msg.writeUInt32LE(w[0] >>> 0, 8);
  msg.writeUInt32LE(w[1] >>> 0, 12);
  msg.writeUInt32LE(w[2] >>> 0, 16);
  msg.writeUInt32LE(w[3] >>> 0, 20);
  const out = siphash24_128(termKey, msg);
  return { lo: out.readBigUInt64LE(0), hi: out.readBigUInt64LE(8) };
}

function makeSealHeader(k, carrierKey, nbytes, domain, epoch, sumLo, sumHi) {
  const hk = Buffer.alloc(16);
  hk.writeBigUInt64LE((k[0] ^ 0x4845414445523031n) & MASK64, 0);
  hk.writeBigUInt64LE((k[3] ^ 0x4845414445523032n) & MASK64, 8);
  const msg = Buffer.alloc(32);
  msg.writeBigUInt64LE(sumLo & MASK64, 0);
  msg.writeBigUInt64LE(sumHi & MASK64, 8);
  msg.writeBigUInt64LE(BigInt(nbytes), 16);
  const meta = BigInt(domain >>> 0) | (BigInt(epoch >>> 0) << 32n);
  msg.writeBigUInt64LE(meta, 24);
  const tag = siphash24_128(hk, msg);
  const t0 = tag.readBigUInt64LE(0);
  const t1 = tag.readBigUInt64LE(8);
  const hkey = (carrierKey ^ 0x5345414c) >>> 0;
  const bits = [
    (BigInt(nbytes >>> 0) & 0xffffffffn) | (BigInt(domain & 0x00ffffff) << 32n),
    BigInt((domain >>> 24) & 0xff) | (BigInt(epoch >>> 0) << 8n) | ((t0 & 0xffffn) << 40n),
    ((t0 >> 16n) | (t1 << 48n)) & MASK56,
    t1 >> 8n
  ];
  return [
    ssPackCarrier(bits[0], 2, 0, hkey),
    ssPackCarrier(bits[1], 2, 1, hkey),
    ssPackCarrier(bits[2], 2, 2, hkey),
    ssPackCarrier(bits[3], 2, 3, hkey)
  ];
}

function headerToBytes(hdr) {
  const out = Buffer.alloc(SS_SEAL_HEADER64_BYTES);
  for (let j = 0; j < 4; j++) {
    for (let i = 0; i < 4; i++) {
      out.writeUInt32LE(hdr[j][i] >>> 0, j * 16 + i * 4);
    }
  }
  return out;
}

export function ssSealInit(
  data,
  { domain = DEFAULT_SEAL_DOMAIN, epoch = 1, key = DEFAULT_SEAL_KEY } = {}
) {
  const buf = Buffer.isBuffer(data) ? data : Buffer.from(data);
  const sipKey = Buffer.isBuffer(key) ? Buffer.from(key) : Buffer.from(key);
  if (sipKey.length !== 16) throw new RangeError('seal key must be 16 bytes');
  const { k, termKey, carrierKey } = deriveSealSubkeys(sipKey, domain >>> 0);
  const count = buf.length === 0 ? 1 : Math.ceil(buf.length / 7);
  const particles = new Array(count);
  let sumLo = 0n, sumHi = 0n;
  for (let i = 0; i < count; i++) {
    const off = i * 7;
    const slice = off < buf.length ? buf.subarray(off, Math.min(off + 7, buf.length)) : Buffer.alloc(0);
    const c = ssPackCarrier(loadPayload7(slice), 0, i, carrierKey);
    const term = sealTerm(termKey, i, c);
    sumLo = (sumLo + term.lo) & MASK64;
    sumHi = (sumHi + term.hi) & MASK64;
    particles[i] = c;
  }
  const header = makeSealHeader(k, carrierKey, buf.length, domain >>> 0, epoch >>> 0, sumLo, sumHi);
  return {
    header,
    particles,
    nbytes: buf.length,
    domain: domain >>> 0,
    epoch: epoch >>> 0,
    carrierKey,
    k,
    termKey,
    sumLo,
    sumHi,
    sipKey
  };
}

export function ssSealParticlesBytes(vault) {
  const out = Buffer.alloc(vault.particles.length * 16);
  for (let i = 0; i < vault.particles.length; i++) {
    for (let j = 0; j < 4; j++) out.writeUInt32LE(vault.particles[i][j] >>> 0, i * 16 + j * 4);
  }
  return out;
}

export function ssSealCommitRange(vault, { fromEpoch, toEpoch, offset, data }) {
  const patchData = Buffer.isBuffer(data) ? data : Buffer.from(data);
  if (vault.epoch !== (fromEpoch >>> 0)) throw new Error('state_mismatch:epoch_mismatch');
  if (offset < 0 || offset + patchData.length > vault.nbytes) throw new Error('state_mismatch:range_out_of_bounds');
  const expHdr = makeSealHeader(vault.k, vault.carrierKey, vault.nbytes, vault.domain, fromEpoch >>> 0, vault.sumLo, vault.sumHi);
  if (!ctEqual(headerToBytes(vault.header), headerToBytes(expHdr))) {
    throw new Error('altered:header_altered');
  }

  const before = vault.header.map(c => c.slice());
  const entries = [];
  let deltaLo = 0n, deltaHi = 0n;

  if (patchData.length > 0) {
    const first = Math.floor(offset / 7);
    const last = Math.floor((offset + patchData.length - 1) / 7);
    for (let idx = first; idx <= last; idx++) {
      const oldC = vault.particles[idx];
      if (!ssValidCarrier(oldC, 0, idx, vault.carrierKey)) {
        throw new Error('altered:carrier_altered');
      }
      const payBuf = Buffer.alloc(8);
      payBuf.writeBigUInt64LE(ssExtractCarrier(oldC, idx), 0);
      const grpStart = idx * 7;
      const grpLen = Math.min(7, vault.nbytes - grpStart);
      const loB = Math.max(offset, grpStart);
      const hiB = Math.min(offset + patchData.length, grpStart + grpLen);
      for (let b = loB; b < hiB; b++) {
        payBuf[b - grpStart] = patchData[b - offset];
      }
      const newC = ssPackCarrier(loadPayload7(payBuf.subarray(0, grpLen)), 0, idx, vault.carrierKey);
      if (newC[0] !== oldC[0] || newC[1] !== oldC[1] || newC[2] !== oldC[2] || newC[3] !== oldC[3]) {
        const oldT = sealTerm(vault.termKey, idx, oldC);
        const newT = sealTerm(vault.termKey, idx, newC);
        deltaLo = (deltaLo + newT.lo - oldT.lo) & MASK64;
        deltaHi = (deltaHi + newT.hi - oldT.hi) & MASK64;
        vault.particles[idx] = newC;
        entries.push({
          index: idx,
          xorWords: [
            (oldC[0] ^ newC[0]) >>> 0,
            (oldC[1] ^ newC[1]) >>> 0,
            (oldC[2] ^ newC[2]) >>> 0,
            (oldC[3] ^ newC[3]) >>> 0
          ]
        });
      }
    }
  }

  vault.sumLo = (vault.sumLo + deltaLo) & MASK64;
  vault.sumHi = (vault.sumHi + deltaHi) & MASK64;
  vault.epoch = toEpoch >>> 0;
  vault.header = makeSealHeader(vault.k, vault.carrierKey, vault.nbytes, vault.domain, vault.epoch, vault.sumLo, vault.sumHi);

  return {
    before,
    after: vault.header.map(c => c.slice()),
    entries,
    nbytes: vault.nbytes,
    deltaLo,
    deltaHi,
    domain: vault.domain,
    fromEpoch: fromEpoch >>> 0,
    toEpoch: toEpoch >>> 0
  };
}

export function ssSealPatchToggle(vault, patch) {
  if (vault.domain !== patch.domain || vault.nbytes !== patch.nbytes) {
    throw new Error('state_mismatch:patch_shape_mismatch');
  }
  const curHdr = headerToBytes(vault.header);
  let forward;
  if (vault.epoch === patch.fromEpoch && ctEqual(curHdr, headerToBytes(patch.before))) {
    forward = true;
  } else if (vault.epoch === patch.toEpoch && ctEqual(curHdr, headerToBytes(patch.after))) {
    forward = false;
  } else {
    throw new Error('altered:patch_epoch_or_header_mismatch');
  }

  for (const e of patch.entries) {
    if (e.index < 0 || e.index >= vault.particles.length) throw new Error('state_mismatch:patch_index_oob');
    const cur = vault.particles[e.index];
    const next = [
      (cur[0] ^ e.xorWords[0]) >>> 0,
      (cur[1] ^ e.xorWords[1]) >>> 0,
      (cur[2] ^ e.xorWords[2]) >>> 0,
      (cur[3] ^ e.xorWords[3]) >>> 0
    ];
    if (!ssValidCarrier(next, 0, e.index, vault.carrierKey)) {
      throw new Error('altered:patch_carrier_altered');
    }
    vault.particles[e.index] = next;
  }

  if (forward) {
    vault.sumLo = (vault.sumLo + patch.deltaLo) & MASK64;
    vault.sumHi = (vault.sumHi + patch.deltaHi) & MASK64;
    vault.epoch = patch.toEpoch;
    vault.header = patch.after.map(c => c.slice());
  } else {
    vault.sumLo = (vault.sumLo - patch.deltaLo) & MASK64;
    vault.sumHi = (vault.sumHi - patch.deltaHi) & MASK64;
    vault.epoch = patch.fromEpoch;
    vault.header = patch.before.map(c => c.slice());
  }
}

export function ssSealVerifyVault(vault, expectedEpoch) {
  if (vault.epoch !== (expectedEpoch >>> 0)) return false;
  let sumLo = 0n, sumHi = 0n;
  for (let i = 0; i < vault.particles.length; i++) {
    if (!ssValidCarrier(vault.particles[i], 0, i, vault.carrierKey)) return false;
    const t = sealTerm(vault.termKey, i, vault.particles[i]);
    sumLo = (sumLo + t.lo) & MASK64;
    sumHi = (sumHi + t.hi) & MASK64;
  }
  if (sumLo !== vault.sumLo || sumHi !== vault.sumHi) return false;
  const expHdr = makeSealHeader(vault.k, vault.carrierKey, vault.nbytes, vault.domain, expectedEpoch >>> 0, sumLo, sumHi);
  return ctEqual(headerToBytes(vault.header), headerToBytes(expHdr));
}

export function ssSealPack224(vault) {
  const hdr64 = headerToBytes(vault.header);
  const wrIn = Buffer.alloc(88);
  hdr64.copy(wrIn, 0);
  wrIn.writeBigUInt64LE(vault.sumLo & MASK64, 64);
  wrIn.writeBigUInt64LE(vault.sumHi & MASK64, 72);
  wrIn.writeBigUInt64LE(BigInt(vault.nbytes), 80);
  const worldRoot = sha256(wrIn);
  const dkChain = dkChainAdvance(worldRoot);
  const domBuf = Buffer.alloc(4);
  domBuf.writeUInt32LE(vault.domain >>> 0, 0);
  const prevHash = sha256(domBuf);
  const oracle160 = sealHwm1Oracle160({
    flags: vault.domain >>> 0,
    epoch: BigInt(vault.epoch >>> 0),
    dkChain,
    prevHash,
    worldRoot,
    payload: hdr64,
    sipKey: vault.sipKey
  });
  return Buffer.concat([hdr64, oracle160]);
}

export function ssSealVerify224(
  seal224,
  payload,
  { domain = DEFAULT_SEAL_DOMAIN, expectedEpoch = 1, key = DEFAULT_SEAL_KEY } = {}
) {
  if (!(seal224 instanceof Uint8Array) || seal224.byteLength !== SS_SEAL_224_BYTES) {
    return {
      ok: false,
      status: 'nonconforming_peer',
      reason: 'seal224_length_mismatch',
      sealBytes: seal224?.byteLength ?? 0,
      epoch: 0,
      nbytes: payload?.length ?? 0,
      digestHex: ''
    };
  }
  const sealBuf = Buffer.from(seal224.buffer, seal224.byteOffset, seal224.byteLength);
  const vault = ssSealInit(payload, { domain, expectedEpoch, epoch: expectedEpoch, key });
  const expected = ssSealPack224(vault);
  const oracleRes = verifyHwm1Oracle160(sealBuf.subarray(64, 224), sealBuf.subarray(0, 64), vault.sipKey);
  const hkey = (vault.carrierKey ^ 0x5345414c) >>> 0;
  let hdrOk = true;
  for (let j = 0; j < 4; j++) {
    const w = [
      sealBuf.readUInt32LE(j * 16),
      sealBuf.readUInt32LE(j * 16 + 4),
      sealBuf.readUInt32LE(j * 16 + 8),
      sealBuf.readUInt32LE(j * 16 + 12)
    ];
    if (!ssValidCarrier(w, 2, j, hkey)) hdrOk = false;
  }
  const sumBuf = Buffer.alloc(16);
  sumBuf.writeBigUInt64LE(vault.sumLo, 0);
  sumBuf.writeBigUInt64LE(vault.sumHi, 8);
  const digestHex = sumBuf.toString('hex');

  if (!hdrOk || !oracleRes.ok || !ctEqual(sealBuf, expected)) {
    return {
      ok: false,
      status: 'altered',
      reason: !hdrOk ? 'seal224_header_carrier_altered'
        : !oracleRes.ok ? oracleRes.reason
        : 'seal224_payload_or_envelope_mismatch',
      sealBytes: sealBuf.length,
      epoch: expectedEpoch >>> 0,
      nbytes: vault.nbytes,
      digestHex
    };
  }
  return {
    ok: true,
    status: 'verified',
    reason: 'ok',
    sealBytes: sealBuf.length,
    epoch: expectedEpoch >>> 0,
    nbytes: vault.nbytes,
    digestHex
  };
}

// ============================================================================
// 4. FMA-Independent ISO C11 Differential Compilation Verifier
//    Checks -std=c11 across {-O0, -O3} x {-ffp-contract=off, -ffp-contract=on}
// ============================================================================

export const REFERENCE_FMA_SAFE_C11_SOURCE = `#pragma STDC FP_CONTRACT OFF
#include <stdint.h>
#include <stdio.h>

static uint64_t f64_bits(double x) {
  union { double d; uint64_t u; } v;
  v.d = x;
  return v.u;
}

static double exact_mul(double a, double b) {
  volatile double p = a * b;
  return p;
}

int main(void) {
  double acc = 1.0;
  uint64_t h = 0x9e3779b97f4a7c15ULL;
  for (int i = 1; i <= 64; ++i) {
    double a = 1.0 + (double)i * 1.0000001192092896e-3;
    double b = 1.0 - (double)i * 0.7320508075688772e-3;
    double prod = exact_mul(a, b);
    double step = prod - a;
    acc = acc + step * 0.25;
    h ^= f64_bits(acc) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
  }
  printf("%016llx:%016llx\\n", (unsigned long long)f64_bits(acc), (unsigned long long)h);
  return 0;
}
`;

export const NEGATIVE_CONTROL_FMA_SENSITIVE_C11_SOURCE = `#include <stdint.h>
#include <stdio.h>

static uint64_t f64_bits(double x) {
  union { double d; uint64_t u; } v;
  v.d = x;
  return v.u;
}

__attribute__((noinline)) static double fma_sensitive_residual(double a, double b, double neg_ab) {
  return a * b + neg_ab;
}

int main(void) {
  volatile double va = 1.0000000000000002;
  volatile double vb = 1.0000000000000004;
  double a = va;
  double b = vb;
  volatile double rounded_ab = a * b;
  double r = fma_sensitive_residual(a, b, -rounded_ab);
  printf("%016llx\\n", (unsigned long long)f64_bits(r));
  return 0;
}
`;

export function verifyC11FmaDifferential(
  cSourceOrFile,
  { compiler = process.env.CC || 'cc', extraFlags = [], args = [] } = {}
) {
  const isFile = typeof cSourceOrFile === 'string' && !cSourceOrFile.includes('\n') && fs.existsSync(cSourceOrFile);
  const sourceCode = isFile ? fs.readFileSync(cSourceOrFile, 'utf8') : String(cSourceOrFile);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'srp-c11-diff-'));
  const srcPath = path.join(tmpDir, 'kernel.c');
  fs.writeFileSync(srcPath, sourceCode, 'utf8');

  const profiles = [
    { id: 'O0_off', flags: ['-O0', '-ffp-contract=off'] },
    { id: 'O3_off', flags: ['-O3', '-ffp-contract=off'] },
    { id: 'O0_on',  flags: ['-O0', '-ffp-contract=on'] },
    { id: 'O3_on',  flags: ['-O3', '-ffp-contract=on'] }
  ];

  const digests = {};
  const outputs = {};
  try {
    for (const prof of profiles) {
      const binPath = path.join(tmpDir, 'bin_' + prof.id);
      execFileSync(
        compiler,
        ['-std=c11', '-Wall', '-Wextra', '-Werror', ...prof.flags, ...extraFlags, srcPath, '-lm', '-o', binPath],
        { stdio: 'pipe' }
      );
      const out = execFileSync(binPath, args, { stdio: 'pipe', timeout: 15000 });
      digests[prof.id] = sha256(out).toString('hex');
      outputs[prof.id] = out.toString('utf8').trim();
    }
  } catch (err) {
    return {
      ok: false,
      status: 'nonconforming_peer',
      reason: 'c11_compile_or_exec_failed',
      detail: String(err.stderr ? err.stderr.toString('utf8') : err.message).slice(0, 400),
      o0_eq_o3_off: false,
      fp_contract_off_eq_on: false,
      digests
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  const o0EqO3Off = digests.O0_off === digests.O3_off;
  const fpContractOffEqOn = digests.O3_off === digests.O3_on && digests.O0_off === digests.O0_on;
  const allEqual = o0EqO3Off && fpContractOffEqOn;

  return {
    ok: allEqual,
    status: allEqual ? 'verified' : 'state_mismatch',
    reason: allEqual ? 'ok'
      : !o0EqO3Off ? 'o0_o3_optimization_drift_detected'
      : 'fma_contraction_drift_detected',
    o0_eq_o3_off: o0EqO3Off,
    fp_contract_off_eq_on: fpContractOffEqOn,
    canonical_sha256: digests.O0_off,
    digests,
    outputs
  };
}

export function verifySubexpKsatNative(binPath = null) {
  const defaultBin = path.resolve(
    path.dirname(fileURLToPath(import.meta.url)),
    '..',
    '..',
    'build',
    'c95_subexp_ksat_counter'
  );
  const resolved = binPath ? path.resolve(binPath) : defaultBin;
  if (!fs.existsSync(resolved)) {
    return {
      ok: false,
      status: 'native_binary_missing',
      reason: 'c95_subexp_ksat_counter_missing',
      binary: resolved
    };
  }
  let stdoutBuf;
  try {
    stdoutBuf = execFileSync(resolved, [], { stdio: 'pipe', timeout: 30000 });
  } catch (err) {
    return {
      ok: false,
      status: 'native_exec_failed',
      reason: 'c95_subexp_ksat_counter_exec_error',
      detail: String(err.stderr ? err.stderr.toString('utf8') : err.message).slice(0, 400)
    };
  }
  const text = stdoutBuf.toString('utf8');
  const kv = Object.create(null);
  for (const line of text.split(/\r?\n/)) {
    const eq = line.indexOf('=');
    if (eq > 0) kv[line.slice(0, eq).trim()] = line.slice(eq + 1).trim();
  }
  const passed = kv.STATUS === 'PASS' && kv.NEGATIVE_CONTROL === 'REFUSED_STATE_MISMATCH';
  if (!passed) {
    return {
      ok: false,
      status: 'state_mismatch',
      reason: 'c95_subexp_ksat_counter_failed',
      fields: kv
    };
  }
  const vault = ssSealInit(stdoutBuf, { domain: DEFAULT_SEAL_DOMAIN, epoch: 1, key: DEFAULT_SEAL_KEY });
  const seal224 = ssSealPack224(vault);
  const sealCheck = ssSealVerify224(seal224, stdoutBuf, {
    domain: DEFAULT_SEAL_DOMAIN,
    expectedEpoch: 1,
    key: DEFAULT_SEAL_KEY
  });
  if (!sealCheck.ok) {
    return {
      ok: false,
      status: 'altered',
      reason: 'c95_subexp_ksat_seal_mismatch'
    };
  }
  return {
    ok: true,
    status: 'verified',
    kernel: kv.KERNEL || 'c95_subexp_ksat_counter',
    brute_force_cases: kv.BRUTE_FORCE_CASES || null,
    n30_node_reduction_factor: Number(kv.N30_NODE_REDUCTION_FACTOR || 0),
    peak_poly_stack_bytes: Number(kv.PEAK_POLY_STACK_BYTES || 0),
    negative_control: kv.NEGATIVE_CONTROL,
    transcript_sha256: sha256(stdoutBuf).toString('hex'),
    seal224_prefix_hex: seal224.subarray(0, 16).toString('hex')
  };
}

export function runSelfTest() {
  const nbytes = 4096;
  const basePayload = Buffer.alloc(nbytes);
  for (let i = 0; i < nbytes; i++) basePayload[i] = (i * 131 + 17) & 0xff;

  const vault = ssSealInit(basePayload, { domain: DEFAULT_SEAL_DOMAIN, epoch: 1, key: DEFAULT_SEAL_KEY });
  const sealE1 = ssSealPack224(vault);
  const particlesE1 = ssSealParticlesBytes(vault);
  if (!ssSealVerify224(sealE1, basePayload, { domain: DEFAULT_SEAL_DOMAIN, expectedEpoch: 1, key: DEFAULT_SEAL_KEY }).ok) {
    throw new Error('IMP-9 epoch 1 verification failed');
  }

  // O(changed) sparse range mutation (16 bytes -> touches at most 3 carriers out of 586).
  const deltaSlice = Buffer.from('IMP9-SOFTSPACE-D', 'utf8');
  const patch = ssSealCommitRange(vault, { fromEpoch: 1, toEpoch: 2, offset: 700, data: deltaSlice });
  const mutatedPayload = Buffer.from(basePayload);
  deltaSlice.copy(mutatedPayload, 700);
  const sealE2 = ssSealPack224(vault);
  const freshE2 = ssSealPack224(ssSealInit(mutatedPayload, { domain: DEFAULT_SEAL_DOMAIN, epoch: 2, key: DEFAULT_SEAL_KEY }));
  if (!ctEqual(sealE2, freshE2)) throw new Error('O(changed) incremental seal diverged from fresh seal');

  // Involutory sparse undo & redo (memcmp == 0).
  ssSealPatchToggle(vault, patch);
  const restoredParticles = ssSealParticlesBytes(vault);
  const restoredSeal = ssSealPack224(vault);
  const undoMemcmpZero = Buffer.compare(restoredParticles, particlesE1) === 0 && Buffer.compare(restoredSeal, sealE1) === 0;
  if (!undoMemcmpZero) throw new Error('IMP-9 involutory undo failed memcmp == 0');

  // Exhaustive single-bit tamper rejection: 1,792/1,792 seal224, 160/160 Da'at-20, 1,280/1,280 HWM1-ORACLE.
  let seal224Caught = 0;
  for (let bit = 0; bit < SS_SEAL_224_BYTES * 8; bit++) {
    const f = Buffer.from(sealE1);
    f[bit >>> 3] ^= 1 << (bit & 7);
    const r = ssSealVerify224(f, basePayload, { domain: DEFAULT_SEAL_DOMAIN, expectedEpoch: 1, key: DEFAULT_SEAL_KEY });
    if (!r.ok && r.status === 'altered') seal224Caught++;
  }
  if (seal224Caught !== 1792) throw new Error(`seal224 tamper catch ${seal224Caught}/1792`);

  const daat = sealDaat20({ tag: 1, arity: 3, refId: DEFAULT_SEAL_DOMAIN, epoch: 2, relCode: 265 });
  let daatCaught = 0;
  for (let bit = 0; bit < 160; bit++) {
    const f = Buffer.from(daat);
    f[bit >>> 3] ^= 1 << (bit & 7);
    const r = verifyDaat20(f, { expectedArity: 3 });
    if (!r.ok && r.status === 'altered') daatCaught++;
  }
  if (daatCaught !== 160) throw new Error(`daat20 tamper catch ${daatCaught}/160`);

  const optics = sealOpticsHwm1Frame({
    frameTick: 94n,
    shardDigests: Uint32Array.from({ length: 16 }, (_, i) => (0x94000000 | i) >>> 0)
  });
  let oracleCaught = 0;
  for (let bit = 0; bit < 1280; bit++) {
    const f = Buffer.from(optics.frameBytes);
    f[bit >>> 3] ^= 1 << (bit & 7);
    const r = verifyOpticsHwm1Frame(f);
    if (!r.ok && r.status === 'altered') oracleCaught++;
  }
  if (oracleCaught !== 1280) throw new Error(`hwm1-oracle tamper catch ${oracleCaught}/1280`);

  const c11Safe = verifyC11FmaDifferential(REFERENCE_FMA_SAFE_C11_SOURCE);
  if (!c11Safe.ok) throw new Error(`FMA-safe C11 check failed: ${c11Safe.reason}`);

  const ksat = verifySubexpKsatNative();
  if (!ksat.ok) throw new Error(`native c95_subexp_ksat_counter failed closed: ${ksat.reason}`);

  return {
    ok: true,
    schema: 'speedrunpapi.softspace.seal-verifier.v1',
    imp9_seal_bytes: SS_SEAL_224_BYTES,
    touched_carriers: patch.entries.length,
    total_carriers: vault.particles.length,
    o_changed_matches_fresh: true,
    involutory_undo_memcmp_zero: undoMemcmpZero,
    altered_single_bit_rejection: {
      seal224: `${seal224Caught}/1792`,
      daat20: `${daatCaught}/160`,
      hwm1_oracle160: `${oracleCaught}/1280`
    },
    c11_differential: {
      o0_eq_o3_off: c11Safe.o0_eq_o3_off,
      fp_contract_off_eq_on: c11Safe.fp_contract_off_eq_on,
      canonical_sha256: c11Safe.canonical_sha256
    },
    native_ksat: ksat,
    daat20_hex: daat.toString('hex'),
    seal_e1_prefix_hex: sealE1.subarray(0, 16).toString('hex')
  };
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url));
if (isMain) {
  const args = process.argv.slice(2);
  if (args[0] === '--self-test') {
    console.log(JSON.stringify(runSelfTest(), null, 2));
  } else if (args[0] === '--verify-c11' && args[1]) {
    const res = verifyC11FmaDifferential(args[1]);
    console.log(JSON.stringify(res, null, 2));
    process.exit(res.ok ? 0 : 1);
  } else if (args[0] === '--verify-seal' && args[1] && args[2]) {
    const sealRaw = fs.readFileSync(args[1]);
    const sealBytes = sealRaw.length === 224 ? sealRaw : Buffer.from(JSON.parse(sealRaw.toString('utf8')).seal224_hex, 'hex');
    const payload = fs.readFileSync(args[2]);
    const epoch = args[3] ? Number(args[3]) : 1;
    const res = ssSealVerify224(sealBytes, payload, { expectedEpoch: epoch });
    console.log(JSON.stringify(res, null, 2));
    process.exit(res.ok ? 0 : 1);
  } else if (args[0] === '--verify-ksat') {
    const res = verifySubexpKsatNative(args[1] || null);
    console.log(JSON.stringify(res, null, 2));
    process.exit(res.ok ? 0 : 1);
  } else {
    console.error('Usage: node verify_softspace_seal.mjs <--self-test | --verify-ksat [bin] | --verify-c11 <file.c> | --verify-seal <seal.bin> <payload> [epoch]>');
    process.exit(2);
  }
}
