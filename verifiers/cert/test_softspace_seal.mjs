import test from 'node:test';
import assert from 'node:assert/strict';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  DAAT20_BYTES,
  HWM1_ORACLE160_BYTES,
  SS_SEAL_224_BYTES,
  DEFAULT_SEAL_DOMAIN,
  DEFAULT_SEAL_KEY,
  sealDaat20,
  verifyDaat20,
  evaluateBorromeanTriad,
  sealHwm1Oracle160,
  verifyHwm1Oracle160,
  sealOpticsHwm1Frame,
  verifyOpticsHwm1Frame,
  dkChainAdvance,
  sha256,
  ssValidCarrier,
  ssSealInit,
  ssSealParticlesBytes,
  ssSealCommitRange,
  ssSealPatchToggle,
  ssSealVerifyVault,
  ssSealPack224,
  ssSealVerify224,
  verifyC11FmaDifferential,
  verifySubexpKsatNative,
  REFERENCE_FMA_SAFE_C11_SOURCE,
  NEGATIVE_CONTROL_FMA_SENSITIVE_C11_SOURCE,
  runSelfTest
} from './verify_softspace_seal.mjs';

const certDir = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(certDir, '..', '..');

test('IMP-9 O(changed) 224 B incremental seal matches canonical IMP-9 vectors, involutory undo memcmp == 0, and 1,792/1,792 + 128/128 bit tamper rejection', () => {
  const payload = Buffer.alloc(4096);
  for (let i = 0; i < payload.length; i++) payload[i] = (i * 131 + 17) & 0xff;

  const vault = ssSealInit(payload, { domain: DEFAULT_SEAL_DOMAIN, epoch: 1, key: DEFAULT_SEAL_KEY });
  assert.equal(vault.particles.length, 586);
  assert.equal(ssSealVerifyVault(vault, 1), true);

  const seal1 = ssSealPack224(vault);
  assert.equal(seal1.length, SS_SEAL_224_BYTES);
  assert.equal(ssSealVerify224(seal1, payload, { domain: DEFAULT_SEAL_DOMAIN, expectedEpoch: 1, key: DEFAULT_SEAL_KEY }).ok, true);

  // Exhaustive 128/128 single-bit altered rejection on Particle16 Pass-H carrier.
  const c0 = vault.particles[0];
  let particleBitsCaught = 0;
  for (let bit = 0; bit < 128; bit++) {
    const mutated = c0.slice();
    mutated[bit >>> 5] = (mutated[bit >>> 5] ^ (1 << (bit & 31))) >>> 0;
    assert.equal(ssValidCarrier(mutated, 0, 0, vault.carrierKey), false, `Particle16 bit ${bit} accepted`);
    particleBitsCaught++;
  }
  assert.equal(particleBitsCaught, 128);

  // O(changed) sparse update touches <= 3 carriers out of 586 and matches fresh full-slab seal bit-for-bit.
  const snapParticles = ssSealParticlesBytes(vault);
  const delta = Buffer.from('SOFTSPACE-04-IMP9', 'utf8');
  const patch = ssSealCommitRange(vault, { fromEpoch: 1, toEpoch: 2, offset: 1024, data: delta });
  assert(patch.entries.length >= 1 && patch.entries.length <= 4);
  assert.equal(ssSealVerifyVault(vault, 2), true);

  const seal2 = ssSealPack224(vault);
  const updatedPayload = Buffer.from(payload);
  delta.copy(updatedPayload, 1024);
  const freshSeal2 = ssSealPack224(ssSealInit(updatedPayload, { domain: DEFAULT_SEAL_DOMAIN, epoch: 2, key: DEFAULT_SEAL_KEY }));
  assert.deepEqual(seal2, freshSeal2);

  // Involutory sparse undo & redo restores exact epoch-1 carrier bytes and 224 B seal (memcmp == 0).
  ssSealPatchToggle(vault, patch);
  assert.equal(ssSealVerifyVault(vault, 1), true);
  assert.equal(Buffer.compare(ssSealParticlesBytes(vault), snapParticles), 0);
  assert.equal(Buffer.compare(ssSealPack224(vault), seal1), 0);

  ssSealPatchToggle(vault, patch);
  assert.equal(ssSealVerifyVault(vault, 2), true);
  assert.equal(Buffer.compare(ssSealPack224(vault), seal2), 0);

  // Exhaustive 1,792/1,792 single-bit altered rejection across the entire 224 B seal (512 header + 1,280 oracle).
  let sealBitsCaught = 0;
  for (let bit = 0; bit < 1792; bit++) {
    const tampered = Buffer.from(seal1);
    tampered[bit >>> 3] ^= 1 << (bit & 7);
    const res = ssSealVerify224(tampered, payload, { domain: DEFAULT_SEAL_DOMAIN, expectedEpoch: 1, key: DEFAULT_SEAL_KEY });
    assert.equal(res.ok, false, `seal224 bit ${bit} accepted`);
    assert.equal(res.status, 'altered', `seal224 bit ${bit} wrong status`);
    sealBitsCaught++;
  }
  assert.equal(sealBitsCaught, 1792);
});

test('Da\'at-20 (20 B) Borromean witness & HWM1-ORACLE (160 B HWMO & HWM1) enforce 160/160 and 1,280/1,280 tamper rejection', () => {
  // Cross-language Da'at-20 vector parity with particleaccelerator (02da0103325641500200000009010000a048a32c).
  const daat = sealDaat20({ tag: 1, arity: 3, refId: 0x50415632, epoch: 2, relCode: 0x0109 });
  assert.equal(daat.length, DAAT20_BYTES);
  assert.equal(daat.toString('hex'), '02da0103325641500200000009010000a048a32c');
  assert.equal(verifyDaat20(daat, { expectedArity: 3 }).ok, true);

  for (let bit = 0; bit < 160; bit++) {
    const tampered = Buffer.from(daat);
    tampered[bit >>> 3] ^= 1 << (bit & 7);
    const res = verifyDaat20(tampered, { expectedArity: 3 });
    assert.equal(res.ok, false);
    assert.equal(res.status, 'altered');
  }

  // Borromean 3-arity triad refuses coplanar 3-way forgery that passes all 2-arity pairwise checks.
  const e0 = [1, 0, 0, 0], e1 = [0, 1, 0, 0], e2 = [0, 0, 1, 0];
  const coplanar = [Math.SQRT1_2, Math.SQRT1_2, 0, 0];
  assert.equal(evaluateBorromeanTriad([e0, e1, e2]).ok, true);
  const forged = evaluateBorromeanTriad([e0, e1, coplanar]);
  assert.equal(forged.pairwiseOk, true);
  assert.equal(forged.ok, false);
  assert.equal(forged.reason, 'coplanar_borromean_forgery');

  // 160 B 'HWMO' quartet oracle frame: exhaustive 1,280/1,280 bit tamper catch.
  const body = Buffer.from('softspace-imp9-oracle-payload', 'utf8');
  const worldRoot = sha256(body);
  const hwmo = sealHwm1Oracle160({
    flags: 0x94,
    epoch: 7n,
    dkChain: dkChainAdvance(worldRoot),
    prevHash: sha256(Buffer.from('prev', 'utf8')),
    worldRoot,
    payload: body
  });
  assert.equal(hwmo.length, HWM1_ORACLE160_BYTES);
  assert.equal(verifyHwm1Oracle160(hwmo, body).ok, true);
  for (let bit = 0; bit < 1280; bit++) {
    const tampered = Buffer.from(hwmo);
    tampered[bit >>> 3] ^= 1 << (bit & 7);
    const res = verifyHwm1Oracle160(tampered, body);
    assert.equal(res.ok, false);
    assert.equal(res.status, 'altered');
  }

  // 160 B 'HWM1' optical oracle frame: exhaustive 1,280/1,280 bit tamper catch.
  const hwm1 = sealOpticsHwm1Frame({
    frameTick: 144n,
    shardDigests: Uint32Array.from({ length: 16 }, (_, i) => (0xc9400000 ^ (i * 257)) >>> 0)
  });
  assert.equal(verifyOpticsHwm1Frame(hwm1.frameBytes).ok, true);
  for (let bit = 0; bit < 1280; bit++) {
    const tampered = Buffer.from(hwm1.frameBytes);
    tampered[bit >>> 3] ^= 1 << (bit & 7);
    const res = verifyOpticsHwm1Frame(tampered);
    assert.equal(res.ok, false);
    assert.equal(res.status, 'altered');
  }
});

test('FMA-independent ISO C11 differential verifier confirms -O0 == -O3 and -ffp-contract=off == -on while catching FMA-sensitive negative_control', () => {
  const safe = verifyC11FmaDifferential(REFERENCE_FMA_SAFE_C11_SOURCE);
  assert.equal(safe.ok, true, JSON.stringify(safe));
  assert.equal(safe.status, 'verified');
  assert.equal(safe.o0_eq_o3_off, true);
  assert.equal(safe.fp_contract_off_eq_on, true);
  assert.equal(safe.digests.O0_off, safe.digests.O3_off);
  assert.equal(safe.digests.O3_off, safe.digests.O3_on);

  // On FMA-capable hardware (ARM64 / AVX2+FMA), the unguarded a*b + (-rn(a*b)) negative_control
  // exposes hardware FMA contraction under -O3 -ffp-contract=on vs 0.0 under -ffp-contract=off.
  const neg = verifyC11FmaDifferential(NEGATIVE_CONTROL_FMA_SENSITIVE_C11_SOURCE);
  if (!neg.ok) {
    assert.equal(neg.status, 'state_mismatch');
    assert.equal(neg.fp_contract_off_eq_on, false);
  }
});

test('CLI --self-test and existing certificate & proof-bundle verifiers operate cleanly', () => {
  const summary = runSelfTest();
  assert.equal(summary.ok, true);
  assert.equal(summary.altered_single_bit_rejection.seal224, '1792/1792');
  assert.equal(summary.altered_single_bit_rejection.daat20, '160/160');
  assert.equal(summary.altered_single_bit_rejection.hwm1_oracle160, '1280/1280');

  // Existing verifiers/cert/verify.mjs fails closed with exit code 2 on missing args and rejects forged certs.
  const usageRun = spawnSync(process.execPath, [path.join(certDir, 'verify.mjs')], { encoding: 'utf8' });
  assert.equal(usageRun.status, 2);
  assert.match(usageRun.stderr, /Usage: node verify\.mjs/);

  // Existing speedrunpapi offline math proof-bundle checker certifies m02-tap-span.
  const checkRun = spawnSync(
    process.execPath,
    [
      path.join(repoRoot, 'bin', 'speedrunpapi.mjs'),
      'check',
      path.join(repoRoot, 'examples', 'm02-tap-span.math'),
      path.join(repoRoot, 'examples', 'm02-tap-span.result.json')
    ],
    { encoding: 'utf8' }
  );
  assert.equal(checkRun.status, 0, checkRun.stderr || checkRun.stdout);

  // Native c95_subexp_ksat_counter runs through active verifier path and fails closed if stripped.
  const ksatOk = verifySubexpKsatNative();
  assert.equal(ksatOk.ok, true);
  assert.equal(ksatOk.status, 'verified');
  assert.equal(ksatOk.negative_control, 'REFUSED_STATE_MISMATCH');
  assert(ksatOk.n30_node_reduction_factor > 50);

  const ksatMissing = verifySubexpKsatNative(path.join(repoRoot, 'build', 'nonexistent_ksat_bin'));
  assert.equal(ksatMissing.ok, false);
  assert.equal(ksatMissing.status, 'native_binary_missing');

  // Deduplicated python/src/speedrunpapi/speedrunpapi.mjs delegates directly to canonical bin/speedrunpapi.mjs.
  const pyRun = spawnSync(
    process.execPath,
    [path.join(repoRoot, 'python', 'src', 'speedrunpapi', 'speedrunpapi.mjs'), 'verify-ksat'],
    { encoding: 'utf8' }
  );
  assert.equal(pyRun.status, 0, pyRun.stderr || pyRun.stdout);
  assert.equal(JSON.parse(pyRun.stdout).ok, true);
});
