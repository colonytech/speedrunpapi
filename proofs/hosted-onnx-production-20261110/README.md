# Production ONNX proof · 10 November 2026

On 10 November 2026 the hosted service processed a synthetic ONNX model through a funded TEST entitlement. Its `colony-onnx-runner` container produced the candidate and proof. An independent verifier replayed the result and accepted one exact transformation stage. The service has since retired. The same evidence runs locally.

- Hosted job ID: `fe734160-9a40-4669-ab33-169a94943ef8`
- Original source digest: `sha256:589a59ecbda74775cfa4aad73e2444e3689bbb1829712aa5b3ec4da0b7aff2a5`
- Plan digest: `sha256:bf4be4f9ea39d43cb5a85d6bc31d76c538e9d048ac5a8c0516f25f7569cc0ddc`
- Delivered ONNX digest: `sha256:adf8cf00d9eb0286bef42db9d10c6d1069ef7b938230a98b7b64754d78b2faee`
- Verified exact transformation stages: `1`
- The timing records one run of `CPUExecutionProvider` on the optimization host. The proof establishes exact equivalence of the transformation.

Run independent replay from the repository root after installing Python, `onnx` and `numpy`:

`node bin/speedrunpapi.mjs verify-onnx proofs/hosted-onnx-production-20261110/source.onnx proofs/hosted-onnx-production-20261110/artifacts`

The [local verifier](../../verifiers/onnx/) reads the original ONNX bytes, the plan, the executable candidate, each stage proof and the recorded cost decision. It runs offline. The public packet contains the evidence for equivalence and the recorded CPU timing. The production receipt, credit ledger and credentials remain private.
