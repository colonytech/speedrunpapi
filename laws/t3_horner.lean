import glean.speak
open glean

/-! closed-world reversible T3 multiplication-free exact-16 accumulator & rounding law for speedrunpapi.
    written once and forward matching proofs/exact-llm/t3_token.c (add, sub, shift_round,
    and bit-serial Horner multiply-accumulate without hardware multiply instructions). -/

world t3_machine closed where
  registers
    acc[k < 8] : i64
    out[k < 8] : i64
    cnt[k < 8] : u64
  fns
    t3_round(v, k) = (v + ((1 << k) >> 1)) >> k

/-- reversible T3 signed-digit accumulator op (op: 0=ADD, 1=SUB) with operation count -/
law t3_accum(lane, op, x) of t3_machine {
  when op == 0 { acc[lane] += x }
  when op == 1 { acc[lane] -= x }
  cnt[0] += 1
}

/-- reversible T3 bit-serial multiply-free Horner accumulation: acc[lane] += x * wt using shifts/adds only -/
law t3_horner_mac(lane, x, wt) of t3_machine {
  each b < 16 {
    when ((wt >> b) & 1) == 1 {
      acc[lane] += x << b
      cnt[1] += 1
    }
  }
}

/-- reversible half-up right-shift rounding witness matching shift_round(v, k) in t3_token.c -/
law t3_emit_round(lane, k) of t3_machine {
  out[lane] += t3_round(acc[lane], k)
  cnt[2] += 1
}

def main : IO Unit := speak "" t3_machine [t3_accum.c, t3_horner_mac.c, t3_emit_round.c]
