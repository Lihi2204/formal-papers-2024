module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.QFTBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4-Qubit Quantum Fourier Transform `T`-Count Lower Bound (`main.tex:636`)

Computes the exact Choi-state 2nd Pauli moment
`R_2(|Φ_{QFT_4}⟩) = (920 + 117 √2) / 8192` for the 4-qubit Quantum Fourier Transform
`qftGate 4` (`Cslib.Quantum.qft 16`) via an exact 8-to-16 parity collapse and kernel-verified
Walsh–Hadamard transform over `ℤ[e^{iπ/8}]`, and applies Corollary `cor:M2U_Tlowerbound` to
prove `t(QFT_4) ≥ 8` (`main.tex:636`).

## Main results

* `Papers.arxiv_2409_06659.pauliMoment_two_choi_qft4`:
  `pauliMoment 2 (choiState (qftGate 4)) = (920 + 117 * Real.sqrt 2) / 8192`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_choi_qft4`:
  `M_2(|Φ_{QFT_4}⟩) = 13 - log_2 (920 + 117 * √2)`.
* `Papers.arxiv_2409_06659.tCount_qft4_ge_eight`:
  `(8 : ℕ∞) ≤ tCount (qftGate 4)` (`main.tex:636`).
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Exact `ℤ[e^{iπ/8}]` and `ℤ[cos(π/8)]` arithmetic -/

private def natBits3 (k : ℕ) (i : Fin 3) : Bool :=
  (k / 2 ^ i.1) % 2 == 1

private def natBits4 (k : ℕ) (i : Fin 4) : Bool :=
  (k / 2 ^ i.1) % 2 == 1

private theorem natToBits_three_eq (k : ℕ) : natToBits 3 k = natBits3 k :=
  funext fun i => natToBits_apply 3 k i

private theorem natToBits_four_eq (k : ℕ) : natToBits 4 k = natBits4 k :=
  funext fun i => natToBits_apply 4 k i

/-- Element `a + b cos(π/8) + d cos(π/4) + e cos(3π/8) ∈ ℝ` with integer coefficients. -/
private structure Cos16 where
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

private def Cos16.add (x y : Cos16) : Cos16 :=
  ⟨x.a + y.a, x.b + y.b, x.d + y.d, x.e + y.e⟩

private def Cos16.smul2 (x : Cos16) : Cos16 :=
  ⟨2 * x.a, 2 * x.b, 2 * x.d, 2 * x.e⟩

/-- Computes `2 * x²` in the basis `(1, cos(π/8), cos(π/4), cos(3π/8))`. -/
private def Cos16.sq2 (x : Cos16) : Cos16 :=
  ⟨2 * x.a * x.a + x.b * x.b + x.d * x.d + x.e * x.e,
   4 * x.a * x.b + 2 * x.b * x.d + 2 * x.d * x.e,
   4 * x.a * x.d + x.b * x.b - x.e * x.e + 2 * x.b * x.e,
   4 * x.a * x.e + 2 * x.b * x.d - 2 * x.d * x.e⟩

private noncomputable def evalCos16 (x : Cos16) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.cos (Real.pi / 8) +
    (x.d : ℝ) * Real.cos (Real.pi / 4) + (x.e : ℝ) * Real.cos (3 * Real.pi / 8)

private theorem evalCos16_add (x y : Cos16) :
    evalCos16 (x.add y) = evalCos16 x + evalCos16 y := by
  simp only [evalCos16, Cos16.add, Int.cast_add]; ring

private theorem evalCos16_smul2 (x : Cos16) :
    evalCos16 x.smul2 = 2 * evalCos16 x := by
  simp only [evalCos16, Cos16.smul2, Int.cast_mul, Int.cast_ofNat]; ring

private theorem cos_pi_eight_sq :
    2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.cos (Real.pi / 4) := by
  have h := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
  linarith

private theorem cos_pi_four_sq :
    2 * Real.cos (Real.pi / 4) ^ 2 = 1 := by
  rw [Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem cos_three_pi_eight_sq :
    2 * Real.cos (3 * Real.pi / 8) ^ 2 = 1 - Real.cos (Real.pi / 4) := by
  have h := Real.cos_two_mul (3 * Real.pi / 8)
  have h2 : Real.cos (2 * (3 * Real.pi / 8)) = -Real.cos (Real.pi / 4) := by
    rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  linarith

private theorem two_cos_pi_eight_cos_pi_four :
    2 * Real.cos (Real.pi / 8) * Real.cos (Real.pi / 4) =
      Real.cos (Real.pi / 8) + Real.cos (3 * Real.pi / 8) := by
  have h1 := Real.cos_add (Real.pi / 4) (Real.pi / 8)
  have h2 := Real.cos_sub (Real.pi / 4) (Real.pi / 8)
  rw [show Real.pi / 4 + Real.pi / 8 = 3 * Real.pi / 8 by ring] at h1
  rw [show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring] at h2
  linarith

private theorem two_cos_pi_eight_cos_three_pi_eight :
    2 * Real.cos (Real.pi / 8) * Real.cos (3 * Real.pi / 8) = Real.cos (Real.pi / 4) := by
  have h1 := Real.cos_add (3 * Real.pi / 8) (Real.pi / 8)
  have h2 := Real.cos_sub (3 * Real.pi / 8) (Real.pi / 8)
  rw [show 3 * Real.pi / 8 + Real.pi / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1
  rw [show 3 * Real.pi / 8 - Real.pi / 8 = Real.pi / 4 by ring] at h2
  linarith

private theorem two_cos_pi_four_cos_three_pi_eight :
    2 * Real.cos (Real.pi / 4) * Real.cos (3 * Real.pi / 8) =
      Real.cos (Real.pi / 8) - Real.cos (3 * Real.pi / 8) := by
  have h1 := Real.cos_add (3 * Real.pi / 8) (Real.pi / 4)
  have h2 := Real.cos_sub (3 * Real.pi / 8) (Real.pi / 4)
  have h3 : Real.cos (3 * Real.pi / 8 + Real.pi / 4) = -Real.cos (3 * Real.pi / 8) := by
    rw [show 3 * Real.pi / 8 + Real.pi / 4 = Real.pi - 3 * Real.pi / 8 by ring, Real.cos_pi_sub]
  rw [h3] at h1
  rw [show 3 * Real.pi / 8 - Real.pi / 4 = Real.pi / 8 by ring] at h2
  linarith

private theorem evalCos16_sq2 (x : Cos16) :
    evalCos16 x.sq2 = 2 * (evalCos16 x) ^ 2 := by
  simp only [evalCos16, Cos16.sq2, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -(x.b : ℝ) ^ 2 * cos_pi_eight_sq
    -(x.d : ℝ) ^ 2 * cos_pi_four_sq
    -(x.e : ℝ) ^ 2 * cos_three_pi_eight_sq
    -2 * (x.b : ℝ) * (x.d : ℝ) * two_cos_pi_eight_cos_pi_four
    -2 * (x.b : ℝ) * (x.e : ℝ) * two_cos_pi_eight_cos_three_pi_eight
    -2 * (x.d : ℝ) * (x.e : ℝ) * two_cos_pi_four_cos_three_pi_eight

/-- Element `∑_{j=0}^7 c_j ω^j ∈ ℤ[ω]` where `ω = e^{iπ/8}` (`ω⁸ = -1`). -/
private structure ZOmega16 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq

private def ZOmega16.add (x y : ZOmega16) : ZOmega16 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

private def ZOmega16.sub (x y : ZOmega16) : ZOmega16 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3,
   x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7⟩

private def ZOmega16.wpow (k : ℕ) : ZOmega16 :=
  match k % 16 with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  | 8 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨0, -1, 0, 0, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
  | 11 => ⟨0, 0, 0, -1, 0, 0, 0, 0⟩
  | 12 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
  | 13 => ⟨0, 0, 0, 0, 0, -1, 0, 0⟩
  | 14 => ⟨0, 0, 0, 0, 0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, -1⟩

private def ZOmega16.reCos16 (z : ZOmega16) : Cos16 :=
  ⟨z.c0, z.c1 - z.c7, z.c2 - z.c6, z.c3 - z.c5⟩

private def ZOmega16.imCos16 (z : ZOmega16) : Cos16 :=
  ⟨z.c4, z.c3 + z.c5, z.c2 + z.c6, z.c1 + z.c7⟩

private def ZOmega16.eightNorm4 (z : ZOmega16) : Cos16 :=
  (z.reCos16.sq2.add z.imCos16.sq2).sq2

private noncomputable def omega16 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 16)

private theorem omega16_pow_eight : omega16 ^ 8 = -1 := by
  rw [omega16, ← Complex.exp_nat_mul,
    show (8 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 16) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_mul_I

private theorem omega16_pow_sixteen : omega16 ^ 16 = 1 := by
  rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, omega16_pow_eight]; norm_num

private theorem omega16_pow_mod (k : ℕ) : omega16 ^ (k % 16) = omega16 ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 16]
  rw [pow_add, pow_mul, omega16_pow_sixteen, one_pow, one_mul]

private theorem omega16_pow_eq_cos_sin (j : ℕ) :
    omega16 ^ j = ((Real.cos (j * Real.pi / 8) : ℝ) : ℂ) +
      ((Real.sin (j * Real.pi / 8) : ℝ) : ℂ) * Complex.I := by
  rw [omega16, ← Complex.exp_nat_mul,
    show (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 16) =
      ((j * Real.pi / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private noncomputable def evalZ16 (z : ZOmega16) : ℂ :=
  (z.c0 : ℂ) + (z.c1 : ℂ) * omega16 + (z.c2 : ℂ) * omega16 ^ 2 + (z.c3 : ℂ) * omega16 ^ 3 +
    (z.c4 : ℂ) * omega16 ^ 4 + (z.c5 : ℂ) * omega16 ^ 5 + (z.c6 : ℂ) * omega16 ^ 6 +
    (z.c7 : ℂ) * omega16 ^ 7

private theorem evalZ16_add (x y : ZOmega16) :
    evalZ16 (x.add y) = evalZ16 x + evalZ16 y := by
  simp only [evalZ16, ZOmega16.add, Int.cast_add]; ring

private theorem evalZ16_sub (x y : ZOmega16) :
    evalZ16 (x.sub y) = evalZ16 x - evalZ16 y := by
  simp only [evalZ16, ZOmega16.sub, Int.cast_sub]; ring

private theorem evalZ16_wpow (k : ℕ) :
    evalZ16 (ZOmega16.wpow k) = omega16 ^ k := by
  rw [← omega16_pow_mod k]
  have hk : k % 16 < 16 := Nat.mod_lt k (by norm_num)
  simp only [ZOmega16.wpow]
  interval_cases (k % 16) <;>
    simp only [evalZ16, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero, zero_add]
  · simp
  · simp
  · rw [show (8 : ℕ) = 8 + 0 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (9 : ℕ) = 8 + 1 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (11 : ℕ) = 8 + 3 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (13 : ℕ) = 8 + 5 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (14 : ℕ) = 8 + 6 by rfl, pow_add, omega16_pow_eight]; ring
  · rw [show (15 : ℕ) = 8 + 7 by rfl, pow_add, omega16_pow_eight]; ring

private theorem evalZ16_re (z : ZOmega16) :
    (evalZ16 z).re = evalCos16 z.reCos16 := by
  have h1 : omega16 = omega16 ^ 1 := (pow_one _).symm
  rw [evalZ16, omega16_pow_eq_cos_sin 7, omega16_pow_eq_cos_sin 6, omega16_pow_eq_cos_sin 5,
    omega16_pow_eq_cos_sin 4, omega16_pow_eq_cos_sin 3, omega16_pow_eq_cos_sin 2, h1,
    omega16_pow_eq_cos_sin 1]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat]
  have hc1 : Real.cos (1 * Real.pi / 8) = Real.cos (Real.pi / 8) := by ring_nf
  have hc2 : Real.cos (2 * Real.pi / 8) = Real.cos (Real.pi / 4) := by ring_nf
  have hc4 : Real.cos (4 * Real.pi / 8) = 0 := by
    rw [show (4 : ℝ) * Real.pi / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hc5 : Real.cos (5 * Real.pi / 8) = -Real.cos (3 * Real.pi / 8) := by
    rw [show (5 : ℝ) * Real.pi / 8 = Real.pi - 3 * Real.pi / 8 by ring, Real.cos_pi_sub]
  have hc6 : Real.cos (6 * Real.pi / 8) = -Real.cos (Real.pi / 4) := by
    rw [show (6 : ℝ) * Real.pi / 8 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hc7 : Real.cos (7 * Real.pi / 8) = -Real.cos (Real.pi / 8) := by
    rw [show (7 : ℝ) * Real.pi / 8 = Real.pi - Real.pi / 8 by ring, Real.cos_pi_sub]
  rw [hc1, hc2, hc4, hc5, hc6, hc7]
  simp only [evalCos16, ZOmega16.reCos16, Int.cast_sub]
  ring

private theorem evalZ16_im (z : ZOmega16) :
    (evalZ16 z).im = evalCos16 z.imCos16 := by
  have h1 : omega16 = omega16 ^ 1 := (pow_one _).symm
  rw [evalZ16, omega16_pow_eq_cos_sin 7, omega16_pow_eq_cos_sin 6, omega16_pow_eq_cos_sin 5,
    omega16_pow_eq_cos_sin 4, omega16_pow_eq_cos_sin 3, omega16_pow_eq_cos_sin 2, h1,
    omega16_pow_eq_cos_sin 1]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
  have hs1 : Real.sin (1 * Real.pi / 8) = Real.cos (3 * Real.pi / 8) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hs2 : Real.sin (2 * Real.pi / 8) = Real.cos (Real.pi / 4) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hs3 : Real.sin (3 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hs4 : Real.sin (4 * Real.pi / 8) = 1 := by
    rw [show (4 : ℝ) * Real.pi / 8 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs5 : Real.sin (5 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [show (5 : ℝ) * Real.pi / 8 = Real.pi - 3 * Real.pi / 8 by ring, Real.sin_pi_sub, hs3]
  have hs6 : Real.sin (6 * Real.pi / 8) = Real.cos (Real.pi / 4) := by
    rw [show (6 : ℝ) * Real.pi / 8 = Real.pi - 2 * Real.pi / 8 by ring, Real.sin_pi_sub, hs2]
  have hs7 : Real.sin (7 * Real.pi / 8) = Real.cos (3 * Real.pi / 8) := by
    rw [show (7 : ℝ) * Real.pi / 8 = Real.pi - 1 * Real.pi / 8 by ring, Real.sin_pi_sub, hs1]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  simp only [evalCos16, ZOmega16.imCos16, Int.cast_add]
  ring

private theorem evalCos16_eightNorm4 (z : ZOmega16) :
    evalCos16 z.eightNorm4 = 8 * ‖evalZ16 z‖ ^ 4 := by
  have hnsq : ‖evalZ16 z‖ ^ 2 = (evalZ16 z).re ^ 2 + (evalZ16 z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [ZOmega16.eightNorm4, evalCos16_sq2, evalCos16_add, evalCos16_sq2, evalCos16_sq2,
    ← evalZ16_re, ← evalZ16_im, show ‖evalZ16 z‖ ^ 4 = (‖evalZ16 z‖ ^ 2) ^ 2 by ring, hnsq]
  ring

/-! ### Unboxed 8-element radix-2 Walsh–Hadamard transform over `ZOmega16` -/

private structure Vec8Z16 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

private def Vec8Z16.get {α : Type} (v : Vec8Z16 α) : Fin 8 → α
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4
  | ⟨5, _⟩ => v.v5
  | ⟨6, _⟩ => v.v6
  | ⟨7, _⟩ => v.v7

private def Vec8Z16.wht (v : Vec8Z16 ZOmega16) : Vec8Z16 ZOmega16 :=
  let a0 := v.v0.add v.v1; let a1 := v.v0.sub v.v1
  let a2 := v.v2.add v.v3; let a3 := v.v2.sub v.v3
  let a4 := v.v4.add v.v5; let a5 := v.v4.sub v.v5
  let a6 := v.v6.add v.v7; let a7 := v.v6.sub v.v7
  let b0 := a0.add a2; let b1 := a1.add a3
  let b2 := a0.sub a2; let b3 := a1.sub a3
  let b4 := a4.add a6; let b5 := a5.add a7
  let b6 := a4.sub a6; let b7 := a5.sub a7
  ⟨b0.add b4, b1.add b5, b2.add b6, b3.add b7,
   b0.sub b4, b1.sub b5, b2.sub b6, b3.sub b7⟩

private def Vec8Z16.transpose {α : Type} (m : Vec8Z16 (Vec8Z16 α)) : Vec8Z16 (Vec8Z16 α) :=
  ⟨⟨m.v0.v0, m.v1.v0, m.v2.v0, m.v3.v0, m.v4.v0, m.v5.v0, m.v6.v0, m.v7.v0⟩,
   ⟨m.v0.v1, m.v1.v1, m.v2.v1, m.v3.v1, m.v4.v1, m.v5.v1, m.v6.v1, m.v7.v1⟩,
   ⟨m.v0.v2, m.v1.v2, m.v2.v2, m.v3.v2, m.v4.v2, m.v5.v2, m.v6.v2, m.v7.v2⟩,
   ⟨m.v0.v3, m.v1.v3, m.v2.v3, m.v3.v3, m.v4.v3, m.v5.v3, m.v6.v3, m.v7.v3⟩,
   ⟨m.v0.v4, m.v1.v4, m.v2.v4, m.v3.v4, m.v4.v4, m.v5.v4, m.v6.v4, m.v7.v4⟩,
   ⟨m.v0.v5, m.v1.v5, m.v2.v5, m.v3.v5, m.v4.v5, m.v5.v5, m.v6.v5, m.v7.v5⟩,
   ⟨m.v0.v6, m.v1.v6, m.v2.v6, m.v3.v6, m.v4.v6, m.v5.v6, m.v6.v6, m.v7.v6⟩,
   ⟨m.v0.v7, m.v1.v7, m.v2.v7, m.v3.v7, m.v4.v7, m.v5.v7, m.v6.v7, m.v7.v7⟩⟩

private def Vec8Z16.whtRows (m : Vec8Z16 (Vec8Z16 ZOmega16)) : Vec8Z16 (Vec8Z16 ZOmega16) :=
  ⟨m.v0.wht, m.v1.wht, m.v2.wht, m.v3.wht, m.v4.wht, m.v5.wht, m.v6.wht, m.v7.wht⟩

private def Vec8Z16.wht2D (m : Vec8Z16 (Vec8Z16 ZOmega16)) : Vec8Z16 (Vec8Z16 ZOmega16) :=
  m.whtRows.transpose.whtRows

private def Vec8Z16.sumEightNorm4 (v : Vec8Z16 ZOmega16) : Cos16 :=
  v.v0.eightNorm4.add (v.v1.eightNorm4.add (v.v2.eightNorm4.add (v.v3.eightNorm4.add
    (v.v4.eightNorm4.add (v.v5.eightNorm4.add (v.v6.eightNorm4.add v.v7.eightNorm4))))))

private def Vec8Z16.sumEightNorm4_2D (m : Vec8Z16 (Vec8Z16 ZOmega16)) : Cos16 :=
  m.v0.sumEightNorm4.add (m.v1.sumEightNorm4.add (m.v2.sumEightNorm4.add
    (m.v3.sumEightNorm4.add (m.v4.sumEightNorm4.add (m.v5.sumEightNorm4.add
      (m.v6.sumEightNorm4.add m.v7.sumEightNorm4))))))

private def qft4Phase (a c u y : ℕ) : ℕ :=
  ((u ^^^ c) * (y ^^^ a) + 15 * u * y) % 16

private def qft4RowGrid (a c u : ℕ) : Vec8Z16 ZOmega16 :=
  ⟨ZOmega16.wpow (qft4Phase a c u 0), ZOmega16.wpow (qft4Phase a c u 1),
   ZOmega16.wpow (qft4Phase a c u 2), ZOmega16.wpow (qft4Phase a c u 3),
   ZOmega16.wpow (qft4Phase a c u 4), ZOmega16.wpow (qft4Phase a c u 5),
   ZOmega16.wpow (qft4Phase a c u 6), ZOmega16.wpow (qft4Phase a c u 7)⟩

private def qft4Grid (a c : ℕ) : Vec8Z16 (Vec8Z16 ZOmega16) :=
  ⟨qft4RowGrid a c 0, qft4RowGrid a c 1, qft4RowGrid a c 2, qft4RowGrid a c 3,
   qft4RowGrid a c 4, qft4RowGrid a c 5, qft4RowGrid a c 6, qft4RowGrid a c 7⟩

private def qft4Block (a c : ℕ) : Cos16 :=
  (qft4Grid a c).wht2D.sumEightNorm4_2D

private def qft4TriRow0 : Cos16 :=
  (qft4Block 0 0).add ((qft4Block 0 1).add ((qft4Block 0 2).add ((qft4Block 0 3).add
    ((qft4Block 0 4).add ((qft4Block 0 5).add ((qft4Block 0 6).add (qft4Block 0 7))))))).smul2

private def qft4TriRow1 : Cos16 :=
  (qft4Block 1 1).add ((qft4Block 1 2).add ((qft4Block 1 3).add ((qft4Block 1 4).add
    ((qft4Block 1 5).add ((qft4Block 1 6).add (qft4Block 1 7)))))).smul2

private def qft4TriRow2 : Cos16 :=
  (qft4Block 2 2).add ((qft4Block 2 3).add ((qft4Block 2 4).add ((qft4Block 2 5).add
    ((qft4Block 2 6).add (qft4Block 2 7))))).smul2

private def qft4TriRow3 : Cos16 :=
  (qft4Block 3 3).add ((qft4Block 3 4).add ((qft4Block 3 5).add
    ((qft4Block 3 6).add (qft4Block 3 7)))).smul2

private def qft4TriRow4 : Cos16 :=
  (qft4Block 4 4).add ((qft4Block 4 5).add ((qft4Block 4 6).add (qft4Block 4 7))).smul2

private def qft4TriRow5 : Cos16 :=
  (qft4Block 5 5).add ((qft4Block 5 6).add (qft4Block 5 7)).smul2

private def qft4TriRow6 : Cos16 :=
  (qft4Block 6 6).add (qft4Block 6 7).smul2

private def qft4TriRow7 : Cos16 :=
  qft4Block 7 7

private theorem qft4TriRow0_eq : qft4TriRow0 = ⟨415236096, 0, 44040192, 0⟩ := by decide
private theorem qft4TriRow1_eq : qft4TriRow1 = ⟨177537024, 0, 109314048, 0⟩ := by decide
private theorem qft4TriRow2_eq : qft4TriRow2 = ⟨154140672, 0, 18874368, 0⟩ := by decide
private theorem qft4TriRow3_eq : qft4TriRow3 = ⟨104005632, 0, 52690944, 0⟩ := by decide
private theorem qft4TriRow4_eq : qft4TriRow4 = ⟨46137344, 0, 0, 0⟩ := by decide
private theorem qft4TriRow5_eq : qft4TriRow5 = ⟨34406400, 0, 13369344, 0⟩ := by decide
private theorem qft4TriRow6_eq : qft4TriRow6 = ⟨22020096, 0, 0, 0⟩ := by decide
private theorem qft4TriRow7_eq : qft4TriRow7 = ⟨11206656, 0, 7077888, 0⟩ := by decide

private theorem bool_add_eq16 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq16 (a b : Bool) : a * b = (a && b) := rfl

private theorem evalZ16_wht_get (v : Vec8Z16 ZOmega16) (b : Fin 8) :
    evalZ16 (v.wht.get b) =
      ∑ y : Fin 8, evalZ16 (v.get y) * (signVal (natBits3 b.1 ⬝ᵥ natBits3 y.1) : ℂ) := by
  have hsum : ∀ f : Fin 8 → ℂ,
      ∑ y : Fin 8, f y = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [hsum]
  fin_cases b <;>
    simp only [Vec8Z16.wht, Vec8Z16.get, evalZ16_add, evalZ16_sub, natBits3, dotProduct,
      Fin.sum_univ_three, bool_mul_eq16, bool_add_eq16] <;>
    norm_num <;>
    ring

private theorem evalZ16_wht2D_get (m : Vec8Z16 (Vec8Z16 ZOmega16)) (b d : Fin 8) :
    evalZ16 ((m.wht2D.get b).get d) =
      ∑ u : Fin 8, ∑ y : Fin 8,
        evalZ16 ((m.get u).get y) *
          (signVal (natBits3 b.1 ⬝ᵥ natBits3 y.1 + natBits3 d.1 ⬝ᵥ natBits3 u.1) : ℂ) := by
  have htr : ∀ u : Fin 8, ((m.whtRows.transpose).get b).get u = (m.get u).wht.get b := by
    intro u; fin_cases b <;> fin_cases u <;> rfl
  have h1 : (m.wht2D.get b).get d = ((m.whtRows.transpose).get b).wht.get d := by
    fin_cases b <;> rfl
  rw [h1, evalZ16_wht_get]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [htr u, evalZ16_wht_get, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : (signVal (natBits3 b.1 ⬝ᵥ natBits3 y.1 + natBits3 d.1 ⬝ᵥ natBits3 u.1) : ℂ) =
      (signVal (natBits3 b.1 ⬝ᵥ natBits3 y.1) : ℂ) *
        (signVal (natBits3 d.1 ⬝ᵥ natBits3 u.1) : ℂ) := by
    exact_mod_cast signVal_xor _ _
  rw [hs]; ring

private theorem sum_eightNorm4_vec8 (v : Vec8Z16 ZOmega16) :
    8 * (∑ i : Fin 8, ‖evalZ16 (v.get i)‖ ^ 4) = evalCos16 v.sumEightNorm4 := by
  have hsum : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [hsum]
  simp only [Vec8Z16.get, Vec8Z16.sumEightNorm4, evalCos16_add, evalCos16_eightNorm4]
  ring

private theorem sum_eightNorm4_vec8_2D (m : Vec8Z16 (Vec8Z16 ZOmega16)) :
    8 * (∑ b : Fin 8, ∑ d : Fin 8, ‖evalZ16 ((m.get b).get d)‖ ^ 4) =
      evalCos16 m.sumEightNorm4_2D := by
  have hsum : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
    simp [Fin.sum_univ_eight]
  rw [Finset.mul_sum]
  simp_rw [sum_eightNorm4_vec8]
  rw [hsum]
  simp only [Vec8Z16.get, Vec8Z16.sumEightNorm4_2D, evalCos16_add]
  ring

private def fin16Split : Fin 16 ≃ Fin 8 × Bool where
  toFun k := (⟨k.1 % 8, Nat.mod_lt _ (by norm_num)⟩, decide (8 ≤ k.1))
  invFun p := ⟨p.1.1 + if p.2 then 8 else 0, by cases p.2 <;> simp <;> omega⟩
  left_inv k := by
    ext
    by_cases h : 8 ≤ k.1
    · simp [h]; omega
    · simp [h]; omega
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, b⟩
    cases b <;> ext <;> simp <;> omega

private def xor1Fin8_16 (d : Fin 8) : Fin 8 :=
  ⟨d.1 ^^^ 1, by fin_cases d <;> decide⟩

/-! ### Exact Choi 2nd Pauli moment and `T`-count lower bound for `QFT_4` (`main.tex:636`) -/

private noncomputable def qft4ACVal (a c : Fin 16) : ℝ :=
  ∑ b0 : Fin 8, ∑ d0 : Fin 8, ‖evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get d0)‖ ^ 4

private theorem qft4_pauliExpect_norm (a b c d : Fin 4 → Bool) :
    |pauliExpect (choiState (qftGate 4)) (Fin.append a c) (Fin.append b d)| =
      (256 : ℝ)⁻¹ * ‖∑ u : Fin 16, ∑ y : Fin 16,
        omega16 ^ qft4Phase (bitsToNat a) (bitsToNat c) u.1 y.1 *
          (signVal (b ⬝ᵥ natToBits 4 y.1 + d ⬝ᵥ natToBits 4 u.1) : ℂ)‖ := by
  rw [← norm_trace_pureState_mul_hermPauli, pauliExpect_maxEntangled_tensor_mul]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
    norm_pow, Complex.norm_ofNat]
  have htr_eq : ((qftGate 4).1ᴴ * hermPauli a b * (qftGate 4).1 * hermPauli c d).trace =
      (16 : ℂ)⁻¹ * (Complex.I ^ (bitOverlapCount a b + bitOverlapCount c d) *
        (signVal (b ⬝ᵥ a) : ℂ)) *
      ∑ u : Fin 16, ∑ y : Fin 16,
        omega16 ^ qft4Phase (bitsToNat a) (bitsToNat c) u.1 y.1 *
          (signVal (b ⬝ᵥ natToBits 4 y.1 + d ⬝ᵥ natToBits 4 u.1) : ℂ) := by
    have hs16 : ((Real.sqrt (2 ^ 4) : ℝ) : ℂ) * ((Real.sqrt (2 ^ 4) : ℝ) : ℂ) = 16 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv16 : ((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹ =
        (16 : ℂ)⁻¹ := by
      rw [← mul_inv, hs16]
    have hphase : ∀ u y : Fin 4 → Bool,
        star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
            ((2 ^ 4 : ℕ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
            (bitsToNat (u + c) : ℂ) / ((2 ^ 4 : ℕ) : ℂ)) =
          omega16 ^ qft4Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) := by
      intro u y
      rw [Complex.star_def, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
          (bitsToNat u : ℂ) / ((2 ^ 4 : ℕ) : ℂ)) =
          -(2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
            ((2 ^ 4 : ℕ) : ℂ)) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]; ring
      rw [hconj, ← Complex.exp_add, bitsToNat_add_eq_xor y a, bitsToNat_add_eq_xor u c]
      rw [qft4Phase, omega16_pow_mod, omega16, ← Complex.exp_nat_mul]
      have hexp_shift :
          (((bitsToNat u ^^^ bitsToNat c) * (bitsToNat y ^^^ bitsToNat a) +
            15 * bitsToNat u * bitsToNat y : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 16) =
          (-(2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat u : ℂ) /
            ((2 ^ 4 : ℕ) : ℂ)) +
          2 * Real.pi * Complex.I * ((bitsToNat y ^^^ bitsToNat a : ℕ) : ℂ) *
            ((bitsToNat u ^^^ bitsToNat c : ℕ) : ℂ) / ((2 ^ 4 : ℕ) : ℂ)) +
          ((bitsToNat u * bitsToNat y : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      conv_rhs =>
        rw [hexp_shift, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
          one_pow, mul_one]
    let e4 : (Fin 4 → Bool) ≃ Fin 16 :=
      { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
        invFun := fun k => natToBits 4 k.1
        left_inv := natToBits_bitsToNat
        right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) }
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    have hterm_u : ∀ u : Fin 4 → Bool,
        (∑ x : Fin 4 → Bool,
          (∑ w : Fin 4 → Bool,
            (∑ y : Fin 4 → Bool, star ((qftGate 4).1 y u) * hermPauli a b y w) *
              (qftGate 4).1 w x) *
          hermPauli c d x u) =
        (16 : ℂ)⁻¹ * (Complex.I ^ (bitOverlapCount a b + bitOverlapCount c d) *
          (signVal (b ⬝ᵥ a) : ℂ)) *
        ∑ y : Fin 4 → Bool,
          omega16 ^ qft4Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) *
            (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) := by
      intro u
      rw [Finset.sum_eq_single (u + c) (fun x _ hx => by
        have hne : u ≠ x + c := fun h => hx (by simpa using congrArg (· + c) h.symm)
        rw [hermPauli_apply, ite_eq_right hne, mul_zero]) (by simp)]
      have huc : u = u + c + c := by simp
      rw [hermPauli_apply, ite_eq_left huc]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y + a) (fun w _ hw => by
        rw [hermPauli_apply, ite_eq_right hw, mul_zero, zero_mul, zero_mul]) (by simp)]
      rw [hermPauli_apply, ite_eq_left rfl, qftGate_apply, qftGate_apply,
        Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]
      have hya : (signVal (b ⬝ᵥ (y + a)) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ) =
          (signVal (b ⬝ᵥ a) : ℂ) * (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) := by
        have h1 : (signVal (b ⬝ᵥ (y + a)) : ℂ) =
            (signVal (b ⬝ᵥ y) : ℂ) * (signVal (b ⬝ᵥ a) : ℂ) := by
          rw [dotProduct_add]; exact_mod_cast signVal_xor _ _
        have h2 : (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ) =
            (signVal (b ⬝ᵥ y) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ) := by
          exact_mod_cast signVal_xor _ _
        rw [h1, h2]; ring
      rw [div_eq_mul_inv, div_eq_mul_inv, pow_add]
      calc star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
              (bitsToNat u : ℂ) / ((2 ^ 4 : ℕ) : ℂ))) *
            ((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹ *
            (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ (y + a)) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
              (bitsToNat (u + c) : ℂ) / ((2 ^ 4 : ℕ) : ℂ)) *
              ((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹) *
            (Complex.I ^ bitOverlapCount c d * (signVal (d ⬝ᵥ u) : ℂ))
          = (((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ 4) : ℝ) : ℂ)⁻¹) *
            (Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d) *
            ((signVal (b ⬝ᵥ (y + a)) : ℂ) * (signVal (d ⬝ᵥ u) : ℂ)) *
            (star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) *
              (bitsToNat u : ℂ) / ((2 ^ 4 : ℕ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (bitsToNat (y + a) : ℂ) *
                (bitsToNat (u + c) : ℂ) / ((2 ^ 4 : ℕ) : ℂ))) := by ring
        _ = (16 : ℂ)⁻¹ * (Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d) *
            ((signVal (b ⬝ᵥ a) : ℂ) * (signVal (b ⬝ᵥ y + d ⬝ᵥ u) : ℂ)) *
            omega16 ^ qft4Phase (bitsToNat a) (bitsToNat c) (bitsToNat u) (bitsToNat y) := by
            rw [hinv16, hya, hphase u y]
        _ = _ := by ring
    simp_rw [hterm_u, ← Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv e4 _ _ fun u => ?_
    refine Fintype.sum_equiv e4 _ _ fun y => ?_
    simp [e4, natToBits_bitsToNat]
  rw [htr_eq, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal,
    mul_one]
  ring

private theorem qft4_collapse_16_to_8 (a c : Fin 16) :
    (∑ b : Fin 16, ∑ d : Fin 16,
      ‖∑ u : Fin 16, ∑ y : Fin 16,
        omega16 ^ qft4Phase a.1 c.1 u.1 y.1 *
          (signVal (natBits4 b.1 ⬝ᵥ natBits4 y.1 + natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ)‖ ^ 4) =
    (256 : ℝ) * qft4ACVal a c := by
  simp only [qft4ACVal]
  have hxor8 : ∀ (x0 : Fin 8) (t : Fin 16),
      ((x0.1 + 8) ^^^ t.1) % 16 = ((x0.1 ^^^ t.1) + 8) % 16 := by decide
  have h8mod : ∀ (u t : Fin 16),
      (8 * ((u.1 ^^^ t.1) + 15 * u.1)) % 16 =
        (if t.1 % 2 == 1 then 8 else 0) % 16 := by decide
  have hdot_hi : ∀ (b : Fin 16) (x0 : Fin 8),
      (natBits4 b.1 ⬝ᵥ natBits4 (x0.1 + 8)) =
        ((natBits4 b.1 ⬝ᵥ natBits4 x0.1) ^^ natBits4 b.1 3) := by decide
  have hdot_lo : ∀ (b : Fin 16) (x0 : Fin 8),
      (natBits4 b.1 ⬝ᵥ natBits4 x0.1) = (natBits3 (b.1 % 8) ⬝ᵥ natBits3 x0.1) := by decide
  have hbit3 : ∀ (b0 : Fin 8) (sb : Bool),
      natBits4 (b0.1 + if sb then 8 else 0) 3 = sb := by decide
  have hmod8 : ∀ (b0 : Fin 8) (sb : Bool),
      (b0.1 + if sb then 8 else 0) % 8 = b0.1 := by decide
  have hph_y : ∀ (u : Fin 16) (y0 : Fin 8),
      omega16 ^ qft4Phase a.1 c.1 u.1 (y0.1 + 8) =
        (signVal (c.1 % 2 == 1) : ℂ) * omega16 ^ qft4Phase a.1 c.1 u.1 y0.1 := by
    intro u y0
    have hph_eq : qft4Phase a.1 c.1 u.1 (y0.1 + 8) =
        (qft4Phase a.1 c.1 u.1 y0.1 + if c.1 % 2 == 1 then 8 else 0) % 16 := by
      simp only [qft4Phase]
      have hmul : ((u.1 ^^^ c.1) * ((y0.1 + 8) ^^^ a.1)) % 16 =
          ((u.1 ^^^ c.1) * ((y0.1 ^^^ a.1) + 8)) % 16 := by
        rw [Nat.mul_mod, hxor8 y0 a, ← Nat.mul_mod]
      rw [Nat.add_mod, hmul, ← Nat.add_mod]
      have hlin : (u.1 ^^^ c.1) * ((y0.1 ^^^ a.1) + 8) + 15 * u.1 * (y0.1 + 8) =
          ((u.1 ^^^ c.1) * (y0.1 ^^^ a.1) + 15 * u.1 * y0.1) +
            8 * ((u.1 ^^^ c.1) + 15 * u.1) := by ring
      rw [hlin, Nat.add_mod, h8mod u c]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hph_eq, omega16_pow_mod, pow_add]
    cases hc : (c.1 % 2 == 1) <;> simp [omega16_pow_eight, mul_comm]
  have hph_u : ∀ (u0 : Fin 8) (y0 : Fin 8),
      omega16 ^ qft4Phase a.1 c.1 (u0.1 + 8) y0.1 =
        (signVal (a.1 % 2 == 1) : ℂ) * omega16 ^ qft4Phase a.1 c.1 u0.1 y0.1 := by
    intro u0 y0
    have hph_eq : qft4Phase a.1 c.1 (u0.1 + 8) y0.1 =
        (qft4Phase a.1 c.1 u0.1 y0.1 + if a.1 % 2 == 1 then 8 else 0) % 16 := by
      simp only [qft4Phase]
      have hmul : (((u0.1 + 8) ^^^ c.1) * (y0.1 ^^^ a.1)) % 16 =
          (((u0.1 ^^^ c.1) + 8) * (y0.1 ^^^ a.1)) % 16 := by
        rw [Nat.mul_mod, hxor8 u0 c, ← Nat.mul_mod]
      rw [Nat.add_mod, hmul, ← Nat.add_mod]
      have hlin : ((u0.1 ^^^ c.1) + 8) * (y0.1 ^^^ a.1) + 15 * (u0.1 + 8) * y0.1 =
          ((u0.1 ^^^ c.1) * (y0.1 ^^^ a.1) + 15 * u0.1 * y0.1) +
            8 * ((y0.1 ^^^ a.1) + 15 * y0.1) := by ring
      rw [hlin, Nat.add_mod, h8mod ⟨y0.1, by omega⟩ a]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hph_eq, omega16_pow_mod, pow_add]
    cases ha : (a.1 % 2 == 1) <;> simp [omega16_pow_eight, mul_comm]
  have hS_factor : ∀ b d : Fin 16,
      (∑ u : Fin 16, ∑ y : Fin 16,
        omega16 ^ qft4Phase a.1 c.1 u.1 y.1 *
          (signVal (natBits4 b.1 ⬝ᵥ natBits4 y.1 + natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ)) =
      (1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal (natBits4 b.1 3) : ℂ)) *
        (1 + (signVal (a.1 % 2 == 1) : ℂ) * (signVal (natBits4 d.1 3) : ℂ)) *
        evalZ16 (((qft4Grid a.1 c.1).wht2D.get ⟨b.1 % 8, Nat.mod_lt _ (by norm_num)⟩).get
          ⟨d.1 % 8, Nat.mod_lt _ (by norm_num)⟩) := by
    intro b d
    have hy_pair : ∀ u : Fin 16,
        (∑ y : Fin 16,
          omega16 ^ qft4Phase a.1 c.1 u.1 y.1 *
            (signVal (natBits4 b.1 ⬝ᵥ natBits4 y.1 + natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ)) =
        (1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal (natBits4 b.1 3) : ℂ)) *
          ∑ y0 : Fin 8,
            omega16 ^ qft4Phase a.1 c.1 u.1 y0.1 *
              (signVal (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
                natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ) := by
      intro u
      rw [← Fintype.sum_equiv fin16Split.symm (fun p : Fin 8 × Bool =>
          omega16 ^ qft4Phase a.1 c.1 u.1 (p.1.1 + if p.2 then 8 else 0) *
            (signVal (natBits4 b.1 ⬝ᵥ natBits4 (p.1.1 + if p.2 then 8 else 0) +
              natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ)) _
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y0 _ => ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [hph_y u y0, hdot_hi b y0, hdot_lo b y0]
      have hs : (signVal ((natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 ^^ natBits4 b.1 3) +
          natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ) =
          (signVal (natBits4 b.1 3) : ℂ) *
            (signVal (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
              natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ) := by
        have hb1 : ((natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 ^^ natBits4 b.1 3) +
            natBits4 d.1 ⬝ᵥ natBits4 u.1) =
            (natBits4 b.1 3 + (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
              natBits4 d.1 ⬝ᵥ natBits4 u.1)) := by
          cases (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1) <;>
            cases (natBits4 b.1 3) <;> cases (natBits4 d.1 ⬝ᵥ natBits4 u.1) <;> rfl
        rw [hb1]; exact_mod_cast signVal_xor _ _
      rw [hs]; ring
    simp_rw [hy_pair, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    rw [← Fintype.sum_equiv fin16Split.symm (fun p : Fin 8 × Bool =>
        ∑ y0 : Fin 8,
          omega16 ^ qft4Phase a.1 c.1 (p.1.1 + if p.2 then 8 else 0) y0.1 *
            (signVal (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
              natBits4 d.1 ⬝ᵥ natBits4 (p.1.1 + if p.2 then 8 else 0)) : ℂ)) _
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, evalZ16_wht2D_get, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    have hget : ((qft4Grid a.1 c.1).get u0).get y0 =
        ZOmega16.wpow (qft4Phase a.1 c.1 u0.1 y0.1) := by
      fin_cases u0 <;> fin_cases y0 <;> rfl
    rw [hget, evalZ16_wpow, hph_u u0 y0, hdot_hi d u0, hdot_lo d u0]
    have hs : (signVal (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
        (natBits3 (d.1 % 8) ⬝ᵥ natBits3 u0.1 ^^ natBits4 d.1 3)) : ℂ) =
        (signVal (natBits4 d.1 3) : ℂ) *
          (signVal (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
            natBits3 (d.1 % 8) ⬝ᵥ natBits3 u0.1) : ℂ) := by
      have hb2 : (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
          (natBits3 (d.1 % 8) ⬝ᵥ natBits3 u0.1 ^^ natBits4 d.1 3)) =
          (natBits4 d.1 3 + (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1 +
            natBits3 (d.1 % 8) ⬝ᵥ natBits3 u0.1)) := by
        cases (natBits3 (b.1 % 8) ⬝ᵥ natBits3 y0.1) <;>
          cases (natBits3 (d.1 % 8) ⬝ᵥ natBits3 u0.1) <;> cases (natBits4 d.1 3) <;> rfl
      rw [hb2]; exact_mod_cast signVal_xor _ _
    rw [hs]; ring
  simp_rw [hS_factor]
  rw [← Fintype.sum_equiv fin16Split.symm (fun pb : Fin 8 × Bool =>
      ∑ d : Fin 16,
        ‖(1 + (signVal (c.1 % 2 == 1) : ℂ) *
            (signVal (natBits4 (pb.1.1 + if pb.2 then 8 else 0) 3) : ℂ)) *
          (1 + (signVal (a.1 % 2 == 1) : ℂ) * (signVal (natBits4 d.1 3) : ℂ)) *
          evalZ16 (((qft4Grid a.1 c.1).wht2D.get
            ⟨(pb.1.1 + if pb.2 then 8 else 0) % 8, Nat.mod_lt _ (by norm_num)⟩).get
            ⟨d.1 % 8, Nat.mod_lt _ (by norm_num)⟩)‖ ^ 4) _
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  simp_rw [hbit3, hmod8]
  rw [Fintype.sum_bool]
  have hsum_d : ∀ sb : Bool,
      (∑ d : Fin 16,
        ‖(1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal sb : ℂ)) *
          (1 + (signVal (a.1 % 2 == 1) : ℂ) * (signVal (natBits4 d.1 3) : ℂ)) *
          evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get
            ⟨d.1 % 8, Nat.mod_lt _ (by norm_num)⟩)‖ ^ 4) =
      ‖(1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal sb : ℂ))‖ ^ 4 * 16 *
        ∑ d0 : Fin 8, ‖evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get d0)‖ ^ 4 := by
    intro sb
    rw [← Fintype.sum_equiv fin16Split.symm (fun pd : Fin 8 × Bool =>
        ‖(1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal sb : ℂ)) *
          (1 + (signVal (a.1 % 2 == 1) : ℂ) *
            (signVal (natBits4 (pd.1.1 + if pd.2 then 8 else 0) 3) : ℂ)) *
          evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get
            ⟨(pd.1.1 + if pd.2 then 8 else 0) % 8, Nat.mod_lt _ (by norm_num)⟩)‖ ^ 4) _
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    simp_rw [hbit3, hmod8, norm_mul, mul_pow]
    rw [Fintype.sum_bool]
    have ha_pair : ‖1 + (signVal (a.1 % 2 == 1) : ℂ) * (signVal true : ℂ)‖ ^ 4 +
        ‖1 + (signVal (a.1 % 2 == 1) : ℂ) * (signVal false : ℂ)‖ ^ 4 = 16 := by
      cases (a.1 % 2 == 1) <;> simp [signVal] <;> norm_num
    simp only [Fin.eta]
    linear_combination
      (‖1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal sb : ℂ)‖ ^ 4 *
        ‖evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get d0)‖ ^ 4) * ha_pair
  rw [hsum_d true, hsum_d false]
  have hc_pair : ‖1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal true : ℂ)‖ ^ 4 +
      ‖1 + (signVal (c.1 % 2 == 1) : ℂ) * (signVal false : ℂ)‖ ^ 4 = 16 := by
    cases (c.1 % 2 == 1) <;> simp [signVal] <;> norm_num
  linear_combination
    (16 * ∑ d0 : Fin 8, ‖evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get d0)‖ ^ 4) * hc_pair

private theorem qft4_acVal_symm (a c : Fin 16) : qft4ACVal c a = qft4ACVal a c := by
  simp only [qft4ACVal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun d0 _ => ?_
  rw [evalZ16_wht2D_get, evalZ16_wht2D_get, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  have hget1 : ((qft4Grid c.1 a.1).get y).get u =
      ZOmega16.wpow (qft4Phase c.1 a.1 y.1 u.1) := by fin_cases y <;> fin_cases u <;> rfl
  have hget2 : ((qft4Grid a.1 c.1).get u).get y =
      ZOmega16.wpow (qft4Phase a.1 c.1 u.1 y.1) := by fin_cases u <;> fin_cases y <;> rfl
  rw [hget1, hget2, evalZ16_wpow, evalZ16_wpow]
  have hph : qft4Phase c.1 a.1 y.1 u.1 = qft4Phase a.1 c.1 u.1 y.1 := by
    simp only [qft4Phase]; ring_nf
  rw [hph, add_comm (natBits3 d0.1 ⬝ᵥ natBits3 u.1)]

private theorem qft4_acVal_per_a (a : Fin 8) (c : Fin 16) :
    qft4ACVal ⟨a.1 + 8, by omega⟩ c = qft4ACVal ⟨a.1, by omega⟩ c := by
  simp only [qft4ACVal]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  let eFlip : Fin 8 ≃ Fin 8 :=
    { toFun := xor1Fin8_16
      invFun := xor1Fin8_16
      left_inv := by decide
      right_inv := by decide }
  refine Fintype.sum_equiv eFlip _ _ fun d0 => ?_
  have hval : ‖evalZ16 (((qft4Grid (a.1 + 8) c.1).wht2D.get b0).get d0)‖ =
      ‖evalZ16 (((qft4Grid a.1 c.1).wht2D.get b0).get (eFlip d0))‖ := by
    rw [evalZ16_wht2D_get, evalZ16_wht2D_get]
    have hfactor : ∀ u y : Fin 8,
        evalZ16 (((qft4Grid (a.1 + 8) c.1).get u).get y) *
          (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 + natBits3 d0.1 ⬝ᵥ natBits3 u.1) : ℂ) =
        (signVal (c.1 % 2 == 1) : ℂ) *
          (evalZ16 (((qft4Grid a.1 c.1).get u).get y) *
            (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 (eFlip d0).1 ⬝ᵥ natBits3 u.1) : ℂ)) := by
      intro u y
      have hget1 : ((qft4Grid (a.1 + 8) c.1).get u).get y =
          ZOmega16.wpow (qft4Phase (a.1 + 8) c.1 u.1 y.1) := by
        fin_cases u <;> fin_cases y <;> rfl
      have hget2 : ((qft4Grid a.1 c.1).get u).get y =
          ZOmega16.wpow (qft4Phase a.1 c.1 u.1 y.1) := by
        fin_cases u <;> fin_cases y <;> rfl
      rw [hget1, hget2, evalZ16_wpow, evalZ16_wpow]
      have hph : qft4Phase (a.1 + 8) c.1 u.1 y.1 =
          (qft4Phase a.1 c.1 u.1 y.1 + if (u.1 ^^^ c.1) % 2 == 1 then 8 else 0) % 16 := by
        have hy8 : ∀ (a' y' : Fin 8),
            (y'.1 ^^^ (a'.1 + 8)) % 16 = ((y'.1 ^^^ a'.1) + 8) % 16 := by decide
        simp only [qft4Phase]
        have hmul : ((u.1 ^^^ c.1) * (y.1 ^^^ (a.1 + 8))) % 16 =
            ((u.1 ^^^ c.1) * ((y.1 ^^^ a.1) + 8)) % 16 := by
          rw [Nat.mul_mod, hy8 a y, ← Nat.mul_mod]
        rw [Nat.add_mod, hmul, ← Nat.add_mod]
        have h8 : (u.1 ^^^ c.1) * ((y.1 ^^^ a.1) + 8) + 15 * u.1 * y.1 =
            ((u.1 ^^^ c.1) * (y.1 ^^^ a.1) + 15 * u.1 * y.1) + 8 * (u.1 ^^^ c.1) := by ring
        rw [h8, Nat.add_mod]
        have h8m : (8 * (u.1 ^^^ c.1)) % 16 =
            (if (u.1 ^^^ c.1) % 2 == 1 then 8 else 0) % 16 := by
          cases hpar : ((u.1 ^^^ c.1) % 2 == 1)
          · simp only [beq_eq_false_iff_ne] at hpar; simp; omega
          · simp only [beq_iff_eq] at hpar; simp; omega
        rw [h8m]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have hpow : omega16 ^ qft4Phase (a.1 + 8) c.1 u.1 y.1 =
          (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) * omega16 ^ qft4Phase a.1 c.1 u.1 y.1 := by
        rw [hph, omega16_pow_mod, pow_add]
        cases ((u.1 ^^^ c.1) % 2 == 1) <;> simp [omega16_pow_eight, mul_comm]
      have hsign : (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) *
          (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 + natBits3 d0.1 ⬝ᵥ natBits3 u.1) : ℂ) =
          (signVal (c.1 % 2 == 1) : ℂ) *
            (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 (eFlip d0).1 ⬝ᵥ natBits3 u.1) : ℂ) := by
        have hpar_xor : ∀ (u' : Fin 8) (c' : Fin 16),
            ((u'.1 ^^^ c'.1) % 2 == 1) = ((u'.1 % 2 == 1) ^^ (c'.1 % 2 == 1)) := by decide
        have hdot_flip : ∀ (d' u' : Fin 8),
            ((natBits3 d'.1 ⬝ᵥ natBits3 u'.1) ^^ (u'.1 % 2 == 1)) =
              (natBits3 (xor1Fin8_16 d').1 ⬝ᵥ natBits3 u'.1) := by decide
        have hbool : (((u.1 ^^^ c.1) % 2 == 1) +
            (natBits3 b0.1 ⬝ᵥ natBits3 y.1 + natBits3 d0.1 ⬝ᵥ natBits3 u.1)) =
            ((c.1 % 2 == 1) + (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 (eFlip d0).1 ⬝ᵥ natBits3 u.1)) := by
          change (((u.1 ^^^ c.1) % 2 == 1) ^^
              ((natBits3 b0.1 ⬝ᵥ natBits3 y.1) ^^ (natBits3 d0.1 ⬝ᵥ natBits3 u.1))) =
            ((c.1 % 2 == 1) ^^
              ((natBits3 b0.1 ⬝ᵥ natBits3 y.1) ^^
                (natBits3 (xor1Fin8_16 d0).1 ⬝ᵥ natBits3 u.1)))
          rw [hpar_xor u c, ← hdot_flip d0 u]
          cases (u.1 % 2 == 1) <;> cases (c.1 % 2 == 1) <;>
            cases (natBits3 b0.1 ⬝ᵥ natBits3 y.1) <;>
            cases (natBits3 d0.1 ⬝ᵥ natBits3 u.1) <;> rfl
        have h1 : (signVal ((u.1 ^^^ c.1) % 2 == 1) : ℂ) *
            (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 d0.1 ⬝ᵥ natBits3 u.1) : ℂ) =
            (signVal (((u.1 ^^^ c.1) % 2 == 1) +
              (natBits3 b0.1 ⬝ᵥ natBits3 y.1 + natBits3 d0.1 ⬝ᵥ natBits3 u.1)) : ℂ) := by
          exact_mod_cast (signVal_xor _ _).symm
        have h2 : (signVal (c.1 % 2 == 1) : ℂ) *
            (signVal (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 (eFlip d0).1 ⬝ᵥ natBits3 u.1) : ℂ) =
            (signVal ((c.1 % 2 == 1) + (natBits3 b0.1 ⬝ᵥ natBits3 y.1 +
              natBits3 (eFlip d0).1 ⬝ᵥ natBits3 u.1)) : ℂ) := by
          exact_mod_cast (signVal_xor _ _).symm
        rw [h1, h2, hbool]
      rw [hpow]
      linear_combination omega16 ^ qft4Phase a.1 c.1 u.1 y.1 * hsign
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]
  rw [hval]

private theorem qft4_acVal_per_c (a : Fin 16) (c : Fin 8) :
    qft4ACVal a ⟨c.1 + 8, by omega⟩ = qft4ACVal a ⟨c.1, by omega⟩ := by
  rw [← qft4_acVal_symm a ⟨c.1 + 8, by omega⟩, qft4_acVal_per_a c a,
    qft4_acVal_symm a ⟨c.1, by omega⟩]

/-- Exact 2nd Pauli moment of the Choi state of `QFT_4`:
`R_2(|Φ_{QFT_4}⟩) = (920 + 117 * √2) / 8192`. -/
theorem pauliMoment_two_choi_qft4 :
    pauliMoment 2 (choiState (qftGate 4)) = (920 + 117 * Real.sqrt 2) / 8192 := by
  rw [pauliMoment_two_eq]
  let ePair : (Fin (4 + 4) → Bool) ≃ (Fin 16 × Fin 16) :=
    (Fin.appendEquiv 4 4).symm.trans
      (Equiv.prodCongr
        { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
          invFun := fun k => natToBits 4 k.1
          left_inv := natToBits_bitsToNat
          right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) }
        { toFun := fun x => ⟨bitsToNat x, bitsToNat_lt x⟩
          invFun := fun k => natToBits 4 k.1
          left_inv := natToBits_bitsToNat
          right_inv := fun k => Fin.ext (bitsToNat_natToBits k.2) })
  have hsum_eq : (∑ a : Fin (4 + 4) → Bool, ∑ b : Fin (4 + 4) → Bool,
      pauliExpect (choiState (qftGate 4)) a b ^ 4) =
      (256 ^ 4 : ℝ)⁻¹ * (256 : ℝ) * ∑ a : Fin 16, ∑ c : Fin 16, qft4ACVal a c := by
    rw [Fintype.sum_equiv ePair _ (fun p : Fin 16 × Fin 16 =>
        ∑ q : Fin 16 × Fin 16,
          pauliExpect (choiState (qftGate 4))
            (Fin.append (natToBits 4 p.1.1) (natToBits 4 p.2.1))
            (Fin.append (natToBits 4 q.1.1) (natToBits 4 q.2.1)) ^ 4)
      fun a => Fintype.sum_equiv ePair _ _ fun b => by
        have ha : a = Fin.append (natToBits 4 (ePair a).1.1) (natToBits 4 (ePair a).2.1) := by
          have h1 : (ePair a).1.1 = bitsToNat (fstBits a) := rfl
          have h2 : (ePair a).2.1 = bitsToNat (sndBits a) := rfl
          rw [h1, h2, natToBits_bitsToNat, natToBits_bitsToNat]
          exact (append_fstBits_sndBits a).symm
        have hb : b = Fin.append (natToBits 4 (ePair b).1.1) (natToBits 4 (ePair b).2.1) := by
          have h1 : (ePair b).1.1 = bitsToNat (fstBits b) := rfl
          have h2 : (ePair b).2.1 = bitsToNat (sndBits b) := rfl
          rw [h1, h2, natToBits_bitsToNat, natToBits_bitsToNat]
          exact (append_fstBits_sndBits b).symm
        conv_lhs => rw [ha, hb]]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hinner : (∑ b : Fin 16, ∑ d : Fin 16,
        pauliExpect (choiState (qftGate 4))
          (Fin.append (natToBits 4 a.1) (natToBits 4 c.1))
          (Fin.append (natToBits 4 b.1) (natToBits 4 d.1)) ^ 4) =
        (256 ^ 4 : ℝ)⁻¹ * ∑ b : Fin 16, ∑ d : Fin 16,
          ‖∑ u : Fin 16, ∑ y : Fin 16,
            omega16 ^ qft4Phase a.1 c.1 u.1 y.1 *
              (signVal (natBits4 b.1 ⬝ᵥ natBits4 y.1 +
                natBits4 d.1 ⬝ᵥ natBits4 u.1) : ℂ)‖ ^ 4 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      have habs4 : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x => by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
      rw [habs4, qft4_pauliExpect_norm, bitsToNat_natToBits a.2, bitsToNat_natToBits c.2,
        natToBits_four_eq, natToBits_four_eq, mul_pow, inv_pow]
      congr 3
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
      rw [natToBits_four_eq, natToBits_four_eq]
    rw [hinner, qft4_collapse_16_to_8 a c, mul_assoc]
  let f8 : Fin 8 → Fin 8 → ℝ := fun a c => qft4ACVal ⟨a.1, by omega⟩ ⟨c.1, by omega⟩
  have hsplit16 : ∀ g : Fin 16 → ℝ,
      (∑ k : Fin 16, g k) =
        ∑ k : Fin 8, (g ⟨k.1, by omega⟩ + g ⟨k.1 + 8, by omega⟩) := by
    intro g
    rw [← Fintype.sum_equiv fin16Split.symm (fun p : Fin 8 × Bool =>
        g ⟨p.1.1 + if p.2 then 8 else 0, by cases p.2 <;> simp <;> omega⟩) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    exact add_comm _ _
  have hsum16_eq : (∑ a : Fin 16, ∑ c : Fin 16, qft4ACVal a c) =
      4 * ∑ a : Fin 8, ∑ c : Fin 8, f8 a c := by
    rw [hsplit16]
    simp_rw [qft4_acVal_per_a, ← two_mul, ← Finset.mul_sum]
    have hc_sum : ∀ a : Fin 8,
        (∑ c : Fin 16, qft4ACVal ⟨a.1, by omega⟩ c) = 2 * ∑ c : Fin 8, f8 a c := by
      intro a
      rw [hsplit16]
      simp_rw [qft4_acVal_per_c, ← two_mul, ← Finset.mul_sum]
      rfl
    simp_rw [hc_sum, ← Finset.mul_sum]
    ring
  have hf8_sym : ∀ a c : Fin 8, f8 c a = f8 a c := fun a c =>
    qft4_acVal_symm ⟨a.1, by omega⟩ ⟨c.1, by omega⟩
  have hf8_eval : ∀ a c : Fin 8, 8 * f8 a c = evalCos16 (qft4Block a.1 c.1) := fun a c =>
    sum_eightNorm4_vec8_2D (qft4Grid a.1 c.1).wht2D
  have htri : 8 * (∑ a : Fin 8, ∑ c : Fin 8, f8 a c) =
      evalCos16 qft4TriRow0 + evalCos16 qft4TriRow1 + evalCos16 qft4TriRow2 +
        evalCos16 qft4TriRow3 + evalCos16 qft4TriRow4 + evalCos16 qft4TriRow5 +
        evalCos16 qft4TriRow6 + evalCos16 qft4TriRow7 := by
    have hfold_f8 : (∑ a : Fin 8, ∑ c : Fin 8, f8 a c) =
        (f8 0 0 + 2 * (f8 0 1 + (f8 0 2 + (f8 0 3 + (f8 0 4 + (f8 0 5 + (f8 0 6 + f8 0 7))))))) +
        (f8 1 1 + 2 * (f8 1 2 + (f8 1 3 + (f8 1 4 + (f8 1 5 + (f8 1 6 + f8 1 7)))))) +
        (f8 2 2 + 2 * (f8 2 3 + (f8 2 4 + (f8 2 5 + (f8 2 6 + f8 2 7))))) +
        (f8 3 3 + 2 * (f8 3 4 + (f8 3 5 + (f8 3 6 + f8 3 7)))) +
        (f8 4 4 + 2 * (f8 4 5 + (f8 4 6 + f8 4 7))) +
        (f8 5 5 + 2 * (f8 5 6 + f8 5 7)) +
        (f8 6 6 + 2 * f8 6 7) +
        f8 7 7 := by
      have h8sum : ∀ g : Fin 8 → ℝ,
          ∑ i : Fin 8, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := fun g => by
        simp [Fin.sum_univ_eight]
      simp_rw [h8sum]
      have h10 := hf8_sym 0 1; have h20 := hf8_sym 0 2; have h30 := hf8_sym 0 3
      have h40 := hf8_sym 0 4; have h50 := hf8_sym 0 5; have h60 := hf8_sym 0 6
      have h70 := hf8_sym 0 7; have h21 := hf8_sym 1 2; have h31 := hf8_sym 1 3
      have h41 := hf8_sym 1 4; have h51 := hf8_sym 1 5; have h61 := hf8_sym 1 6
      have h71 := hf8_sym 1 7; have h32 := hf8_sym 2 3; have h42 := hf8_sym 2 4
      have h52 := hf8_sym 2 5; have h62 := hf8_sym 2 6; have h72 := hf8_sym 2 7
      have h43 := hf8_sym 3 4; have h53 := hf8_sym 3 5; have h63 := hf8_sym 3 6
      have h73 := hf8_sym 3 7; have h54 := hf8_sym 4 5; have h64 := hf8_sym 4 6
      have h74 := hf8_sym 4 7; have h65 := hf8_sym 5 6; have h75 := hf8_sym 5 7
      have h76 := hf8_sym 6 7
      linarith
    rw [hfold_f8]
    simp only [qft4TriRow0, qft4TriRow1, qft4TriRow2, qft4TriRow3,
      qft4TriRow4, qft4TriRow5, qft4TriRow6, qft4TriRow7,
      evalCos16_add, evalCos16_smul2, mul_add, mul_left_comm (8 : ℝ) (2 : ℝ), hf8_eval]
    rfl
  rw [qft4TriRow0_eq, qft4TriRow1_eq, qft4TriRow2_eq, qft4TriRow3_eq,
    qft4TriRow4_eq, qft4TriRow5_eq, qft4TriRow6_eq, qft4TriRow7_eq] at htri
  simp only [evalCos16, Real.cos_pi_div_four] at htri
  rw [hsum_eq, hsum16_eq]
  norm_num at htri ⊢
  linarith

/-- Exact 2-stabilizer Rényi entropy of the Choi state of `QFT_4`:
`M_2(|Φ_{QFT_4}⟩) = 13 - log_2 (920 + 117 √2)`. -/
theorem stabilizerRenyiEntropy_two_choi_qft4 :
    stabilizerRenyiEntropy 2 (choiState (qftGate 4)) =
      13 - Real.logb 2 (920 + 117 * Real.sqrt 2) := by
  rw [stabilizerRenyiEntropy_two_eq, pauliMoment_two_choi_qft4]
  have hnum_pos : (0 : ℝ) < 920 + 117 * Real.sqrt 2 := by positivity
  rw [Real.logb_div (ne_of_gt hnum_pos) (by norm_num : (8192 : ℝ) ≠ 0),
    show (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Concrete `T`-count lower bound for the 4-qubit Quantum Fourier Transform (`main.tex:636`):
`t(QFT_4) ≥ 8`, strictly improving on the unitary stabilizer nullity bound `6`. -/
theorem tCount_qft4_ge_eight : (8 : ℕ∞) ≤ tCount (qftGate 4) := by
  have hden_pos : 0 < 2 - Real.logb 2 3 := two_sub_logb_two_three_pos
  have hgt7 : (7 : ℝ) <
      stabilizerRenyiEntropy 2 (choiState (qftGate 4)) / (2 - Real.logb 2 3) := by
    rw [stabilizerRenyiEntropy_two_choi_qft4, lt_div_iff₀ hden_pos]
    have hlog7 : 7 * Real.logb 2 3 = Real.logb 2 (3 ^ (7 : ℕ)) := by
      rw [Real.logb_pow]; push_cast; ring
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
    have hnum_pos : (0 : ℝ) < 920 + 117 * Real.sqrt 2 := by positivity
    have hlog_prod : 1 + Real.logb 2 (920 + 117 * Real.sqrt 2) =
        Real.logb 2 (2 * (920 + 117 * Real.sqrt 2)) := by
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnum_pos), hlog2]
    have hsqrt2 : 234 * Real.sqrt 2 < 347 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]
    have hcmp : Real.logb 2 (2 * (920 + 117 * Real.sqrt 2)) < Real.logb 2 (3 ^ (7 : ℕ)) := by
      refine Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) ?_
      norm_num
      linarith
    linarith
  rw [le_tCount_iff]
  intro k hk
  have hbd := le_trans (cor_M2U_Tlowerbound_of_decomp hk).1 (cor_M2U_Tlowerbound_of_decomp hk).2
  have h7lt : (7 : ℝ) < (k : ℝ) := lt_of_lt_of_le hgt7 hbd
  have hk8 : 8 ≤ k := by
    have : 7 < k := by exact_mod_cast h7lt
    omega
  exact_mod_cast hk8

end Papers.arxiv_2409_06659
