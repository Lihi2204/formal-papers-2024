module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.TwoQubitSQiSW
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Synthesis of the Toffoli Gate with 8 `SQiSW` Gates (`main.tex:1339-1434`)

Proves Theorem 4 (`main.tex:167-169, 1396-1433`): the 3-qubit Toffoli gate `Gate.toffoli` can be
exactly synthesized using `8` `SQiSW` gates and `20` single-qubit `Ry`/`Pz` gates, matching the
28-gate circuit of Fig. 5 (`main.tex:1354-1394`) with parameter
`x = Real.arcsin (1 - Real.sqrt 2)`, `θ₁ = x`, `θ₂ = x + π/2`, `θ₃ = x + π`. Also proves that
substituting `R_z(θ)` (`gateRz`) literally into Fig. 5 (`toffoliFig5RzCircuit`) yields
`exp(i π / 8) • Gate.toffoli` (`toffoliFig5RzCircuit_matrix`), differing from `Gate.toffoli` by
a global phase (`toffoliFig5RzCircuit_matrix_ne_toffoli`).

## Main definitions

- `toffoliFig5Angle`: the exact analytic angle `x = Real.arcsin (1 - Real.sqrt 2)`.
- `toffoliFig5Circuit`: the explicit 28-gate `Circuit 3` from Fig. 5 (`main.tex:1360-1387`) using
  `gatePz` (`P_z(θ) = e^{iθ/2} R_z(θ)`), yielding exact equality with `Gate.toffoli`.
- `toffoliFig5RzCircuit`: the literal 28-gate `Circuit 3` from Fig. 5 (`main.tex:1360-1387`)
  using `gateRz`.

## Main results

- `toffoliFig5Circuit_isSingleOrSQiSW`, `toffoliFig5Circuit_sqiswCount`,
  `toffoliFig5Circuit_matrix`: `toffoliFig5Circuit` uses `8` `SQiSW` gates and realizes
  `Gate.toffoli` exactly.
- `toffoliFig5RzCircuit_isSingleOrSQiSW`, `toffoliFig5RzCircuit_sqiswCount`,
  `toffoliFig5RzCircuit_matrix`, `toffoliFig5RzCircuit_matrix_ne_toffoli`:
  `toffoliFig5RzCircuit` uses `8` `SQiSW` gates and realizes `exp(i π / 8) • Gate.toffoli`.
- `theorem_4_toffoli_eight_sqisw`: `SynthesizableByExactSQiSW 3 8 Gate.toffoli`.
- `theorem_4_toffoli_at_most_eight_sqisw`: `SynthesizableBySQiSW 3 8 Gate.toffoli`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

/-! ### Exact Fig. 5 circuit definition (`main.tex:1354-1394`) -/

/-- Exact angle `x = arcsin(1 - √2)` of Fig. 5 (`main.tex:1427-1432`). -/
@[nolint defsWithUnderscore]
noncomputable def toffoliFig5Angle : ℝ := Real.arcsin (1 - Real.sqrt 2)

theorem toffoliFig5Angle_eq : toffoliFig5Angle = Real.arcsin (1 - Real.sqrt 2) := by rfl

private noncomputable def toffoliFig5Template (z : ℝ → Gate 1) : Circuit 3 :=
  let x := toffoliFig5Angle
  let w0 : Fin 1 ↪ Fin 3 := wire1 (0 : Fin 3)
  let w1 : Fin 1 ↪ Fin 3 := wire1 (1 : Fin 3)
  let w2 : Fin 1 ↪ Fin 3 := wire1 (2 : Fin 3)
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  [ ⟨1, gateRy (Real.pi / 2), w1⟩, ⟨1, z (Real.pi / 2), w2⟩,
    ⟨1, z (-(Real.pi / 2)), w1⟩, ⟨2, sqisw, w12⟩,
    ⟨1, gateRy (Real.pi / 2), w2⟩, ⟨1, z (Real.pi / 2), w2⟩,
    ⟨2, sqisw, w02⟩, ⟨2, sqisw, w02⟩,
    ⟨1, gateRy (Real.pi / 2), w0⟩, ⟨1, gateRy x, w2⟩,
    ⟨2, sqisw, w01⟩, ⟨1, gateRy (Real.pi / 4), w0⟩,
    ⟨1, gateRy (-(3 * Real.pi / 4)), w1⟩, ⟨1, z (Real.pi / 2), w0⟩,
    ⟨1, z (Real.pi / 2), w1⟩, ⟨2, sqisw, w12⟩,
    ⟨1, z (-Real.pi), w1⟩, ⟨1, gateRy (x + Real.pi / 2), w2⟩,
    ⟨2, sqisw, w12⟩, ⟨1, gateRy (Real.pi / 2), w1⟩,
    ⟨1, gateRy (x + Real.pi), w2⟩, ⟨1, z (-Real.pi), w2⟩,
    ⟨2, sqisw, w02⟩, ⟨2, sqisw, w02⟩,
    ⟨1, gateRy Real.pi, w0⟩, ⟨1, gateRy (-(Real.pi / 4)), w2⟩,
    ⟨1, z (-(Real.pi / 4)), w0⟩, ⟨1, z (Real.pi / 2), w2⟩ ]

private lemma toffoliFig5Template_isSingleOrSQiSW (z : ℝ → Gate 1) :
    IsSingleOrSQiSW (toffoliFig5Template z) := by
  rw [isSingleOrSQiSW_iff]
  intro g hg
  simp only [toffoliFig5Template, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩

private lemma toffoliFig5Template_sqiswCount (z : ℝ → Gate 1) :
    sqiswCount (toffoliFig5Template z) = 8 := by
  simp only [toffoliFig5Template, sqiswCount_cons, sqiswCount_nil, ↓reduceIte, Nat.reduceEqDiff]

/-- Explicit 28-gate 3-qubit circuit from Fig. 5 (`main.tex:1360-1387`) synthesizing the Toffoli
gate with exactly `8` `SQiSW` gates and `20` single-qubit gates (`Ry` and phase `Pz`). -/
@[nolint defsWithUnderscore]
noncomputable def toffoliFig5Circuit : Circuit 3 := toffoliFig5Template gatePz

/-- Every gate in `toffoliFig5Circuit` is a single-qubit gate or `SQiSW`. -/
theorem toffoliFig5Circuit_isSingleOrSQiSW : IsSingleOrSQiSW toffoliFig5Circuit :=
  toffoliFig5Template_isSingleOrSQiSW gatePz

/-- `toffoliFig5Circuit` contains exactly `8` `SQiSW` gates. -/
theorem toffoliFig5Circuit_sqiswCount : sqiswCount toffoliFig5Circuit = 8 :=
  toffoliFig5Template_sqiswCount gatePz

/-- Literal 28-gate 3-qubit circuit from Fig. 5 (`main.tex:1360-1387`) using `R_z(θ)` (`gateRz`)
literally as drawn; realizes `Gate.toffoli` up to the global phase `exp(i π / 8)`. -/
@[nolint defsWithUnderscore]
noncomputable def toffoliFig5RzCircuit : Circuit 3 := toffoliFig5Template gateRz

/-- Every gate in `toffoliFig5RzCircuit` is a single-qubit gate or `SQiSW`. -/
theorem toffoliFig5RzCircuit_isSingleOrSQiSW : IsSingleOrSQiSW toffoliFig5RzCircuit :=
  toffoliFig5Template_isSingleOrSQiSW gateRz

/-- `toffoliFig5RzCircuit` contains exactly `8` `SQiSW` gates. -/
theorem toffoliFig5RzCircuit_sqiswCount : sqiswCount toffoliFig5RzCircuit = 8 :=
  toffoliFig5Template_sqiswCount gateRz

/-! ### Exact integer ring `ℤ[I, α, q] / (I² + 1, q⁴ - 2, α² - 2 - q²)` for matrix verification -/

private structure Q4 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
deriving DecidableEq

private def Q4.zero : Q4 := ⟨0, 0, 0, 0⟩
private def Q4.ofInt (n : ℤ) : Q4 := ⟨n, 0, 0, 0⟩
private def Q4.add (x y : Q4) : Q4 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
private def Q4.neg (x : Q4) : Q4 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
private def Q4.mul (x y : Q4) : Q4 :=
  ⟨x.c0 * y.c0 + 2 * (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 + 2 * (x.c2 * y.c3 + x.c3 * y.c2),
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + 2 * (x.c3 * y.c3),
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩

private def Q4.sub (x y : Q4) : Q4 := x.add y.neg
private def Q4.mulQ (x : Q4) : Q4 := ⟨x.c3 + x.c3, x.c0, x.c1, x.c2⟩
private def Q4.mulQ2 (x : Q4) : Q4 := ⟨x.c2 + x.c2, x.c3 + x.c3, x.c0, x.c1⟩
private def Q4.mulAlphaSq (x : Q4) : Q4 :=
  ⟨x.c0 + x.c0 + (x.c2 + x.c2), x.c1 + x.c1 + (x.c3 + x.c3),
   x.c0 + (x.c2 + x.c2), x.c1 + (x.c3 + x.c3)⟩

private structure QA8 where
  a0 : Q4
  a1 : Q4
deriving DecidableEq

private def QA8.zero : QA8 := ⟨Q4.zero, Q4.zero⟩
private def QA8.ofQ4 (x : Q4) : QA8 := ⟨x, Q4.zero⟩
private def QA8.add (x y : QA8) : QA8 := ⟨x.a0.add y.a0, x.a1.add y.a1⟩
private def QA8.neg (x : QA8) : QA8 := ⟨x.a0.neg, x.a1.neg⟩
private def QA8.sub (x y : QA8) : QA8 := x.add y.neg
private def QA8.mulQ (x : QA8) : QA8 := ⟨x.a0.mulQ, x.a1.mulQ⟩
private def QA8.mulQ2 (x : QA8) : QA8 := ⟨x.a0.mulQ2, x.a1.mulQ2⟩
private def QA8.mulA (x : QA8) : QA8 := ⟨x.a1.mulAlphaSq, x.a0⟩
private def QA8.mulB2 (x : QA8) : QA8 := (x.mulQ2.sub x).mulA
private def QA8.mul (x y : QA8) : QA8 :=
  ⟨(x.a0.mul y.a0).add (x.a1.mul y.a1).mulAlphaSq,
   (x.a0.mul y.a1).add (x.a1.mul y.a0)⟩

private structure T16 where
  re : QA8
  im : QA8
deriving DecidableEq

private def T16.zero : T16 := ⟨QA8.zero, QA8.zero⟩
private def T16.ofInt (n : ℤ) : T16 := ⟨QA8.ofQ4 (Q4.ofInt n), QA8.zero⟩
private def T16.ofQA8 (x : QA8) : T16 := ⟨x, QA8.zero⟩
private def T16.add (x y : T16) : T16 := ⟨x.re.add y.re, x.im.add y.im⟩
private def T16.neg (x : T16) : T16 := ⟨x.re.neg, x.im.neg⟩
private def T16.sub (x y : T16) : T16 := x.add y.neg
private def T16.conj (x : T16) : T16 := ⟨x.re, x.im.neg⟩
private def T16.mul (x y : T16) : T16 :=
  ⟨(x.re.mul y.re).sub (x.im.mul y.im), (x.re.mul y.im).add (x.im.mul y.re)⟩
private def T16.mulI (x : T16) : T16 := ⟨x.im.neg, x.re⟩
private def T16.mul2 (x : T16) : T16 := x.add x
private def T16.mulQ (x : T16) : T16 := ⟨x.re.mulQ, x.im.mulQ⟩
private def T16.mulQ2 (x : T16) : T16 := ⟨x.re.mulQ2, x.im.mulQ2⟩
private def T16.mulA (x : T16) : T16 := ⟨x.re.mulA, x.im.mulA⟩
private def T16.mulB2 (x : T16) : T16 := ⟨x.re.mulB2, x.im.mulB2⟩
private def T16.mulC2 (x : T16) : T16 := x.mulB2.add x.mulQ
private def T16.mulS2 (x : T16) : T16 := x.mulB2.sub x.mulQ

private noncomputable def T16.qVal : ℝ := Real.sqrt (Real.sqrt 2)
private noncomputable def T16.alphaVal : ℝ := 2 * Real.cos (Real.pi / 8)

private lemma qVal_sq : T16.qVal ^ 2 = Real.sqrt 2 :=
  Real.sq_sqrt (Real.sqrt_nonneg 2)

private lemma qVal_pow4 : T16.qVal ^ 4 = 2 := by
  calc
    T16.qVal ^ 4 = (T16.qVal ^ 2) ^ 2 := by ring
    _ = Real.sqrt 2 ^ 2 := by rw [qVal_sq]
    _ = 2 := Real.sq_sqrt (by norm_num)

private lemma alphaVal_sq : T16.alphaVal ^ 2 = 2 + T16.qVal ^ 2 := by
  rw [qVal_sq]
  dsimp only [T16.alphaVal]
  have hcos : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul]
  rw [Real.cos_pi_div_four] at hcos
  linarith

private lemma alphaVal_pos : 0 < T16.alphaVal := by
  dsimp only [T16.alphaVal]
  have hcos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

private lemma two_sin_pi_div_eight :
    2 * Real.sin (Real.pi / 8) = T16.alphaVal * (Real.sqrt 2 - 1) := by
  have hsin : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.sin_two_mul]
  rw [Real.sin_pi_div_four] at hsin
  have h1 : T16.alphaVal * (2 * Real.sin (Real.pi / 8)) = Real.sqrt 2 := by
    dsimp only [T16.alphaVal]; linarith
  have h2 : T16.alphaVal * (T16.alphaVal * (Real.sqrt 2 - 1)) = Real.sqrt 2 := by
    have ha2 : T16.alphaVal ^ 2 = 2 + Real.sqrt 2 := by rw [alphaVal_sq, qVal_sq]
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 2 - 1) * ha2 + hr2
  exact mul_left_cancel₀ (ne_of_gt alphaVal_pos) (h1.trans h2.symm)

private lemma toffoliFig5Angle_sin : Real.sin toffoliFig5Angle = 1 - Real.sqrt 2 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_ge1 : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  exact Real.sin_arcsin (by linarith) (by linarith)

private lemma toffoliFig5Angle_bounds :
    -(Real.pi / 2) < toffoliFig5Angle ∧ toffoliFig5Angle < 0 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr_lt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  dsimp only [toffoliFig5Angle]
  constructor
  · rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (by norm_num) (by linarith) (by linarith)
  · rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by norm_num)

private lemma two_cos_half_x :
    2 * Real.cos (toffoliFig5Angle / 2) = T16.alphaVal * (Real.sqrt 2 - 1) + T16.qVal := by
  set x := toffoliFig5Angle
  obtain ⟨hx_lo, hx_hi⟩ := toffoliFig5Angle_bounds
  have hcos_pos : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hsin_neg : Real.sin (x / 2) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(x / 2) by linarith)
      (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h; linarith
  have hsum_pos : 0 < Real.cos (x / 2) + Real.sin (x / 2) := by
    have h1 : Real.sin (x / 2 + Real.pi / 4) =
        (Real.cos (x / 2) + Real.sin (x / 2)) * (Real.sqrt 2 / 2) := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have hs : 0 < Real.sin (x / 2 + Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hr : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hdiff_pos : 0 < Real.cos (x / 2) - Real.sin (x / 2) := by linarith
  have hsinx : 2 * Real.sin (x / 2) * Real.cos (x / 2) = 1 - Real.sqrt 2 := by
    have h := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, toffoliFig5Angle_sin] at h
    linarith
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsum_sq : (Real.cos (x / 2) + Real.sin (x / 2)) ^ 2 =
      (T16.alphaVal * (Real.sqrt 2 - 1)) ^ 2 := by
    have ha2 : T16.alphaVal ^ 2 = 2 + Real.sqrt 2 := by rw [alphaVal_sq, qVal_sq]
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hpyth + hsinx - (Real.sqrt 2 - 1) ^ 2 * ha2 - Real.sqrt 2 * hr2
  have hsum_eq : Real.cos (x / 2) + Real.sin (x / 2) = T16.alphaVal * (Real.sqrt 2 - 1) := by
    have hr_ge1 : 1 ≤ Real.sqrt 2 := by
      have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hrhs_nn : 0 ≤ T16.alphaVal * (Real.sqrt 2 - 1) :=
      mul_nonneg (le_of_lt alphaVal_pos) (by linarith)
    nlinarith
  have hdiff_sq : (Real.cos (x / 2) - Real.sin (x / 2)) ^ 2 = T16.qVal ^ 2 := by
    rw [qVal_sq]; linear_combination hpyth - hsinx
  have hdiff_eq : Real.cos (x / 2) - Real.sin (x / 2) = T16.qVal := by
    have hq_nn : 0 ≤ T16.qVal := Real.sqrt_nonneg _
    nlinarith
  linarith

private lemma two_sin_half_x :
    2 * Real.sin (toffoliFig5Angle / 2) = T16.alphaVal * (Real.sqrt 2 - 1) - T16.qVal := by
  set x := toffoliFig5Angle
  obtain ⟨hx_lo, hx_hi⟩ := toffoliFig5Angle_bounds
  have hcos_pos : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hsin_neg : Real.sin (x / 2) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(x / 2) by linarith)
      (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h; linarith
  have hdiff_pos : 0 < Real.cos (x / 2) - Real.sin (x / 2) := by linarith
  have hsinx : 2 * Real.sin (x / 2) * Real.cos (x / 2) = 1 - Real.sqrt 2 := by
    have h := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, toffoliFig5Angle_sin] at h
    linarith
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hdiff_sq : (Real.cos (x / 2) - Real.sin (x / 2)) ^ 2 = T16.qVal ^ 2 := by
    rw [qVal_sq]; linear_combination hpyth - hsinx
  have hdiff_eq : Real.cos (x / 2) - Real.sin (x / 2) = T16.qVal := by
    have hq_nn : 0 ≤ T16.qVal := Real.sqrt_nonneg _
    nlinarith
  linarith [two_cos_half_x]

private noncomputable def Q4.eval (x : Q4) : ℝ :=
  (x.c0 : ℝ) + (x.c1 : ℝ) * T16.qVal + (x.c2 : ℝ) * T16.qVal ^ 2 + (x.c3 : ℝ) * T16.qVal ^ 3

private lemma Q4.eval_zero : Q4.eval Q4.zero = 0 := by simp [Q4.eval, Q4.zero]
private lemma Q4.eval_ofInt (n : ℤ) : Q4.eval (Q4.ofInt n) = (n : ℝ) := by
  simp [Q4.eval, Q4.ofInt]
private lemma Q4.eval_add (x y : Q4) : Q4.eval (x.add y) = Q4.eval x + Q4.eval y := by
  simp only [Q4.eval, Q4.add]; push_cast; ring
private lemma Q4.eval_neg (x : Q4) : Q4.eval x.neg = -Q4.eval x := by
  simp only [Q4.eval, Q4.neg]; push_cast; ring
private lemma Q4.eval_mul (x y : Q4) : Q4.eval (x.mul y) = Q4.eval x * Q4.eval y := by
  simp only [Q4.eval, Q4.mul]; push_cast
  have h4 := qVal_pow4
  linear_combination -((x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 : ℝ) +
    (x.c2 * y.c3 + x.c3 * y.c2 : ℝ) * T16.qVal +
    (x.c3 * y.c3 : ℝ) * T16.qVal ^ 2) * h4

private lemma Q4.eval_mulQ (x : Q4) : Q4.eval x.mulQ = Q4.eval x * T16.qVal := by
  simp only [Q4.eval, Q4.mulQ]; push_cast
  linear_combination -(x.c3 : ℝ) * qVal_pow4

private lemma Q4.eval_mulQ2 (x : Q4) : Q4.eval x.mulQ2 = Q4.eval x * T16.qVal ^ 2 := by
  simp only [Q4.eval, Q4.mulQ2]; push_cast
  linear_combination -((x.c2 : ℝ) + (x.c3 : ℝ) * T16.qVal) * qVal_pow4

private lemma Q4.eval_mulAlphaSq (x : Q4) :
    Q4.eval x.mulAlphaSq = Q4.eval x * T16.alphaVal ^ 2 := by
  rw [alphaVal_sq]
  simp only [Q4.eval, Q4.mulAlphaSq]; push_cast
  linear_combination -((x.c2 : ℝ) + (x.c3 : ℝ) * T16.qVal) * qVal_pow4

private noncomputable def QA8.eval (x : QA8) : ℝ :=
  x.a0.eval + x.a1.eval * T16.alphaVal

private lemma QA8.eval_zero : QA8.eval QA8.zero = 0 := by
  simp [QA8.eval, QA8.zero, Q4.eval_zero]
private lemma QA8.eval_ofQ4 (x : Q4) : QA8.eval (QA8.ofQ4 x) = x.eval := by
  simp [QA8.eval, QA8.ofQ4, Q4.eval_zero]
private lemma QA8.eval_add (x y : QA8) : QA8.eval (x.add y) = QA8.eval x + QA8.eval y := by
  simp only [QA8.eval, QA8.add, Q4.eval_add]; ring
private lemma QA8.eval_neg (x : QA8) : QA8.eval x.neg = -QA8.eval x := by
  simp only [QA8.eval, QA8.neg, Q4.eval_neg]; ring
private lemma QA8.eval_sub (x y : QA8) : QA8.eval (x.sub y) = QA8.eval x - QA8.eval y := by
  rw [QA8.sub, QA8.eval_add, QA8.eval_neg]; ring
private lemma QA8.eval_mulQ (x : QA8) : QA8.eval x.mulQ = QA8.eval x * T16.qVal := by
  simp only [QA8.eval, QA8.mulQ, Q4.eval_mulQ]; ring
private lemma QA8.eval_mulQ2 (x : QA8) : QA8.eval x.mulQ2 = QA8.eval x * T16.qVal ^ 2 := by
  simp only [QA8.eval, QA8.mulQ2, Q4.eval_mulQ2]; ring
private lemma QA8.eval_mulA (x : QA8) : QA8.eval x.mulA = QA8.eval x * T16.alphaVal := by
  simp only [QA8.eval, QA8.mulA, Q4.eval_mulAlphaSq]; ring
private lemma QA8.eval_mulB2 (x : QA8) :
    QA8.eval x.mulB2 = QA8.eval x * (T16.alphaVal * (T16.qVal ^ 2 - 1)) := by
  simp only [QA8.mulB2, QA8.eval_mulA, QA8.eval_sub, QA8.eval_mulQ2]; ring
private lemma QA8.eval_mul (x y : QA8) : QA8.eval (x.mul y) = QA8.eval x * QA8.eval y := by
  simp only [QA8.eval, QA8.mul, Q4.eval_add, Q4.eval_mul, Q4.eval_mulAlphaSq]; ring

private noncomputable def T16.eval (x : T16) : ℂ :=
  (x.re.eval : ℂ) + (x.im.eval : ℂ) * I

private lemma T16.eval_zero : T16.eval T16.zero = 0 := by
  simp [T16.eval, T16.zero, QA8.eval_zero]
private lemma T16.eval_ofQA8 (x : QA8) : T16.eval (T16.ofQA8 x) = (x.eval : ℂ) := by
  simp [T16.eval, T16.ofQA8, QA8.eval_zero]
private lemma T16.eval_ofInt (n : ℤ) : T16.eval (T16.ofInt n) = (n : ℂ) := by
  rw [T16.ofInt, T16.eval, QA8.eval_ofQ4, Q4.eval_ofInt, QA8.eval_zero]
  simp
private lemma T16.eval_add (x y : T16) : T16.eval (x.add y) = T16.eval x + T16.eval y := by
  simp only [T16.eval, T16.add, QA8.eval_add]; push_cast; ring
private lemma T16.eval_neg (x : T16) : T16.eval x.neg = -T16.eval x := by
  simp only [T16.eval, T16.neg, QA8.eval_neg]; push_cast; ring
private lemma T16.eval_sub (x y : T16) : T16.eval (x.sub y) = T16.eval x - T16.eval y := by
  rw [T16.sub, T16.eval_add, T16.eval_neg]; ring
private lemma T16.eval_conj (x : T16) : T16.eval x.conj = star (T16.eval x) := by
  simp only [T16.eval, T16.conj, QA8.eval_neg, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
private lemma T16.eval_mulI (x : T16) : T16.eval x.mulI = I * T16.eval x := by
  simp only [T16.eval, T16.mulI, QA8.eval_neg]
  push_cast
  linear_combination -(x.im.eval : ℂ) * Complex.I_sq
private lemma T16.eval_mul2 (x : T16) : T16.eval x.mul2 = 2 * T16.eval x := by
  rw [T16.mul2, T16.eval_add]; ring
private lemma T16.eval_mulQ (x : T16) : T16.eval x.mulQ = (T16.qVal : ℂ) * T16.eval x := by
  simp only [T16.eval, T16.mulQ, QA8.eval_mulQ]; push_cast; ring
private lemma T16.eval_mulQ2 (x : T16) :
    T16.eval x.mulQ2 = (T16.qVal : ℂ) ^ 2 * T16.eval x := by
  simp only [T16.eval, T16.mulQ2, QA8.eval_mulQ2]; push_cast; ring
private lemma T16.eval_mulA (x : T16) :
    T16.eval x.mulA = (T16.alphaVal : ℂ) * T16.eval x := by
  simp only [T16.eval, T16.mulA, QA8.eval_mulA]; push_cast; ring
private lemma T16.eval_mulB2 (x : T16) :
    T16.eval x.mulB2 = ((T16.alphaVal * (T16.qVal ^ 2 - 1) : ℝ) : ℂ) * T16.eval x := by
  simp only [T16.eval, T16.mulB2, QA8.eval_mulB2]; push_cast; ring
private lemma T16.eval_mulC2 (x : T16) :
    T16.eval x.mulC2 = ((T16.alphaVal * (T16.qVal ^ 2 - 1) + T16.qVal : ℝ) : ℂ) * T16.eval x := by
  simp only [T16.mulC2, T16.eval_add, T16.eval_mulB2, T16.eval_mulQ]; push_cast; ring
private lemma T16.eval_mulS2 (x : T16) :
    T16.eval x.mulS2 = ((T16.alphaVal * (T16.qVal ^ 2 - 1) - T16.qVal : ℝ) : ℂ) * T16.eval x := by
  simp only [T16.mulS2, T16.eval_sub, T16.eval_mulB2, T16.eval_mulQ]; push_cast; ring
private lemma T16.eval_mul (x y : T16) : T16.eval (x.mul y) = T16.eval x * T16.eval y := by
  simp only [T16.eval, T16.mul, QA8.eval_sub, QA8.eval_add, QA8.eval_mul]
  push_cast
  linear_combination -(x.im.eval * y.im.eval : ℂ) * Complex.I_sq

/-! ### Fast sparse gate actions on `Fin 8 → Fin 8 → T16` and half-split verification -/

private abbrev Mat8 := Fin 8 → Fin 8 → T16

private noncomputable def evalMat8 (A : Mat8) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => (A i j).eval

private def t0 : T16 := T16.zero
private def t1 : T16 := T16.ofInt 1
private def t2 : T16 := T16.ofInt 2
private def tI : T16 := ⟨QA8.zero, QA8.ofQ4 (Q4.ofInt 1)⟩
private def tQ : T16 := T16.ofQA8 (QA8.ofQ4 ⟨0, 1, 0, 0⟩)
private def tQ2 : T16 := T16.ofQA8 (QA8.ofQ4 ⟨0, 0, 1, 0⟩)
private def tQ3 : T16 := T16.ofQA8 (QA8.ofQ4 ⟨0, 0, 0, 1⟩)
private def tIQ2 : T16 := ⟨QA8.zero, QA8.ofQ4 ⟨0, 0, 1, 0⟩⟩
private def tA : T16 := T16.ofQA8 ⟨Q4.zero, Q4.ofInt 1⟩
private def tB2 : T16 := T16.ofQA8 ⟨Q4.zero, ⟨-1, 0, 1, 0⟩⟩
private def tC2 : T16 := tB2.add tQ
private def tS2 : T16 := tB2.sub tQ
private def tS2t2 : T16 := T16.ofQA8 ⟨Q4.zero, ⟨2, 0, -1, 0⟩⟩

private def bitOf : Fin 8 → Fin 3 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => false | ⟨0, _⟩, ⟨1, _⟩ => false | ⟨0, _⟩, ⟨2, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false | ⟨1, _⟩, ⟨1, _⟩ => false | ⟨1, _⟩, ⟨2, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => false | ⟨2, _⟩, ⟨1, _⟩ => true  | ⟨2, _⟩, ⟨2, _⟩ => false
  | ⟨3, _⟩, ⟨0, _⟩ => false | ⟨3, _⟩, ⟨1, _⟩ => true  | ⟨3, _⟩, ⟨2, _⟩ => true
  | ⟨4, _⟩, ⟨0, _⟩ => true  | ⟨4, _⟩, ⟨1, _⟩ => false | ⟨4, _⟩, ⟨2, _⟩ => false
  | ⟨5, _⟩, ⟨0, _⟩ => true  | ⟨5, _⟩, ⟨1, _⟩ => false | ⟨5, _⟩, ⟨2, _⟩ => true
  | ⟨6, _⟩, ⟨0, _⟩ => true  | ⟨6, _⟩, ⟨1, _⟩ => true  | ⟨6, _⟩, ⟨2, _⟩ => false
  | ⟨7, _⟩, ⟨0, _⟩ => true  | ⟨7, _⟩, ⟨1, _⟩ => true  | ⟨7, _⟩, ⟨2, _⟩ => true

private def setBit : Fin 8 → Fin 3 → Bool → Fin 8
  | ⟨0, _⟩, ⟨0, _⟩, false => 0 | ⟨0, _⟩, ⟨0, _⟩, true => 4
  | ⟨0, _⟩, ⟨1, _⟩, false => 0 | ⟨0, _⟩, ⟨1, _⟩, true => 2
  | ⟨0, _⟩, ⟨2, _⟩, false => 0 | ⟨0, _⟩, ⟨2, _⟩, true => 1
  | ⟨1, _⟩, ⟨0, _⟩, false => 1 | ⟨1, _⟩, ⟨0, _⟩, true => 5
  | ⟨1, _⟩, ⟨1, _⟩, false => 1 | ⟨1, _⟩, ⟨1, _⟩, true => 3
  | ⟨1, _⟩, ⟨2, _⟩, false => 0 | ⟨1, _⟩, ⟨2, _⟩, true => 1
  | ⟨2, _⟩, ⟨0, _⟩, false => 2 | ⟨2, _⟩, ⟨0, _⟩, true => 6
  | ⟨2, _⟩, ⟨1, _⟩, false => 0 | ⟨2, _⟩, ⟨1, _⟩, true => 2
  | ⟨2, _⟩, ⟨2, _⟩, false => 2 | ⟨2, _⟩, ⟨2, _⟩, true => 3
  | ⟨3, _⟩, ⟨0, _⟩, false => 3 | ⟨3, _⟩, ⟨0, _⟩, true => 7
  | ⟨3, _⟩, ⟨1, _⟩, false => 1 | ⟨3, _⟩, ⟨1, _⟩, true => 3
  | ⟨3, _⟩, ⟨2, _⟩, false => 2 | ⟨3, _⟩, ⟨2, _⟩, true => 3
  | ⟨4, _⟩, ⟨0, _⟩, false => 0 | ⟨4, _⟩, ⟨0, _⟩, true => 4
  | ⟨4, _⟩, ⟨1, _⟩, false => 4 | ⟨4, _⟩, ⟨1, _⟩, true => 6
  | ⟨4, _⟩, ⟨2, _⟩, false => 4 | ⟨4, _⟩, ⟨2, _⟩, true => 5
  | ⟨5, _⟩, ⟨0, _⟩, false => 1 | ⟨5, _⟩, ⟨0, _⟩, true => 5
  | ⟨5, _⟩, ⟨1, _⟩, false => 5 | ⟨5, _⟩, ⟨1, _⟩, true => 7
  | ⟨5, _⟩, ⟨2, _⟩, false => 4 | ⟨5, _⟩, ⟨2, _⟩, true => 5
  | ⟨6, _⟩, ⟨0, _⟩, false => 2 | ⟨6, _⟩, ⟨0, _⟩, true => 6
  | ⟨6, _⟩, ⟨1, _⟩, false => 4 | ⟨6, _⟩, ⟨1, _⟩, true => 6
  | ⟨6, _⟩, ⟨2, _⟩, false => 6 | ⟨6, _⟩, ⟨2, _⟩, true => 7
  | ⟨7, _⟩, ⟨0, _⟩, false => 3 | ⟨7, _⟩, ⟨0, _⟩, true => 7
  | ⟨7, _⟩, ⟨1, _⟩, false => 5 | ⟨7, _⟩, ⟨1, _⟩, true => 7
  | ⟨7, _⟩, ⟨2, _⟩, false => 6 | ⟨7, _⟩, ⟨2, _⟩, true => 7

private def flipBit (i : Fin 8) (q : Fin 3) : Fin 8 := setBit i q (!bitOf i q)

private def applyGate1T (q : Fin 3) (a b c d : T16) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (c.mul (M i0 j)).add (d.mul (M i1 j))
  else (a.mul (M i0 j)).add (b.mul (M i1 j))

private def applyDiag1T (q : Fin 3) (d0 d1 : T16) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then d1.mul (M i j) else d0.mul (M i j)

private def applySQT (q0 q1 : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q0 == bitOf i q1 then (M i j).mul2
  else
    let i' := flipBit (flipBit i q0) q1
    (M i j).mulQ2.add (M i' j).mulQ2.mulI

private def applyISWAPT (q0 q1 : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q0 == bitOf i q1 then M i j
  else (M (flipBit (flipBit i q0) q1) j).mulI

private def applyDiagI (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then (M i j).mulI else M i j

private def applyDiagNegI (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then (M i j).mulI.neg else M i j

private def applyDiagZ (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then (M i j).neg else M i j

private def applyDiagMpi4 (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then (M i j).mulQ2.sub (M i j).mulQ2.mulI else (M i j).mul2

private def applyRyPi2T (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then ((M i0 j).add (M i1 j)).mulQ2
  else ((M i0 j).sub (M i1 j)).mulQ2

private def applyRyPiT (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  if bitOf i q then M (setBit i q false) j else (M (setBit i q true) j).neg

private def applyRyPi4T (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (M i0 j).mulB2.add (M i1 j).mulA
  else (M i0 j).mulA.sub (M i1 j).mulB2

private def applyRyMpi4T (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (M i1 j).mulA.sub (M i0 j).mulB2
  else (M i0 j).mulA.add (M i1 j).mulB2

private def applyRyM3pi4T (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (M i1 j).mulB2.sub (M i0 j).mulA
  else (M i0 j).mulB2.add (M i1 j).mulA

private def applyRyT1 (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (M i0 j).mulS2.add (M i1 j).mulC2
  else (M i0 j).mulC2.sub (M i1 j).mulS2

private def applyRyT3 (q : Fin 3) (M : Mat8) : Mat8 := fun i j =>
  let i0 := setBit i q false
  let i1 := setBit i q true
  if bitOf i q then (M i0 j).mulC2.sub (M i1 j).mulS2
  else ((M i0 j).mulS2.add (M i1 j).mulC2).neg

private def idMat8 : Mat8 := fun i j => if i == j then t1 else t0

private def leftHalf1T (M : Mat8) : Mat8 :=
  let m1 := applyRyPi2T 1 M
  let m2 := applyDiagI 2 m1
  let m3 := applyDiagNegI 1 m2
  let m4 := applySQT 1 2 m3
  let m5 := applyRyPi2T 2 m4
  let m6 := applyDiagI 2 m5
  applyISWAPT 0 2 m6

private def leftHalf2T (M : Mat8) : Mat8 :=
  let m8 := applyRyPi2T 0 M
  let m9 := applyRyT1 2 m8
  let m10 := applySQT 0 1 m9
  let m11 := applyRyPi4T 0 m10
  let m12 := applyRyM3pi4T 1 m11
  let m13 := applyDiagI 0 m12
  applyDiagI 1 m13

private def leftHalfT : Mat8 := leftHalf2T (leftHalf1T idMat8)

private def rightHalf1T (M : Mat8) : Mat8 :=
  let m1 := applySQT 1 2 M
  let m2 := applyDiagZ 1 m1
  applyGate1T 2 tQ3 tS2t2.neg tS2t2 tQ3 m2

private def rightHalf2T (M : Mat8) : Mat8 :=
  let m4 := applySQT 1 2 M
  let m5 := applyRyPi2T 1 m4
  let m6 := applyRyT3 2 m5
  let m7 := applyDiagZ 2 m6
  let m8 := applyISWAPT 0 2 m7
  let m9 := applyRyPiT 0 m8
  let m10 := applyRyMpi4T 2 m9
  let m11 := applyDiagMpi4 0 m10
  applyDiagI 2 m11

private def rightHalfT : Mat8 := rightHalf2T (rightHalf1T idMat8)

private def matL1 : Mat8
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨⟨⟨4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨QA8.zero, ⟨⟨4, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨1, _⟩, ⟨5, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨1, _⟩, ⟨6, _⟩ => ⟨QA8.zero, ⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨1, _⟩, ⟨7, _⟩ => ⟨⟨⟨0, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨⟨⟨-4, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨3, _⟩, ⟨5, _⟩ => ⟨QA8.zero, ⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨3, _⟩, ⟨6, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨3, _⟩, ⟨7, _⟩ => ⟨QA8.zero, ⟨⟨-4, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨⟨⟨4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨QA8.zero, ⟨⟨4, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨⟨⟨0, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨5, _⟩, ⟨6, _⟩ => ⟨QA8.zero, ⟨⟨-4, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨5, _⟩, ⟨7, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨6, _⟩, ⟨0, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨6, _⟩, ⟨1, _⟩ => ⟨⟨⟨-4, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨6, _⟩, ⟨2, _⟩ => ⟨QA8.zero, ⟨⟨0, 0, 2, 0⟩, Q4.zero⟩⟩
  | ⟨6, _⟩, ⟨3, _⟩ => ⟨⟨⟨-4, 0, -2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨7, _⟩, ⟨4, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨7, _⟩, ⟨5, _⟩ => ⟨QA8.zero, ⟨⟨4, 0, -2, 0⟩, Q4.zero⟩⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨⟨⟨0, 0, 2, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨7, _⟩, ⟨7, _⟩ => ⟨QA8.zero, ⟨⟨4, 0, 2, 0⟩, Q4.zero⟩⟩
  | _, _ => t0

private def matR1 : Mat8
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨⟨⟨0, 0, 0, 2⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨QA8.zero, ⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨⟨Q4.zero, ⟨4, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨⟨⟨0, 2, 0, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨QA8.zero, ⟨⟨0, 2, 0, 0⟩, Q4.zero⟩⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨QA8.zero, ⟨⟨0, -2, 0, 0⟩, Q4.zero⟩⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨⟨⟨0, -2, 0, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨⟨Q4.zero, ⟨4, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨QA8.zero, ⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨⟨⟨0, 0, 0, -2⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨⟨⟨0, 0, 0, 2⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨4, _⟩, ⟨5, _⟩ => ⟨⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨4, _⟩, ⟨6, _⟩ => ⟨QA8.zero, ⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨⟨Q4.zero, ⟨4, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨⟨⟨0, 2, 0, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨5, _⟩, ⟨6, _⟩ => ⟨QA8.zero, ⟨⟨0, 2, 0, 0⟩, Q4.zero⟩⟩
  | ⟨6, _⟩, ⟨5, _⟩ => ⟨QA8.zero, ⟨⟨0, -2, 0, 0⟩, Q4.zero⟩⟩
  | ⟨6, _⟩, ⟨6, _⟩ => ⟨⟨⟨0, -2, 0, 0⟩, Q4.zero⟩, QA8.zero⟩
  | ⟨6, _⟩, ⟨7, _⟩ => ⟨⟨Q4.zero, ⟨4, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨7, _⟩, ⟨5, _⟩ => ⟨QA8.zero, ⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨⟨Q4.zero, ⟨2, 0, -2, 0⟩⟩, QA8.zero⟩
  | ⟨7, _⟩, ⟨7, _⟩ => ⟨⟨⟨0, 0, 0, -2⟩, Q4.zero⟩, QA8.zero⟩
  | _, _ => t0

private def tofPerm (j : Fin 8) : Fin 8 :=
  if j = 6 then 7 else if j = 7 then 6 else j

private lemma fin8_all {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private lemma leftHalf1T_eq : leftHalf1T idMat8 = matL1 := by
  funext i j; revert i j
  refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

private lemma rightHalf1T_eq : rightHalf1T idMat8 = matR1 := by
  funext i j; revert i j
  refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

private lemma fig5_row0 (j : Fin 8) :
    leftHalf2T matL1 0 j = (rightHalf2T matR1 (tofPerm j) 0).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row1 (j : Fin 8) :
    leftHalf2T matL1 1 j = (rightHalf2T matR1 (tofPerm j) 1).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row2 (j : Fin 8) :
    leftHalf2T matL1 2 j = (rightHalf2T matR1 (tofPerm j) 2).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row3 (j : Fin 8) :
    leftHalf2T matL1 3 j = (rightHalf2T matR1 (tofPerm j) 3).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row4 (j : Fin 8) :
    leftHalf2T matL1 4 j = (rightHalf2T matR1 (tofPerm j) 4).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row5 (j : Fin 8) :
    leftHalf2T matL1 5 j = (rightHalf2T matR1 (tofPerm j) 5).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row6 (j : Fin 8) :
    leftHalf2T matL1 6 j = (rightHalf2T matR1 (tofPerm j) 6).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl
private lemma fig5_row7 (j : Fin 8) :
    leftHalf2T matL1 7 j = (rightHalf2T matR1 (tofPerm j) 7).conj.mul2 := by
  revert j; refine fin8_all rfl rfl rfl rfl rfl rfl rfl rfl

private lemma fig5_half_split_exact :
    ∀ i j : Fin 8, leftHalfT i j = (rightHalfT (tofPerm j) i).conj.mul2 := by
  rw [leftHalfT, leftHalf1T_eq, rightHalfT, rightHalf1T_eq]
  exact fin8_all fig5_row0 fig5_row1 fig5_row2 fig5_row3 fig5_row4 fig5_row5 fig5_row6 fig5_row7

/-! ### Bridging `Circuit.matrix` to `evalMat8` via `bit3EquivFin8` -/

private noncomputable def mat8OfGate3 (U : Gate 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => (U : Matrix _ _ ℂ) (bit3EquivFin8.symm i) (bit3EquivFin8.symm j)

private lemma mat8OfGate3_one : mat8OfGate3 1 = 1 := by
  ext i j
  simp only [mat8OfGate3, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

private lemma mat8OfGate3_mul (U V : Gate 3) :
    mat8OfGate3 (U * V) = mat8OfGate3 U * mat8OfGate3 V := by
  ext i j
  simp only [mat8OfGate3, Matrix.of_apply, Submonoid.coe_mul, Matrix.mul_apply]
  exact (Equiv.sum_comp bit3EquivFin8.symm _).symm

private lemma mat8OfGate3_star (U : Gate 3) :
    mat8OfGate3 (star U) = star (mat8OfGate3 U) := by
  ext i j
  simp only [mat8OfGate3, Matrix.of_apply, star_apply]
  rfl

private lemma mat8OfGate3_injective {U V : Gate 3} (h : mat8OfGate3 U = mat8OfGate3 V) :
    U = V := by
  apply Subtype.ext
  ext x y
  have hij := congrFun (congrFun h (bit3EquivFin8 x)) (bit3EquivFin8 y)
  simpa only [mat8OfGate3, Matrix.of_apply, Equiv.symm_apply_apply] using hij

private lemma bitOf_eq (i : Fin 8) (q : Fin 3) : bitOf i q = bit3EquivFin8.symm i q := by
  rw [bit3EquivFin8_symm_apply]
  fin_cases i <;> fin_cases q <;> decide

private lemma setBit_bit3 (i : Fin 8) (q : Fin 3) (b : Bool) :
    bit3EquivFin8.symm (setBit i q b) = Function.update (bit3EquivFin8.symm i) q b := by
  funext k
  rw [Function.update, bit3EquivFin8_symm_apply, bit3EquivFin8_symm_apply]
  fin_cases i <;> fin_cases q <;> fin_cases k <;> cases b <;> decide

private lemma evalMat8_applyGate1T (q : Fin 3) (G : Gate 1) (c : ℂ) (a00 a01 a10 a11 : T16)
    (M : Mat8)
    (h00 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a00.eval)
    (h01 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = a01.eval)
    (h10 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = a10.eval)
    (h11 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = a11.eval) :
    evalMat8 (applyGate1T q a00 a01 a10 a11 M) =
      (c • mat8OfGate3 (place (wire1 q) G)) * evalMat8 M := by
  ext i j
  simp only [evalMat8, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    mat8OfGate3]
  have hterm (k : Fin 8) :
      c * (place (wire1 q) G : Matrix _ _ ℂ) (bit3EquivFin8.symm i) (bit3EquivFin8.symm k) *
        (M k j).eval =
      if k = setBit i q false ∨ k = setBit i q true then
        c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ)
          (if bitOf i q then 1 else 0) (if bitOf k q then 1 else 0) * (M k j).eval
      else 0 := by
    rw [place_apply]
    have hiff : (∀ r : Fin 3, (¬∃ t, wire1 q t = r) →
          bit3EquivFin8.symm i r = bit3EquivFin8.symm k r) ↔
        (k = setBit i q false ∨ k = setBit i q true) := by
      constructor
      · intro h
        rcases Bool.eq_false_or_eq_true (bit3EquivFin8.symm k q) with hk | hk
        · right; apply bit3EquivFin8.symm.injective; rw [setBit_bit3]
          funext r; by_cases hr : r = q
          · subst hr; simp [hk]
          · simp only [Function.update_of_ne hr]
            exact (h r (by rintro ⟨t, ht⟩; exact hr (by rw [← ht, wire1_apply]))).symm
        · left; apply bit3EquivFin8.symm.injective; rw [setBit_bit3]
          funext r; by_cases hr : r = q
          · subst hr; simp [hk]
          · simp only [Function.update_of_ne hr]
            exact (h r (by rintro ⟨t, ht⟩; exact hr (by rw [← ht, wire1_apply]))).symm
      · rintro (rfl | rfl) r hr
        · have hrq : r ≠ q := fun h => hr ⟨0, by rw [wire1_apply, h]⟩
          rw [setBit_bit3, Function.update_of_ne hrq]
        · have hrq : r ≠ q := fun h => hr ⟨0, by rw [wire1_apply, h]⟩
          rw [setBit_bit3, Function.update_of_ne hrq]
    rw [if_congr hiff rfl rfl]
    by_cases h : k = setBit i q false ∨ k = setBit i q true
    · simp only [h, ↓reduceIte]
      rw [gate1_apply_eq_fin2]
      have hb1 : bit1EquivFin2 (bit3EquivFin8.symm i ∘ wire1 q) = if bitOf i q then 1 else 0 := by
        rw [bit1EquivFin2_apply, Function.comp_apply, wire1_apply, ← bitOf_eq]
      have hb2 : bit1EquivFin2 (bit3EquivFin8.symm k ∘ wire1 q) = if bitOf k q then 1 else 0 := by
        rw [bit1EquivFin2_apply, Function.comp_apply, wire1_apply, ← bitOf_eq]
      rw [hb1, hb2]
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hterm]
  have hne : setBit i q false ≠ setBit i q true := by
    intro h
    have h1 := congrFun (congrArg bit3EquivFin8.symm h) q
    rw [setBit_bit3, setBit_bit3, Function.update_self, Function.update_self] at h1
    exact Bool.noConfusion h1
  rw [← Finset.sum_subset (s₁ := {setBit i q false, setBit i q true}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]
    have hb0 : bitOf (setBit i q false) q = false := by rw [bitOf_eq, setBit_bit3]; simp
    have hb1 : bitOf (setBit i q true) q = true := by rw [bitOf_eq, setBit_bit3]; simp
    simp only [true_or, or_true, ↓reduceIte, hb0, hb1, Bool.false_eq_true, applyGate1T]
    cases bitOf i q
    · simp [T16.eval_add, T16.eval_mul, h00, h01]
    · simp [T16.eval_add, T16.eval_mul, h10, h11]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

private lemma evalMat8_applyDiag1T (q : Fin 3) (G : Gate 1) (c : ℂ) (d0 d1 : T16) (M : Mat8)
    (h00 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = d0.eval)
    (h01 : (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0)
    (h10 : (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (h11 : c * (gate1EquivUnitaryFin2 G : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = d1.eval) :
    evalMat8 (applyDiag1T q d0 d1 M) =
      (c • mat8OfGate3 (place (wire1 q) G)) * evalMat8 M := by
  have h := evalMat8_applyGate1T q G c d0 t0 t0 d1 M h00 (by simp [h01, t0, T16.eval_zero])
    (by simp [h10, t0, T16.eval_zero]) h11
  rw [← h]
  ext i j
  simp only [evalMat8, Matrix.of_apply, applyDiag1T, applyGate1T]
  have hself0 : bitOf i q = false → setBit i q false = i := fun hb => by
    apply bit3EquivFin8.symm.injective; rw [setBit_bit3]; funext r
    by_cases hr : r = q
    · subst hr; rw [Function.update_self, ← bitOf_eq, hb]
    · rw [Function.update_of_ne hr]
  have hself1 : bitOf i q = true → setBit i q true = i := fun hb => by
    apply bit3EquivFin8.symm.injective; rw [setBit_bit3]; funext r
    by_cases hr : r = q
    · subst hr; rw [Function.update_self, ← bitOf_eq, hb]
    · rw [Function.update_of_ne hr]
  cases hb : bitOf i q
  · simp [hself0 hb, t0, T16.eval_add, T16.eval_mul, T16.eval_zero]
  · simp [hself1 hb, t0, T16.eval_add, T16.eval_mul, T16.eval_zero]

private lemma flip2_spec (q0 q1 : Fin 3) (hne : q0 ≠ q1) (i : Fin 8) :
    let i' := flipBit (flipBit i q0) q1
    (∀ r, r ≠ q0 → r ≠ q1 → bit3EquivFin8.symm i' r = bit3EquivFin8.symm i r) ∧
    bit3EquivFin8.symm i' q0 = !bit3EquivFin8.symm i q0 ∧
    bit3EquivFin8.symm i' q1 = !bit3EquivFin8.symm i q1 := by
  dsimp only
  have hf1 : bit3EquivFin8.symm (flipBit i q0) =
      Function.update (bit3EquivFin8.symm i) q0 (!bit3EquivFin8.symm i q0) := by
    rw [flipBit, setBit_bit3, bitOf_eq]
  have hf2 : bit3EquivFin8.symm (flipBit (flipBit i q0) q1) =
      Function.update (bit3EquivFin8.symm (flipBit i q0)) q1
        (!bit3EquivFin8.symm (flipBit i q0) q1) := by
    rw [flipBit, setBit_bit3, bitOf_eq]
  refine ⟨fun r hr0 hr1 => ?_, ?_, ?_⟩
  · rw [hf2, Function.update_of_ne hr1, hf1, Function.update_of_ne hr0]
  · rw [hf2, Function.update_of_ne hne, hf1, Function.update_self]
  · rw [hf2, Function.update_self, hf1, Function.update_of_ne hne.symm]

private lemma evalMat8_applySQT (q0 q1 : Fin 3) (hne : q0 ≠ q1) (M : Mat8) :
    evalMat8 (applySQT q0 q1 M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire2 q0 q1 hne) sqisw)) * evalMat8 M := by
  have h2r : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hR : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have hne0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hne0]; rw [Real.sq_sqrt (by norm_num)]
    have hC := congrArg ((↑) : ℝ → ℂ) hR
    simpa using hC
  have h2ir : (2 : ℂ) * (I * (Real.sqrt 2 : ℂ)⁻¹) = I * (Real.sqrt 2 : ℂ) := by
    calc (2 : ℂ) * (I * (Real.sqrt 2 : ℂ)⁻¹) = I * ((2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = I * (Real.sqrt 2 : ℂ) := by rw [h2r]
  ext i j
  simp only [evalMat8, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    mat8OfGate3]
  let i' := flipBit (flipBit i q0) q1
  obtain ⟨hf_oth, hf0, hf1⟩ := flip2_spec q0 q1 hne i
  have hsq_apply (k : Fin 8) :
      (2 : ℂ) * (place (wire2 q0 q1 hne) sqisw : Matrix _ _ ℂ)
        (bit3EquivFin8.symm i) (bit3EquivFin8.symm k) =
      if bitOf i q0 = bitOf i q1 then
        if k = i then 2 else 0
      else
        if k = i then (Real.sqrt 2 : ℂ)
        else if k = i' then I * (Real.sqrt 2 : ℂ) else 0 := by
    rw [place_apply]
    have hnot_range (r : Fin 3) : (¬∃ t, wire2 q0 q1 hne t = r) ↔ (r ≠ q0 ∧ r ≠ q1) := by
      constructor
      · intro h; exact ⟨fun h0 => h ⟨0, by rw [wire2_zero, h0]⟩,
          fun h1 => h ⟨1, by rw [wire2_one, h1]⟩⟩
      · rintro ⟨h0, h1⟩ ⟨t, ht⟩; fin_cases t
        · exact h0 (by simpa [wire2_zero] using ht.symm)
        · exact h1 (by simpa [wire2_one] using ht.symm)
    by_cases hoth : ∀ j : Fin 3, (¬∃ t, wire2 q0 q1 hne t = j) →
        bit3EquivFin8.symm i j = bit3EquivFin8.symm k j
    · rw [ite_eq_left_iff.mpr fun h => absurd hoth h]
      rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_sqisw]
      have hbi : bit2EquivFin4 (bit3EquivFin8.symm i ∘ wire2 q0 q1 hne) =
          ⟨(if bitOf i q0 then 2 else 0) + (if bitOf i q1 then 1 else 0), by
            cases bitOf i q0 <;> cases bitOf i q1 <;> decide⟩ := by
        rw [bit2EquivFin4_apply]; simp [wire2_zero, wire2_one, ← bitOf_eq]
      have hbk : bit2EquivFin4 (bit3EquivFin8.symm k ∘ wire2 q0 q1 hne) =
          ⟨(if bitOf k q0 then 2 else 0) + (if bitOf k q1 then 1 else 0), by
            cases bitOf k q0 <;> cases bitOf k q1 <;> decide⟩ := by
        rw [bit2EquivFin4_apply]; simp [wire2_zero, wire2_one, ← bitOf_eq]
      rw [hbi, hbk]
      have hki_iff : k = i ↔ (bitOf k q0 = bitOf i q0 ∧ bitOf k q1 = bitOf i q1) := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · intro ⟨h0, h1⟩; apply bit3EquivFin8.symm.injective; funext r
          by_cases hr0 : r = q0
          · subst hr0; rw [← bitOf_eq, ← bitOf_eq, h0]
          · by_cases hr1 : r = q1
            · subst hr1; rw [← bitOf_eq, ← bitOf_eq, h1]
            · exact (hoth r ((hnot_range r).mpr ⟨hr0, hr1⟩)).symm
      have hki'_iff : k = i' ↔ (bitOf k q0 = !bitOf i q0 ∧ bitOf k q1 = !bitOf i q1) := by
        constructor
        · rintro rfl; exact ⟨by rw [bitOf_eq, bitOf_eq, hf0], by rw [bitOf_eq, bitOf_eq, hf1]⟩
        · intro ⟨h0, h1⟩; apply bit3EquivFin8.symm.injective; funext r
          by_cases hr0 : r = q0
          · subst hr0; rw [hf0, ← bitOf_eq, ← bitOf_eq, h0]
          · by_cases hr1 : r = q1
            · subst hr1; rw [hf1, ← bitOf_eq, ← bitOf_eq, h1]
            · rw [hf_oth r hr0 hr1]; exact (hoth r ((hnot_range r).mpr ⟨hr0, hr1⟩)).symm
      rw [if_congr Iff.rfl (if_congr hki_iff rfl rfl)
        (if_congr hki_iff rfl (if_congr hki'_iff rfl rfl))]
      cases bitOf i q0 <;> cases bitOf i q1 <;> cases bitOf k q0 <;> cases bitOf k q1 <;>
        simp [sqiswMatrix_apply, h2r, h2ir]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoth, mul_zero]; symm
      have hki : k ≠ i := fun h => hoth (fun r _ => by rw [h])
      have hki' : k ≠ i' := fun h => hoth (fun r hr => by
        rcases (hnot_range r).mp hr with ⟨hr0, hr1⟩; rw [h, hf_oth r hr0 hr1])
      simp [hki, hki']
  simp_rw [hsq_apply]
  by_cases heq : bitOf i q0 = bitOf i q1
  · simp only [heq, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      applySQT, beq_self_eq_true, T16.eval_mul2]
  · have hne_ii' : i ≠ i' := by
      intro h; have h0 := congrFun (congrArg bit3EquivFin8.symm h) q0
      rw [hf0] at h0; cases bit3EquivFin8.symm i q0 <;> simp at h0
    have hbeq : (bitOf i q0 == bitOf i q1) = false := beq_false_of_ne heq
    simp only [heq, ↓reduceIte, applySQT, hbeq, Bool.false_eq_true]
    rw [← Finset.sum_subset (s₁ := {i, i'}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne_ii']
      simp [hne_ii'.symm, T16.eval_add, T16.eval_mulQ2, T16.eval_mulI, ← Complex.ofReal_pow,
        qVal_sq, i']
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]

private lemma gate2EquivUnitaryFin4_iswap_apply (a b : Fin 4) :
    (gate2EquivUnitaryFin4 iswap : Matrix (Fin 4) (Fin 4) ℂ) a b =
      if (a = 0 ∧ b = 0) ∨ (a = 3 ∧ b = 3) then 1
      else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then I
      else 0 := by
  rw [← sqisw_sq_eq_iswap, map_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_sqisw]
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    have hR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hne]; exact (Real.sq_sqrt (by norm_num)).symm
    have hC := congrArg ((↑) : ℝ → ℂ) hR
    simpa using hC
  fin_cases a <;> fin_cases b <;>
    simp [sqiswMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination hinv + I ^ 2 * hinv + (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination 2 * I * hinv
  · linear_combination 2 * I * hinv
  · linear_combination hinv + I ^ 2 * hinv + (1 / 2 : ℂ) * Complex.I_sq

private lemma evalMat8_applyISWAPT (q0 q1 : Fin 3) (hne : q0 ≠ q1) (M : Mat8) :
    evalMat8 (applyISWAPT q0 q1 M) =
      mat8OfGate3 (place (wire2 q0 q1 hne) iswap) * evalMat8 M := by
  ext i j
  simp only [evalMat8, Matrix.of_apply, Matrix.mul_apply, mat8OfGate3]
  let i' := flipBit (flipBit i q0) q1
  obtain ⟨hf_oth, hf0, hf1⟩ := flip2_spec q0 q1 hne i
  have hisw_apply (k : Fin 8) :
      (place (wire2 q0 q1 hne) iswap : Matrix _ _ ℂ)
        (bit3EquivFin8.symm i) (bit3EquivFin8.symm k) =
      if bitOf i q0 = bitOf i q1 then
        if k = i then 1 else 0
      else
        if k = i' then I else 0 := by
    rw [place_apply]
    have hnot_range (r : Fin 3) : (¬∃ t, wire2 q0 q1 hne t = r) ↔ (r ≠ q0 ∧ r ≠ q1) := by
      constructor
      · intro h; exact ⟨fun h0 => h ⟨0, by rw [wire2_zero, h0]⟩,
          fun h1 => h ⟨1, by rw [wire2_one, h1]⟩⟩
      · rintro ⟨h0, h1⟩ ⟨t, ht⟩; fin_cases t
        · exact h0 (by simpa [wire2_zero] using ht.symm)
        · exact h1 (by simpa [wire2_one] using ht.symm)
    by_cases hoth : ∀ j : Fin 3, (¬∃ t, wire2 q0 q1 hne t = j) →
        bit3EquivFin8.symm i j = bit3EquivFin8.symm k j
    · rw [ite_eq_left_iff.mpr fun h => absurd hoth h]
      rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_iswap_apply]
      have hbi : bit2EquivFin4 (bit3EquivFin8.symm i ∘ wire2 q0 q1 hne) =
          ⟨(if bitOf i q0 then 2 else 0) + (if bitOf i q1 then 1 else 0), by
            cases bitOf i q0 <;> cases bitOf i q1 <;> decide⟩ := by
        rw [bit2EquivFin4_apply]; simp [wire2_zero, wire2_one, ← bitOf_eq]
      have hbk : bit2EquivFin4 (bit3EquivFin8.symm k ∘ wire2 q0 q1 hne) =
          ⟨(if bitOf k q0 then 2 else 0) + (if bitOf k q1 then 1 else 0), by
            cases bitOf k q0 <;> cases bitOf k q1 <;> decide⟩ := by
        rw [bit2EquivFin4_apply]; simp [wire2_zero, wire2_one, ← bitOf_eq]
      rw [hbi, hbk]
      have hki_iff : k = i ↔ (bitOf k q0 = bitOf i q0 ∧ bitOf k q1 = bitOf i q1) := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · intro ⟨h0, h1⟩; apply bit3EquivFin8.symm.injective; funext r
          by_cases hr0 : r = q0
          · subst hr0; rw [← bitOf_eq, ← bitOf_eq, h0]
          · by_cases hr1 : r = q1
            · subst hr1; rw [← bitOf_eq, ← bitOf_eq, h1]
            · exact (hoth r ((hnot_range r).mpr ⟨hr0, hr1⟩)).symm
      have hki'_iff : k = i' ↔ (bitOf k q0 = !bitOf i q0 ∧ bitOf k q1 = !bitOf i q1) := by
        constructor
        · rintro rfl; exact ⟨by rw [bitOf_eq, bitOf_eq, hf0], by rw [bitOf_eq, bitOf_eq, hf1]⟩
        · intro ⟨h0, h1⟩; apply bit3EquivFin8.symm.injective; funext r
          by_cases hr0 : r = q0
          · subst hr0; rw [hf0, ← bitOf_eq, ← bitOf_eq, h0]
          · by_cases hr1 : r = q1
            · subst hr1; rw [hf1, ← bitOf_eq, ← bitOf_eq, h1]
            · rw [hf_oth r hr0 hr1]; exact (hoth r ((hnot_range r).mpr ⟨hr0, hr1⟩)).symm
      rw [if_congr Iff.rfl (if_congr hki_iff rfl rfl) (if_congr hki'_iff rfl rfl)]
      cases bitOf i q0 <;> cases bitOf i q1 <;> cases bitOf k q0 <;> cases bitOf k q1 <;> simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoth]; symm
      have hki : k ≠ i := fun h => hoth (fun r _ => by rw [h])
      have hki' : k ≠ i' := fun h => hoth (fun r hr => by
        rcases (hnot_range r).mp hr with ⟨hr0, hr1⟩; rw [h, hf_oth r hr0 hr1])
      simp [hki, hki']
  simp_rw [hisw_apply]
  by_cases heq : bitOf i q0 = bitOf i q1
  · simp [heq, applyISWAPT]
  · have hbeq : (bitOf i q0 == bitOf i q1) = false := beq_false_of_ne heq
    simp [heq, hbeq, applyISWAPT, T16.eval_mulI, i']

/-! ### Constant-entry evaluations for the Fig. 5 single-qubit gates -/

private lemma eval_tQ : tQ.eval = (T16.qVal : ℂ) := by
  rw [tQ, T16.eval_ofQA8, QA8.eval_ofQ4]; simp [Q4.eval]

private lemma eval_tQ2 : tQ2.eval = (Real.sqrt 2 : ℂ) := by
  rw [tQ2, T16.eval_ofQA8, QA8.eval_ofQ4]; simp [Q4.eval, qVal_sq]

private lemma eval_tQ3 : tQ3.eval = (Real.sqrt 2 * T16.qVal : ℂ) := by
  have hq3 : T16.qVal ^ 3 = Real.sqrt 2 * T16.qVal := by
    calc T16.qVal ^ 3 = T16.qVal ^ 2 * T16.qVal := by ring
    _ = Real.sqrt 2 * T16.qVal := by rw [qVal_sq]
  rw [tQ3, T16.eval_ofQA8, QA8.eval_ofQ4]; simp [Q4.eval, hq3]

private lemma eval_tIQ2 : tIQ2.eval = I * (Real.sqrt 2 : ℂ) := by
  rw [tIQ2, T16.eval, QA8.eval_zero, QA8.eval_ofQ4]; simp [Q4.eval, qVal_sq, mul_comm]

private lemma eval_tI : tI.eval = I := by
  rw [tI, T16.eval, QA8.eval_zero, QA8.eval_ofQ4, Q4.eval_ofInt]; simp

private lemma eval_tA : tA.eval = (2 * Real.cos (Real.pi / 8) : ℂ) := by
  rw [tA, T16.eval_ofQA8, QA8.eval, Q4.eval_zero, Q4.eval_ofInt]
  simp [T16.alphaVal]

private lemma eval_tB2 : tB2.eval = (2 * Real.sin (Real.pi / 8) : ℂ) := by
  have h : tB2.eval = ((T16.alphaVal * (Real.sqrt 2 - 1) : ℝ) : ℂ) := by
    rw [tB2, T16.eval_ofQA8, QA8.eval, Q4.eval_zero]
    simp only [Q4.eval, qVal_sq]; push_cast; ring
  rw [h, ← two_sin_pi_div_eight]; push_cast; rfl

private lemma eval_tC2 : tC2.eval = (2 * Real.cos (toffoliFig5Angle / 2) : ℂ) := by
  have hR : 2 * Real.sin (Real.pi / 8) + T16.qVal = 2 * Real.cos (toffoliFig5Angle / 2) := by
    rw [two_sin_pi_div_eight, two_cos_half_x]
  rw [tC2, T16.eval_add, eval_tB2, eval_tQ]
  have hC := congrArg ((↑) : ℝ → ℂ) hR
  simpa using hC

private lemma eval_tS2 : tS2.eval = (2 * Real.sin (toffoliFig5Angle / 2) : ℂ) := by
  have hR : 2 * Real.sin (Real.pi / 8) - T16.qVal = 2 * Real.sin (toffoliFig5Angle / 2) := by
    rw [two_sin_pi_div_eight, two_sin_half_x]
  rw [tS2, T16.eval_sub, eval_tB2, eval_tQ]
  have hC := congrArg ((↑) : ℝ → ℂ) hR
  simpa using hC

private lemma eval_tS2t2 :
    tS2t2.eval = (2 * Real.sin ((toffoliFig5Angle + Real.pi / 2) / 2) : ℂ) := by
  have hsin : 2 * Real.sin ((toffoliFig5Angle + Real.pi / 2) / 2) =
      T16.alphaVal * (2 - Real.sqrt 2) := by
    rw [show (toffoliFig5Angle + Real.pi / 2) / 2 = toffoliFig5Angle / 2 + Real.pi / 4 by ring,
      Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hc := two_cos_half_x
    have hs := two_sin_half_x
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 2 / 2) * hs + (Real.sqrt 2 / 2) * hc + T16.alphaVal * hr2
  have hev : tS2t2.eval = ((T16.alphaVal * (2 - Real.sqrt 2) : ℝ) : ℂ) := by
    rw [tS2t2, T16.eval_ofQA8, QA8.eval, Q4.eval_zero]
    simp only [Q4.eval, qVal_sq]; push_cast; ring
  rw [hev, ← hsin]; push_cast; rfl

private lemma eval_tQ3_cos_t2 :
    tQ3.eval = (2 * Real.cos ((toffoliFig5Angle + Real.pi / 2) / 2) : ℂ) := by
  have hcos : 2 * Real.cos ((toffoliFig5Angle + Real.pi / 2) / 2) =
      Real.sqrt 2 * T16.qVal := by
    rw [show (toffoliFig5Angle + Real.pi / 2) / 2 = toffoliFig5Angle / 2 + Real.pi / 4 by ring,
      Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hc := two_cos_half_x
    have hs := two_sin_half_x
    linear_combination (Real.sqrt 2 / 2) * hc - (Real.sqrt 2 / 2) * hs
  rw [eval_tQ3]
  have hC := congrArg ((↑) : ℝ → ℂ) hcos.symm
  simpa using hC

private lemma apply_ry_pi2 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tQ2 tQ2.neg tQ2 tQ2 M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (Real.pi / 2)))) * evalMat8 M := by
  have harg : (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, harg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, T16.eval_neg, eval_tQ2] <;> ring

private lemma apply_ry_pi (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q t0 t1.neg t1 t0 M) =
      ((1 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy Real.pi))) * evalMat8 M := by
  refine evalMat8_applyGate1T q _ 1 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
      t0, t1, T16.eval_zero, T16.eval_ofInt, T16.eval_neg]

private lemma apply_ry_pi4 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tA tB2.neg tB2 tA M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (Real.pi / 4)))) * evalMat8 M := by
  have harg : (Real.pi / 4 : ℝ) / 2 = Real.pi / 8 := by ring
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, harg, T16.eval_neg, eval_tA, eval_tB2]

private lemma apply_ry_mpi4 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tA tB2 tB2.neg tA M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (-(Real.pi / 4))))) * evalMat8 M := by
  have harg : (-(Real.pi / 4) : ℝ) / 2 = -(Real.pi / 8) := by ring
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, harg, T16.eval_neg, eval_tA, eval_tB2]

private lemma apply_ry_m3pi4 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tB2 tA tA.neg tB2 M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (-(3 * Real.pi / 4))))) * evalMat8 M := by
  have harg : (-(3 * Real.pi / 4) : ℝ) / 2 = -(3 * Real.pi / 8) := by ring
  have hc : Real.cos (-(3 * Real.pi / 8)) = Real.sin (Real.pi / 8) := by
    rw [Real.cos_neg, show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring,
      Real.cos_pi_div_two_sub]
  have hs : Real.sin (-(3 * Real.pi / 8)) = -Real.cos (Real.pi / 8) := by
    rw [Real.sin_neg, show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring,
      Real.sin_pi_div_two_sub]
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, harg, hc, hs, T16.eval_neg, eval_tA, eval_tB2]

private lemma apply_ry_t1 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tC2 tS2.neg tS2 tC2 M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy toffoliFig5Angle))) * evalMat8 M := by
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, T16.eval_neg, eval_tC2, eval_tS2]

private lemma apply_ry_t2 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tQ3 tS2t2.neg tS2t2 tQ3 M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (toffoliFig5Angle + Real.pi / 2)))) *
        evalMat8 M := by
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, T16.eval_neg, eval_tQ3_cos_t2, eval_tS2t2]

private lemma apply_ry_t3 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyGate1T q tS2.neg tC2.neg tC2 tS2.neg M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gateRy (toffoliFig5Angle + Real.pi)))) *
        evalMat8 M := by
  have harg : (toffoliFig5Angle + Real.pi) / 2 = toffoliFig5Angle / 2 + Real.pi / 2 := by ring
  have hc : Real.cos (toffoliFig5Angle / 2 + Real.pi / 2) = -Real.sin (toffoliFig5Angle / 2) :=
    Real.cos_add_pi_div_two _
  have hs : Real.sin (toffoliFig5Angle / 2 + Real.pi / 2) = Real.cos (toffoliFig5Angle / 2) :=
    Real.sin_add_pi_div_two _
  refine evalMat8_applyGate1T q _ 2 _ _ _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gateRy, matRy_apply, harg, hc, hs, T16.eval_neg, eval_tC2, eval_tS2]

private lemma apply_pz_pi2 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyDiag1T q t1 tI M) =
      ((1 : ℂ) • mat8OfGate3 (place (wire1 q) (gatePz (Real.pi / 2)))) * evalMat8 M := by
  have hexp : Complex.exp (I * ((Real.pi : ℂ) / 2)) = I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  refine evalMat8_applyDiag1T q _ 1 _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gatePz, matPz_apply, hexp, t1, T16.eval_ofInt, eval_tI]

private lemma apply_pz_mpi2 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyDiag1T q t1 tI.neg M) =
      ((1 : ℂ) • mat8OfGate3 (place (wire1 q) (gatePz (-(Real.pi / 2))))) * evalMat8 M := by
  have hexp : Complex.exp (-(I * ((Real.pi : ℂ) / 2))) = -I := by
    rw [mul_comm I _, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  refine evalMat8_applyDiag1T q _ 1 _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gatePz, matPz_apply, hexp, t1, T16.eval_ofInt, T16.eval_neg,
      eval_tI]

private lemma apply_pz_mpi (q : Fin 3) (M : Mat8) :
    evalMat8 (applyDiag1T q t1 t1.neg M) =
      ((1 : ℂ) • mat8OfGate3 (place (wire1 q) (gatePz (-Real.pi)))) * evalMat8 M := by
  have hexp : Complex.exp (-(I * (Real.pi : ℂ))) = -1 := by
    rw [mul_comm I _, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  refine evalMat8_applyDiag1T q _ 1 _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gatePz, matPz_apply, hexp, t1, T16.eval_ofInt, T16.eval_neg]

private lemma apply_pz_mpi4 (q : Fin 3) (M : Mat8) :
    evalMat8 (applyDiag1T q t2 (tQ2.sub tIQ2) M) =
      ((2 : ℂ) • mat8OfGate3 (place (wire1 q) (gatePz (-(Real.pi / 4))))) * evalMat8 M := by
  have hexp : (2 : ℂ) * Complex.exp (-(I * ((Real.pi : ℂ) / 4))) =
      (Real.sqrt 2 : ℂ) - I * (Real.sqrt 2 : ℂ) := by
    rw [show -(I * ((Real.pi : ℂ) / 4)) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  refine evalMat8_applyDiag1T q _ 2 _ _ M ?_ ?_ ?_ ?_ <;>
    simp [gate1EquivUnitaryFin2_gatePz, matPz_apply, hexp, t2, T16.eval_ofInt, T16.eval_sub,
      eval_tQ2, eval_tIQ2]

/-! ### Theorem 4: Exact 8-`SQiSW` synthesis of the Toffoli gate (`main.tex:167-169, 1396-1433`) -/

/-- The 28-gate Fig. 5 circuit evaluates to the exact 3-qubit Toffoli gate `Gate.toffoli`. -/
theorem toffoliFig5Circuit_matrix : Circuit.matrix toffoliFig5Circuit = Gate.toffoli := by
  let x := toffoliFig5Angle
  let w0 : Fin 1 ↪ Fin 3 := wire1 (0 : Fin 3)
  let w1 : Fin 1 ↪ Fin 3 := wire1 (1 : Fin 3)
  let w2 : Fin 1 ↪ Fin 3 := wire1 (2 : Fin 3)
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  let L : Gate 3 :=
    place w1 (gatePz (Real.pi / 2)) *
    place w0 (gatePz (Real.pi / 2)) *
    place w1 (gateRy (-(3 * Real.pi / 4))) *
    place w0 (gateRy (Real.pi / 4)) *
    place w01 sqisw *
    place w2 (gateRy x) *
    place w0 (gateRy (Real.pi / 2)) *
    place w02 iswap *
    place w2 (gatePz (Real.pi / 2)) *
    place w2 (gateRy (Real.pi / 2)) *
    place w12 sqisw *
    place w1 (gatePz (-(Real.pi / 2))) *
    place w2 (gatePz (Real.pi / 2)) *
    place w1 (gateRy (Real.pi / 2))
  let R : Gate 3 :=
    place w2 (gatePz (Real.pi / 2)) *
    place w0 (gatePz (-(Real.pi / 4))) *
    place w2 (gateRy (-(Real.pi / 4))) *
    place w0 (gateRy Real.pi) *
    place w02 iswap *
    place w2 (gatePz (-Real.pi)) *
    place w2 (gateRy (x + Real.pi)) *
    place w1 (gateRy (Real.pi / 2)) *
    place w12 sqisw *
    place w2 (gateRy (x + Real.pi / 2)) *
    place w1 (gatePz (-Real.pi)) *
    place w12 sqisw
  have hcircuit : Circuit.matrix toffoliFig5Circuit = R * L := by
    have hsq02 : place (wire2 (0 : Fin 3) 2 (by decide)) sqisw *
        place (wire2 (0 : Fin 3) 2 (by decide)) sqisw =
        place (wire2 (0 : Fin 3) 2 (by decide)) iswap := by
      rw [← map_mul, sqisw_sq_eq_iswap]
    simp only [toffoliFig5Circuit, toffoliFig5Template, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, PlacedGate.matrix, R, L, w0, w1, w2, w01, w02, w12, x, mul_assoc]
    simp only [← mul_assoc (place (wire2 (0 : Fin 3) 2 (by decide)) sqisw)]
    rw [hsq02]
    simp only [mul_assoc]
  have hid : evalMat8 idMat8 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [evalMat8, idMat8, t0, t1, T16.eval_zero, T16.eval_ofInt]
  have ht1_ev : t1.eval = 1 := by simpa [t1] using T16.eval_ofInt 1
  have ht2_ev : t2.eval = 2 := by simpa [t2] using T16.eval_ofInt 2
  have htA_ev : tA.eval = (T16.alphaVal : ℂ) := by
    rw [eval_tA]; simp [T16.alphaVal]
  have htB2_ev : tB2.eval = ((T16.alphaVal * (Real.sqrt 2 - 1) : ℝ) : ℂ) := by
    rw [eval_tB2, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, two_sin_pi_div_eight]
  have htC2_ev : tC2.eval = ((T16.alphaVal * (Real.sqrt 2 - 1) + T16.qVal : ℝ) : ℂ) := by
    rw [eval_tC2, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, two_cos_half_x]
  have htS2_ev : tS2.eval = ((T16.alphaVal * (Real.sqrt 2 - 1) - T16.qVal : ℝ) : ℂ) := by
    rw [eval_tS2, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, two_sin_half_x]
  have eval_diagI (q : Fin 3) (M : Mat8) :
      evalMat8 (applyDiagI q M) = evalMat8 (applyDiag1T q t1 tI M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyDiagI, applyDiag1T]
    split_ifs <;> simp [T16.eval_mul, T16.eval_mulI, ht1_ev, eval_tI]
  have eval_diagNegI (q : Fin 3) (M : Mat8) :
      evalMat8 (applyDiagNegI q M) = evalMat8 (applyDiag1T q t1 tI.neg M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyDiagNegI, applyDiag1T]
    split_ifs <;> simp [T16.eval_mul, T16.eval_neg, T16.eval_mulI, ht1_ev, eval_tI]
  have eval_diagZ (q : Fin 3) (M : Mat8) :
      evalMat8 (applyDiagZ q M) = evalMat8 (applyDiag1T q t1 t1.neg M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyDiagZ, applyDiag1T]
    split_ifs <;> simp [T16.eval_mul, T16.eval_neg, ht1_ev]
  have eval_diagMpi4 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyDiagMpi4 q M) = evalMat8 (applyDiag1T q t2 (tQ2.sub tIQ2) M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyDiagMpi4, applyDiag1T]
    split_ifs
    · simp only [T16.eval_sub, T16.eval_mul, T16.eval_mulQ2, T16.eval_mulI, eval_tQ2, eval_tIQ2,
        ← Complex.ofReal_pow, qVal_sq]; ring
    · simp [T16.eval_mul, T16.eval_mul2, ht2_ev]
  have eval_ryPi2 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyPi2T q M) = evalMat8 (applyGate1T q tQ2 tQ2.neg tQ2 tQ2 M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyPi2T, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulQ2, eval_tQ2, ← Complex.ofReal_pow, qVal_sq] <;> ring
  have eval_ryPi (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyPiT q M) = evalMat8 (applyGate1T q t0 t1.neg t1 t0 M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyPiT, applyGate1T]
    split_ifs <;> simp [T16.eval_add, T16.eval_neg, T16.eval_mul, t0, T16.eval_zero, ht1_ev]
  have eval_ryPi4 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyPi4T q M) = evalMat8 (applyGate1T q tA tB2.neg tB2 tA M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyPi4T, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulA, T16.eval_mulB2, htA_ev, htB2_ev, qVal_sq]; ring
  have eval_ryMpi4 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyMpi4T q M) = evalMat8 (applyGate1T q tA tB2 tB2.neg tA M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyMpi4T, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulA, T16.eval_mulB2, htA_ev, htB2_ev, qVal_sq]; ring
  have eval_ryM3pi4 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyM3pi4T q M) = evalMat8 (applyGate1T q tB2 tA tA.neg tB2 M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyM3pi4T, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulA, T16.eval_mulB2, htA_ev, htB2_ev, qVal_sq]; ring
  have eval_ryT1 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyT1 q M) = evalMat8 (applyGate1T q tC2 tS2.neg tS2 tC2 M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyT1, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulC2, T16.eval_mulS2, htC2_ev, htS2_ev, qVal_sq]; ring
  have eval_ryT3 (q : Fin 3) (M : Mat8) :
      evalMat8 (applyRyT3 q M) = evalMat8 (applyGate1T q tS2.neg tC2.neg tC2 tS2.neg M) := by
    ext i j; simp only [evalMat8, Matrix.of_apply, applyRyT3, applyGate1T]
    split_ifs <;> simp only [T16.eval_add, T16.eval_sub, T16.eval_neg, T16.eval_mul,
      T16.eval_mulC2, T16.eval_mulS2, htC2_ev, htS2_ev, qVal_sq] <;> ring
  have hL_eval : evalMat8 leftHalfT = (256 : ℂ) • mat8OfGate3 L := by
    dsimp only [leftHalfT, leftHalf2T, leftHalf1T]
    rw [eval_diagI, apply_pz_pi2, eval_diagI, apply_pz_pi2, eval_ryM3pi4, apply_ry_m3pi4,
      eval_ryPi4, apply_ry_pi4, evalMat8_applySQT (hne := by decide),
      eval_ryT1, apply_ry_t1, eval_ryPi2, apply_ry_pi2, evalMat8_applyISWAPT (hne := by decide),
      eval_diagI, apply_pz_pi2, eval_ryPi2, apply_ry_pi2, evalMat8_applySQT (hne := by decide),
      eval_diagNegI, apply_pz_mpi2, eval_diagI, apply_pz_pi2, eval_ryPi2, apply_ry_pi2,
      hid, mul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, ← mat8OfGate3_mul]
    have h256 : (2 : ℂ) * 2 * 2 * 2 * 2 * 2 * 2 * 2 = 256 := by norm_num
    rw [h256]
    dsimp only [L, w0, w1, w2, w01, w02, w12, x]
    simp only [mul_assoc]
  have hR_eval : evalMat8 rightHalfT = (128 : ℂ) • mat8OfGate3 R := by
    dsimp only [rightHalfT, rightHalf2T, rightHalf1T]
    rw [eval_diagI, apply_pz_pi2, eval_diagMpi4, apply_pz_mpi4, eval_ryMpi4, apply_ry_mpi4,
      eval_ryPi, apply_ry_pi, evalMat8_applyISWAPT (hne := by decide),
      eval_diagZ, apply_pz_mpi, eval_ryT3, apply_ry_t3, eval_ryPi2, apply_ry_pi2,
      evalMat8_applySQT (hne := by decide), apply_ry_t2, eval_diagZ, apply_pz_mpi,
      evalMat8_applySQT (hne := by decide), hid, mul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, ← mat8OfGate3_mul]
    have h128 : (2 : ℂ) * 2 * 2 * 2 * 2 * 2 * 2 = 128 := by norm_num
    rw [h128]
    dsimp only [R, w0, w1, w2, w02, w12, x]
    simp only [mul_assoc]
  have htof_mul (M : Matrix (Fin 8) (Fin 8) ℂ) (i j : Fin 8) :
      (M * mat8OfGate3 Gate.toffoli) i j = M i (tofPerm j) := by
    simp only [Matrix.mul_apply, mat8OfGate3, Matrix.of_apply]
    have htof (a b : Fin 8) :
        (Gate.toffoli : Matrix _ _ ℂ) (bit3EquivFin8.symm a) (bit3EquivFin8.symm b) =
          if a = tofPerm b then 1 else 0 := by
      have h1 : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
            (bit3EquivFin8.symm a) (bit3EquivFin8.symm b) =
          if bit3EquivFin8.symm a =
            Function.update (bit3EquivFin8.symm b) 2
              (bit3EquivFin8.symm b 2 ^^ (bit3EquivFin8.symm b 0 && bit3EquivFin8.symm b 1))
          then 1 else 0 := by
        simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm]
        have hinv : ∀ u v : Fin 3 → Bool,
            (Function.update u 2 (u 2 ^^ (u 0 && u 1)) = v) ↔
            (u = Function.update v 2 (v 2 ^^ (v 0 && v 1))) := by
          intro u v
          constructor <;> rintro rfl <;> funext k <;> fin_cases k <;> simp [Function.update]
        simpa [Function.Involutive.toPerm] using
          (if_congr (hinv (bit3EquivFin8.symm a) (bit3EquivFin8.symm b)) rfl rfl :
            (if Function.update (bit3EquivFin8.symm a) 2
              (bit3EquivFin8.symm a 2 ^^ (bit3EquivFin8.symm a 0 && bit3EquivFin8.symm a 1)) =
              bit3EquivFin8.symm b then (1 : ℂ) else 0) = _)
      rw [h1]
      have hiff : bit3EquivFin8.symm a =
          Function.update (bit3EquivFin8.symm b) 2
            (bit3EquivFin8.symm b 2 ^^ (bit3EquivFin8.symm b 0 && bit3EquivFin8.symm b 1)) ↔
          a = tofPerm b := by
        have hperm : ∀ b : Fin 8,
            bit3EquivFin8.symm (tofPerm b) =
              Function.update (bit3EquivFin8.symm b) 2
                (bit3EquivFin8.symm b 2 ^^ (bit3EquivFin8.symm b 0 && bit3EquivFin8.symm b 1)) := by
          intro b; funext k; fin_cases b <;> fin_cases k <;>
            simp [tofPerm, bit3EquivFin8_symm_apply, Function.update]
        rw [← hperm b]
        exact bit3EquivFin8.symm.injective.eq_iff
      rw [if_congr hiff rfl rfl]
    simp_rw [htof]
    simp
  have hLR : mat8OfGate3 L = star (mat8OfGate3 R) * mat8OfGate3 Gate.toffoli := by
    have hsc : (256 : ℂ) • mat8OfGate3 L =
        (256 : ℂ) • (star (mat8OfGate3 R) * mat8OfGate3 Gate.toffoli) := by
      rw [← hL_eval]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, htof_mul]
      simp only [evalMat8, Matrix.of_apply, fig5_half_split_exact i j, T16.eval_mul2,
        T16.eval_conj]
      have hRij := congrFun (congrFun hR_eval (tofPerm j)) i
      simp only [evalMat8, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hRij
      rw [hRij, star_mul', star_apply]
      have h128star : star (128 : ℂ) = 128 := by simp
      rw [h128star]; ring
    exact smul_right_injective (Matrix (Fin 8) (Fin 8) ℂ) (by norm_num : (256 : ℂ) ≠ 0) hsc
  rw [hcircuit]
  apply mat8OfGate3_injective
  rw [mat8OfGate3_mul, hLR, ← Matrix.mul_assoc, ← mat8OfGate3_star, ← mat8OfGate3_mul]
  have hRR : R * star R = 1 := Subtype.ext (mem_unitaryGroup_iff.mp R.2)
  rw [hRR, mat8OfGate3_one, one_mul]

/-- **Theorem 4 (`main.tex:167-169, 1396-1433`)**: The 3-qubit Toffoli gate can be exactly
synthesized using `8` `SQiSW` gates and single-qubit gates. -/
theorem theorem_4_toffoli_eight_sqisw : SynthesizableByExactSQiSW 3 8 Gate.toffoli := by
  rw [synthesizableByExactSQiSW_iff]
  exact ⟨toffoliFig5Circuit, toffoliFig5Circuit_isSingleOrSQiSW,
    toffoliFig5Circuit_sqiswCount, toffoliFig5Circuit_matrix⟩

/-- Corollary of Theorem 4: the Toffoli gate is synthesizable by at most `8` `SQiSW` gates. -/
theorem theorem_4_toffoli_at_most_eight_sqisw : SynthesizableBySQiSW 3 8 Gate.toffoli := by
  rw [synthesizableBySQiSW_iff]
  exact ⟨toffoliFig5Circuit, toffoliFig5Circuit_isSingleOrSQiSW,
    le_of_eq toffoliFig5Circuit_sqiswCount, toffoliFig5Circuit_matrix⟩

private lemma place_wire1_gatePhase (q : Fin 3) (φ : ℝ) :
    (place (wire1 q) (gatePhase φ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (I * (φ : ℂ)) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  ext y x
  by_cases h2 : y = x
  · subst h2
    simp [place_apply, gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gatePhase, matPhase_apply]
  · simp only [place_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h2, ↓reduceIte,
      mul_zero]
    split_ifs with h1
    · have hne : bit1EquivFin2 (y ∘ wire1 q) ≠ bit1EquivFin2 (x ∘ wire1 q) := by
        intro heq
        have hq : y q = x q := by
          simpa [wire1_apply] using congrFun (congrArg bit1EquivFin2.symm heq) 0
        apply h2; funext j; by_cases hj : j = q
        · exact hj ▸ hq
        · exact h1 j fun ⟨i, hi⟩ => hj (by simpa [wire1_apply] using hi.symm)
      simp [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gatePhase, matPhase_apply, hne]
    · rfl

private lemma place_wire1_gatePz_coe (q : Fin 3) (θ : ℝ) :
    (place (wire1 q) (gatePz θ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) •
        (place (wire1 q) (gateRz θ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  rw [gatePz_eq_gatePhase_mul_gateRz, map_mul, Submonoid.coe_mul,
    place_wire1_gatePhase, Matrix.smul_mul, Matrix.one_mul]

/-- Literally substituting `R_z(θ)` (`gateRz`) into Fig. 5 (`main.tex:1360-1387`) yields the
Toffoli gate multiplied by the global phase `exp(i π / 8)`. -/
theorem toffoliFig5RzCircuit_matrix :
    (Circuit.matrix toffoliFig5RzCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (I * (Real.pi / 8 : ℂ)) •
        (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  have hrel :
      (Circuit.matrix toffoliFig5Circuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
        Complex.exp (-I * (Real.pi / 8 : ℂ)) •
          (Circuit.matrix toffoliFig5RzCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
    simp only [toffoliFig5Circuit, toffoliFig5RzCircuit, toffoliFig5Template,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, Submonoid.coe_mul,
      place_wire1_gatePz_coe, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hinv :
      Complex.exp (I * (Real.pi / 8 : ℂ)) •
        (Circuit.matrix toffoliFig5Circuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      (Circuit.matrix toffoliFig5RzCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
    rw [hrel, smul_smul, ← Complex.exp_add,
      show I * (Real.pi / 8 : ℂ) + -I * (Real.pi / 8 : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  rw [← hinv, toffoliFig5Circuit_matrix]

/-- Because `R_y`, `R_z`, and `SQiSW` all have determinant `1` while `det(Toffoli) = -1`, the
literal `gateRz` Fig. 5 circuit is not literally equal to `Gate.toffoli` without a global phase
adjustment. -/
theorem toffoliFig5RzCircuit_matrix_ne_toffoli :
    Circuit.matrix toffoliFig5RzCircuit ≠ Gate.toffoli := by
  intro heq
  have h00 := congrFun (congrFun (congrArg
    (fun U : Gate 3 => (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) heq)
    (fun _ => false)) (fun _ => false)
  rw [toffoliFig5RzCircuit_matrix, Matrix.smul_apply, smul_eq_mul] at h00
  have htof00 : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (fun _ => false) (fun _ => false) = 1 := by
    simp [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm, Function.Involutive.toPerm]
  rw [htof00, mul_one] at h00
  have hre := congrArg Complex.re h00
  rw [Complex.exp_re] at hre
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Complex.mul_im, zero_add, Complex.one_re] at hre
  have him : ((Real.pi / 8 : ℂ)).re = Real.pi / 8 ∧ ((Real.pi / 8 : ℂ)).im = 0 := by norm_cast
  rw [him.2, neg_zero, Real.exp_zero, one_mul, him.1] at hre
  have hsin : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]

end Papers.arxiv_2412_14828
