module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi
   Weng, Jian Weng, "OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear
   Activation Functions in Recurrent Neural Network", arXiv:2403.00239,
   https://arxiv.org/abs/2403.00239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2403_00239.FixedPoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Activation Function Identities and Fixed-Point Precision Bounds (OPAF §4 & §6.1)

This module formalizes all analytical identities, divide-and-conquer decompositions, local
factorizations, modular cancellation identities, fixed-point ULP error bounds, and symmetry/input
fine-tuning lemmas in Section 4 (and Section 6.1) of Feng, Xia, Xu, Weng, and Weng,
*OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in
Recurrent Neural Network* (`arXiv:2403.00239`).

## Main definitions

* `Papers.arxiv_2403_00239.expLocalA`, `expLocalB`, `expLocalC`: local fixed-point exponential
  terms computed by each party in Algorithm 1 and Algorithm 2 (`main.tex:464-467, 548-550`).
* `Papers.arxiv_2403_00239.expSelectedExponents`, `expTruncApprox`, `expnTruncApprox`: exact
  selected-branch exponents and truncated fixed-point approximations for `F_exp` and `F_expn`.
* `Papers.arxiv_2403_00239.sigmoidApprox`: fine-tuned two-branch sigmoid approximation with
  `ε = 2^(-s)` shift (`main.tex:624-633`, Eq. `equ:SigmoidOpt2`).
* `Papers.arxiv_2403_00239.negx`: zero-overflow signed negation `-(x + 1)` on non-negative
  fixed-point inputs (`main.tex:637-641`).

## Main results

* `Papers.arxiv_2403_00239.rev_piecewise`, `exp_rev_eq_indicator`, `exp_rev_eq_opt`,
  `exp_factorization_two_L`, `exp_factorization_L`, `exp_factorization_zero`: exact §4.1
  exponential decomposition and 2-Mux optimization (`main.tex:389-449`, Eqs. `equ:revsegment0`,
  `equ:Exponent`, `equ:ExponentOpt`).
* `Papers.arxiv_2403_00239.expRstRing_eq_selected`, `exp_trunc_le_floor`,
  `exp_trunc_gt_lower`, `exp_ulp_le_six`: exact modular cancellation in Algorithm 1 and analytical
  proof that `s' ≥ s + 9` achieves max ULP error `≤ 6` on `(-8, 8)` (`main.tex:768-778, 856, 903`).
* `Papers.arxiv_2403_00239.rev_neg_eq`, `exp_rev_neg_eq_indicator`, `exp_rev_neg_eq_opt`,
  `expnRstRing_eq_selected`, `expn_ulp_le_one`: exact §4.2 negative-input exponential identities
  and analytical proof that `s' ≥ s + 12` achieves max ULP error `≤ 1` on `(-8, 0)`
  (`main.tex:492-534, 786-802, 856-858, 904`).
* `Papers.arxiv_2403_00239.sigmoid_piecewise_sirnn`, `sigmoid_piecewise_symmetry`,
  `sigmoid_piecewise_two_branch`, `sigmoidApprox_error_bounds`, `negx_eq_mux_formula`,
  `rev_negx_eq`, `rev_negx_neg`, `msb_negx_eq_one`, `rec_input_in_range`: exact §4.3 sigmoid
  symmetry, `≤ 1/4` ULP fine-tuning error bound, zero-overflow `negx`, and reciprocal range
  guarantee (`main.tex:578-695`).
* `Papers.arxiv_2403_00239.tanh_eq_one_sub_exp_div`, `tanh_eq_two_mul_sigmoid_sub_one`:
  exact §4.4 tanh identities (`main.tex:704-707`).
-/

public section

namespace Papers.arxiv_2403_00239

private theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 :=
  match b with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem zmod2_val_zero_real : ((0 : ZMod 2).val : ℝ) = 0 := by
  simp only [ZMod.val_zero, Nat.cast_zero]

private theorem zmod2_val_one_real : ((1 : ZMod 2).val : ℝ) = 1 := by
  simp only [ZMod.val_one, Nat.cast_one]

/-! ### Section 4.1: Exponential Function Decompositions and Precision Bounds -/

/-- Piecewise reconstruction of `rev(x)` by `wrap` and `msb` (`main.tex:389-416`, Table 2
`tab:sfpcase` and Eq. `equ:revsegment0`). -/
theorem rev_piecewise {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    let w := wrap x₁ x₂
    let m := msb (reconstAdd x₁ x₂)
    rev (reconstAdd x₁ x₂) s =
      if w * m = 1 then
        ((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s
      else if w + m = 1 then
        ((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s
      else
        ((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s := by
  dsimp only
  rw [rev_reconstAdd_eq]
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw <;>
    rcases msb_eq_zero_or_one (reconstAdd x₁ x₂) with hm | hm
  · simp only [hw, hm, zmod2_val_zero_real, zero_mul, add_zero, sub_zero,
      show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, zmod2_val_zero_real, zmod2_val_one_real, zero_mul, one_mul, zero_add,
      sub_zero, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, zmod2_val_zero_real, zmod2_val_one_real, mul_zero, zero_mul, one_mul,
      add_zero, sub_zero, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, zmod2_val_one_real, one_mul, ↓reduceIte]
    ring

/-- Boolean-indicator decomposition of `e^{x'_f}` (`main.tex:420-427`, Eq. `equ:Exponent`). -/
theorem exp_rev_eq_indicator {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    let w := wrap x₁ x₂
    let m := msb (reconstAdd x₁ x₂)
    Real.exp (rev (reconstAdd x₁ x₂) s) =
      Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s) *
          ((w * m).val : ℝ) +
        Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) *
          ((w + m).val : ℝ) +
        Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s) *
          ((w * m + w + m + 1).val : ℝ) := by
  dsimp only
  rw [rev_piecewise]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw <;>
    rcases msb_eq_zero_or_one (reconstAdd x₁ x₂) with hm | hm
  · simp only [hw, hm, mul_zero, add_zero, zero_add, zmod2_val_zero_real, zmod2_val_one_real,
      mul_one, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, zero_add, h11, zmod2_val_zero_real, zmod2_val_one_real,
      mul_zero, mul_one, add_zero, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, mul_zero, add_zero, zero_add, h11, zmod2_val_zero_real, zmod2_val_one_real,
      mul_one, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, h11, zero_add, zmod2_val_zero_real, zmod2_val_one_real,
      mul_zero, mul_one, add_zero, ↓reduceIte]

/-- Optimized 2-Mux decomposition of `e^{x'_f}` (`main.tex:431-438`, Eq. `equ:ExponentOpt`),
equivalent to Eq. `equ:Exponent` while saving one invocation of `F_Mux`. -/
theorem exp_rev_eq_opt {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    let w := wrap x₁ x₂
    let m := msb (reconstAdd x₁ x₂)
    Real.exp (rev (reconstAdd x₁ x₂) s) =
      (Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s) -
          Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s)) * ((w * m).val : ℝ) +
        (Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) -
          Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s)) * ((w + m).val : ℝ) +
        Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s) := by
  dsimp only
  rw [rev_piecewise]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw <;>
    rcases msb_eq_zero_or_one (reconstAdd x₁ x₂) with hm | hm
  · simp only [hw, hm, mul_zero, add_zero, zero_add, zmod2_val_zero_real,
      show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  · simp only [hw, hm, zero_add, zmod2_val_zero_real, zmod2_val_one_real,
      mul_zero, mul_one, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    ring
  · simp only [hw, hm, mul_zero, add_zero, zmod2_val_zero_real, zmod2_val_one_real,
      mul_one, zero_add, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    ring
  · simp only [hw, hm, h11, zmod2_val_zero_real, zmod2_val_one_real,
      mul_zero, mul_one, add_zero, ↓reduceIte]
    ring

/-- First divide-and-conquer local factorization (`main.tex:446`):
`e^{([x]_1 + [x]_2 - 2L) / 2^s} = e^{([x]_1 - L) / 2^s} * e^{([x]_2 - L) / 2^s}`. -/
theorem exp_factorization_two_L {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s) =
      Real.exp (((x₁.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) *
        Real.exp (((x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Second divide-and-conquer local factorization (`main.tex:447`):
`e^{([x]_1 + [x]_2 - L) / 2^s} = e^{([x]_1 - L/2) / 2^s} * e^{([x]_2 - L/2) / 2^s}`. -/
theorem exp_factorization_L {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) =
      Real.exp (((x₁.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s) *
        Real.exp (((x₂.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Third divide-and-conquer local factorization (`main.tex:448`):
`e^{([x]_1 + [x]_2) / 2^s} = e^{[x]_1 / 2^s} * e^{[x]_2 / 2^s}`. -/
theorem exp_factorization_zero {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ)) / (2 : ℝ) ^ s) =
      Real.exp ((x₁.val : ℝ) / (2 : ℝ) ^ s) * Real.exp ((x₂.val : ℝ) / (2 : ℝ) ^ s) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Local fixed-point exponential `a_i = Fix(e^{[x]_i / 2^s}, s')` in `ZMod (2 ^ n)`
(`main.tex:465`). -/
noncomputable def expLocalA (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) : ZMod (2 ^ n) :=
  fix n (Real.exp ((xi.val : ℝ) / (2 : ℝ) ^ s)) s'

/-- Local fixed-point exponential `b_i = Fix(e^{([x]_i - L/2) / 2^s}, s')` in `ZMod (2 ^ n)`
(`main.tex:466, 549`). -/
noncomputable def expLocalB (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) : ZMod (2 ^ n) :=
  fix n (Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s)) s'

/-- Local fixed-point exponential `c_i = Fix(e^{([x]_i - L) / 2^s}, s')` in `ZMod (2 ^ n)`
(`main.tex:467, 550`). -/
noncomputable def expLocalC (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) : ZMod (2 ^ n) :=
  fix n (Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)) s'

/-- Semantic characterization of `expLocalA`. -/
theorem expLocalA_eq (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) :
    expLocalA l n s s' xi = fix n (Real.exp ((xi.val : ℝ) / (2 : ℝ) ^ s)) s' := by rfl

/-- Semantic characterization of `expLocalB`. -/
theorem expLocalB_eq (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) :
    expLocalB l n s s' xi =
      fix n (Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s)) s' := by rfl

/-- Semantic characterization of `expLocalC`. -/
theorem expLocalC_eq (l n : ℕ) (s s' : ℤ) (xi : ZMod (2 ^ l)) :
    expLocalC l n s s' xi =
      fix n (Real.exp (((xi.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)) s' := by rfl

/-- Exact modular cancellation in Algorithm 1 Steps 6–9 (`main.tex:472-478`): in any ring `R`,
computing `t1 = (w ⊕ m) ? (b' - a') : 0`, `t2 = (w & m) ? (c' - a') : 0`, and
`rst = t1 + t2 + a'` exactly cancels `a'` in the first two branches and selects `c'`, `b'`, or
`a'` according to `(wrap, msb)`. -/
theorem expRstRing_eq_selected {R : Type*} [Ring R] (w m : ZMod 2) (a' b' c' : R) :
    (if w + m = 1 then b' - a' else 0) + (if w * m = 1 then c' - a' else 0) + a' =
      if w * m = 1 then c' else if w + m = 1 then b' else a' := by
  rcases zmod2_cases w with rfl | rfl <;> rcases zmod2_cases m with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

/-- Selected-branch real exponents `(u₁, u₂)` for Algorithm 1 (`main.tex:443-449, 464-478`). -/
noncomputable def expSelectedExponents {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) : ℝ × ℝ :=
  let w := wrap x₁ x₂
  let m := msb (reconstAdd x₁ x₂)
  if w * m = 1 then
    (((x₁.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s, ((x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)
  else if w + m = 1 then
    (((x₁.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s,
      ((x₂.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s)
  else
    ((x₁.val : ℝ) / (2 : ℝ) ^ s, (x₂.val : ℝ) / (2 : ℝ) ^ s)

/-- Semantic characterization of `expSelectedExponents`. -/
theorem expSelectedExponents_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    expSelectedExponents x₁ x₂ s =
      let w := wrap x₁ x₂
      let m := msb (reconstAdd x₁ x₂)
      if w * m = 1 then
        (((x₁.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s, ((x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)
      else if w + m = 1 then
        (((x₁.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s,
          ((x₂.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s)
      else
        ((x₁.val : ℝ) / (2 : ℝ) ^ s, (x₂.val : ℝ) / (2 : ℝ) ^ s) := by rfl

/-- The selected-branch exponents in Algorithm 1 sum exactly to `rev(x)`. -/
theorem expSelectedExponents_sum {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    (expSelectedExponents x₁ x₂ s).1 + (expSelectedExponents x₁ x₂ s).2 =
      rev (reconstAdd x₁ x₂) s := by
  unfold expSelectedExponents
  dsimp only
  rw [rev_piecewise]
  split_ifs <;> ring

/-- Exact non-wrapped fixed-point truncated output of Algorithm 1 (Steps 1–10) for scale `s` and
intermediate scale `s'`: `⌊(⌊e^{u₁} * 2^{s'}⌋ * ⌊e^{u₂} * 2^{s'}⌋) / 2^{2s' - s}⌋`. -/
noncomputable def expTruncApprox {l : ℕ} (s s' : ℕ) (x₁ x₂ : ZMod (2 ^ l)) : ℕ :=
  let u := expSelectedExponents x₁ x₂ (s : ℤ)
  let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
  let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
  (k₁ * k₂) / 2 ^ (2 * s' - s)

/-- Semantic characterization of `expTruncApprox`. -/
theorem expTruncApprox_eq {l : ℕ} (s s' : ℕ) (x₁ x₂ : ZMod (2 ^ l)) :
    expTruncApprox s s' x₁ x₂ =
      let u := expSelectedExponents x₁ x₂ (s : ℤ)
      (⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat) /
        2 ^ (2 * s' - s) := by rfl

/-- Core truncation upper bound: for any two real exponents `u₁, u₂` and `s ≤ s'`, the truncated
fixed-point product never exceeds `⌊e^{u₁ + u₂} * 2^s⌋`. -/
private theorem trunc_prod_le_floor (s s' : ℕ) (hs : s ≤ s') (u₁ u₂ : ℝ) :
    let k₁ := ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat
    let k₂ := ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat
    (((k₁ * k₂) / 2 ^ (2 * s' - s) : ℕ) : ℤ) ≤ ⌊Real.exp (u₁ + u₂) * (2 : ℝ) ^ s⌋ := by
  dsimp only
  apply Int.le_floor.mpr
  have h1nn : 0 ≤ ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2nn : 0 ≤ ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have hk1 : ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) ≤ Real.exp u₁ * (2 : ℝ) ^ s' := by
    have h := Int.floor_le (Real.exp u₁ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h1nn, Int.cast_natCast] at h
  have hk2 : ((⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) ≤ Real.exp u₂ * (2 : ℝ) ^ s' := by
    have h := Int.floor_le (Real.exp u₂ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h2nn, Int.cast_natCast] at h
  have hdiv : (((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat *
      ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat) / 2 ^ (2 * s' - s) : ℕ) : ℝ) ≤
      ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ) * (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ)) /
        (2 : ℝ) ^ (2 * s' - s) := by
    have hd : (0 : ℝ) < (2 : ℝ) ^ (2 * s' - s) := by positivity
    rw [le_div_iff₀ hd]
    have hnat := Nat.div_mul_le_self
      (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat)
      (2 ^ (2 * s' - s))
    exact_mod_cast hnat
  have hprod : (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ) *
      (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ) ≤
      Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s') := by
    calc (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ) * (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ)
        ≤ (Real.exp u₁ * (2 : ℝ) ^ s') * (Real.exp u₂ * (2 : ℝ) ^ s') :=
          mul_le_mul hk1 hk2 (by positivity) (by positivity)
      _ = (Real.exp u₁ * Real.exp u₂) * ((2 : ℝ) ^ s' * (2 : ℝ) ^ s') := by ring
      _ = Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s') := by
          rw [← Real.exp_add, ← pow_add, ← two_mul]
  have hpow : (2 : ℝ) ^ (2 * s') = (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s' - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hd : (0 : ℝ) < (2 : ℝ) ^ (2 * s' - s) := by positivity
  calc (((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat *
          ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat) / 2 ^ (2 * s' - s) : ℕ) : ℝ)
      ≤ ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ) * (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ)) /
          (2 : ℝ) ^ (2 * s' - s) := hdiv
    _ ≤ (Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s')) / (2 : ℝ) ^ (2 * s' - s) :=
        div_le_div_of_nonneg_right hprod (le_of_lt hd)
    _ = Real.exp (u₁ + u₂) * (2 : ℝ) ^ s := by
        rw [hpow]
        field_simp

/-- Core truncation lower bound: for any two real exponents `u₁, u₂` and `s ≤ s'`, the truncated
fixed-point product exceeds `e^{u₁ + u₂} * 2^s - (e^{u₁} + e^{u₂}) / 2^{s' - s} - 1`. -/
private theorem trunc_prod_gt_lower (s s' : ℕ) (hs : s ≤ s') (u₁ u₂ : ℝ) :
    let k₁ := ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat
    let k₂ := ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat
    Real.exp (u₁ + u₂) * (2 : ℝ) ^ s - (Real.exp u₁ + Real.exp u₂) / (2 : ℝ) ^ (s' - s) - 1 <
      (((k₁ * k₂) / 2 ^ (2 * s' - s) : ℕ) : ℝ) := by
  dsimp only
  have h1nn : 0 ≤ ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2nn : 0 ≤ ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have hk1 : Real.exp u₁ * (2 : ℝ) ^ s' - 1 <
      ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) := by
    have h := Int.sub_one_lt_floor (Real.exp u₁ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h1nn, Int.cast_natCast] at h
  have hk2 : Real.exp u₂ * (2 : ℝ) ^ s' - 1 <
      ((⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) := by
    have h := Int.sub_one_lt_floor (Real.exp u₂ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h2nn, Int.cast_natCast] at h
  set a₁ : ℝ := (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ)
  set a₂ : ℝ := (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ)
  set f₁ : ℝ := Real.exp u₁ * (2 : ℝ) ^ s'
  set f₂ : ℝ := Real.exp u₂ * (2 : ℝ) ^ s'
  have hprod : f₁ * f₂ - (f₁ + f₂) < a₁ * a₂ := by
    have h1le : a₁ ≤ f₁ := by
      have h := Int.floor_le (Real.exp u₁ * (2 : ℝ) ^ s')
      rwa [← Int.toNat_of_nonneg h1nn, Int.cast_natCast] at h
    have h2le : a₂ ≤ f₂ := by
      have h := Int.floor_le (Real.exp u₂ * (2 : ℝ) ^ s')
      rwa [← Int.toNat_of_nonneg h2nn, Int.cast_natCast] at h
    have hgap1 : f₁ - a₁ < 1 := by linarith
    have hgap2 : f₂ - a₂ < 1 := by linarith
    have ha1_nn : 0 ≤ a₁ := by positivity
    have hf2_pos : 0 < f₂ := by positivity
    have hident : f₁ * f₂ - a₁ * a₂ = (f₁ - a₁) * f₂ + a₁ * (f₂ - a₂) := by ring
    have hlt1 : (f₁ - a₁) * f₂ < 1 * f₂ := mul_lt_mul_of_pos_right hgap1 hf2_pos
    have hle2 : a₁ * (f₂ - a₂) ≤ f₁ * 1 := by
      have hgap2_nn : 0 ≤ f₂ - a₂ := by linarith
      exact mul_le_mul h1le (le_of_lt hgap2) hgap2_nn (by positivity)
    linarith
  have hd : (0 : ℝ) < (2 : ℝ) ^ (2 * s' - s) := by positivity
  have hdiv_gt : (a₁ * a₂) / (2 : ℝ) ^ (2 * s' - s) - 1 <
      (((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat *
        ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat) / 2 ^ (2 * s' - s) : ℕ) : ℝ) := by
    have hnat : ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat <
        ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat *
          ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat) / 2 ^ (2 * s' - s) + 1) * 2 ^ (2 * s' - s) := by
      have hdm := Nat.div_add_mod
        (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat)
        (2 ^ (2 * s' - s))
      have hrem := Nat.mod_lt
        (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat)
        (by positivity : 0 < 2 ^ (2 * s' - s))
      rw [add_mul, one_mul, mul_comm _ (2 ^ (2 * s' - s))]
      omega
    have hreal : a₁ * a₂ <
        ((((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat *
          ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat) / 2 ^ (2 * s' - s) : ℕ) : ℝ) + 1) *
          (2 : ℝ) ^ (2 * s' - s) := by
      dsimp only [a₁, a₂]
      exact_mod_cast hnat
    have hlt := (div_lt_iff₀ hd).mpr hreal
    linarith
  have hpow1 : (2 : ℝ) ^ (2 * s') = (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s' - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (2 : ℝ) ^ (2 * s' - s) = (2 : ℝ) ^ s' * (2 : ℝ) ^ (s' - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hrew : (f₁ * f₂ - (f₁ + f₂)) / (2 : ℝ) ^ (2 * s' - s) =
      Real.exp (u₁ + u₂) * (2 : ℝ) ^ s - (Real.exp u₁ + Real.exp u₂) / (2 : ℝ) ^ (s' - s) := by
    have hmul : f₁ * f₂ = Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s') := by
      dsimp only [f₁, f₂]
      rw [Real.exp_add]
      have : (2 : ℝ) ^ (2 * s') = (2 : ℝ) ^ s' * (2 : ℝ) ^ s' := by
        rw [← pow_add, ← two_mul]
      rw [this]
      ring
    have hadd : f₁ + f₂ = (Real.exp u₁ + Real.exp u₂) * (2 : ℝ) ^ s' := by
      dsimp only [f₁, f₂]
      ring
    rw [sub_div, hmul, hadd, hpow1, hpow2]
    field_simp
  have hlt_div : (f₁ * f₂ - (f₁ + f₂)) / (2 : ℝ) ^ (2 * s' - s) <
      (a₁ * a₂) / (2 : ℝ) ^ (2 * s' - s) :=
    div_lt_div_of_pos_right hprod hd
  linarith

/-- Algorithm 1 truncation upper bound: `expTruncApprox s s' x₁ x₂ ≤ ⌊e^{rev(x)} * 2^s⌋`. -/
theorem exp_trunc_le_floor {l : ℕ} (s s' : ℕ) (hs : s ≤ s') (x₁ x₂ : ZMod (2 ^ l)) :
    (expTruncApprox s s' x₁ x₂ : ℤ) ≤
      ⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ := by
  unfold expTruncApprox
  rw [← expSelectedExponents_sum x₁ x₂ (s : ℤ)]
  exact trunc_prod_le_floor s s' hs _ _

/-- Algorithm 1 truncation lower bound:
`e^{rev(x)} * 2^s - (e^{u₁} + e^{u₂}) / 2^{s' - s} - 1 < expTruncApprox s s' x₁ x₂`. -/
theorem exp_trunc_gt_lower {l : ℕ} (s s' : ℕ) (hs : s ≤ s') (x₁ x₂ : ZMod (2 ^ l)) :
    let u := expSelectedExponents x₁ x₂ (s : ℤ)
    Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s -
        (Real.exp u.1 + Real.exp u.2) / (2 : ℝ) ^ (s' - s) - 1 <
      (expTruncApprox s s' x₁ x₂ : ℝ) := by
  dsimp only
  unfold expTruncApprox
  rw [← expSelectedExponents_sum x₁ x₂ (s : ℤ)]
  exact trunc_prod_gt_lower s s' hs _ _

/-- Numerical bound `e^8 < 2982` proved from Mathlib's `Real.exp_one_lt_d9`. -/
private theorem exp_eight_lt : Real.exp 8 < 2982 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h8]
  calc (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 := by
        gcongr
    _ < 2982 := by norm_num

/-- Convexity bound for exponential sums: if `u₁ ≤ B`, `u₂ ≤ B`, and `u₁ + u₂ ≤ B` (with `0 ≤ B`),
then `e^{u₁} + e^{u₂} ≤ e^B + 1`. -/
private theorem exp_add_exp_le_of_sum_le {u₁ u₂ B : ℝ} (hB : 0 ≤ B)
    (h1 : u₁ ≤ B) (h2 : u₂ ≤ B) (hsum : u₁ + u₂ ≤ B) :
    Real.exp u₁ + Real.exp u₂ ≤ Real.exp B + 1 := by
  have hmul : (Real.exp B - Real.exp u₁) * (Real.exp B - Real.exp u₂) ≥ 0 := by
    apply mul_nonneg <;> linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have hprod : Real.exp u₁ * Real.exp u₂ ≤ Real.exp B := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum
  have hexpB : 1 ≤ Real.exp B := Real.one_le_exp hB
  nlinarith [Real.exp_pos u₁, Real.exp_pos u₂, Real.exp_pos B]

/-- Selected-branch exponential sum bound for 4-bit integer width (`l = s + 4`): in every branch of
Algorithm 1, `e^{u₁} + e^{u₂} ≤ e^8 + 1 < 2983`. -/
theorem expSelectedExponents_exp_sum_lt (s : ℕ) (x₁ x₂ : ZMod (2 ^ (s + 4))) :
    let u := expSelectedExponents x₁ x₂ (s : ℤ)
    Real.exp u.1 + Real.exp u.2 < 2983 := by
  dsimp only
  have hL : (2 ^ (s + 4) : ℝ) = 16 * (2 : ℝ) ^ s := by
    rw [pow_add]
    norm_num
    ring
  have hpow : (2 : ℝ) ^ (s : ℤ) = (2 : ℝ) ^ s := zpow_natCast 2 s
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hx1 : (x₁.val : ℝ) < 16 * (2 : ℝ) ^ s := by
    have h : (x₁.val : ℝ) < (2 ^ (s + 4) : ℝ) := by exact_mod_cast x₁.val_lt
    linarith
  have hx2 : (x₂.val : ℝ) < 16 * (2 : ℝ) ^ s := by
    have h : (x₂.val : ℝ) < (2 ^ (s + 4) : ℝ) := by exact_mod_cast x₂.val_lt
    linarith
  have hrev_lt : rev (reconstAdd x₁ x₂) (s : ℤ) < 8 := by
    have hb := (sfp_bounds (l := s + 4) (by omega) (reconstAdd x₁ x₂)).2
    have h2 : ((2 ^ (s + 4 - 1) : ℤ) : ℝ) = 8 * (2 : ℝ) ^ s := by
      have : s + 4 - 1 = s + 3 := by omega
      rw [this]
      push_cast
      rw [pow_add]
      norm_num
      ring
    rw [rev_eq_sfp_div, hpow, div_lt_iff₀ h2s]
    have hb' : (sfp (reconstAdd x₁ x₂) : ℝ) < ((2 ^ (s + 4 - 1) : ℤ) : ℝ) := by exact_mod_cast hb
    linarith
  have hsum : (expSelectedExponents x₁ x₂ (s : ℤ)).1 +
      (expSelectedExponents x₁ x₂ (s : ℤ)).2 = rev (reconstAdd x₁ x₂) (s : ℤ) :=
    expSelectedExponents_sum x₁ x₂ (s : ℤ)
  have hcase00 : wrap x₁ x₂ * msb (reconstAdd x₁ x₂) ≠ 1 →
      wrap x₁ x₂ + msb (reconstAdd x₁ x₂) ≠ 1 →
      (x₁.val : ℝ) + (x₂.val : ℝ) < 8 * (2 : ℝ) ^ s := by
    intro h1 h2
    have hw0 : wrap x₁ x₂ = 0 := by
      rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw
      · exact hw
      · rcases msb_eq_zero_or_one (reconstAdd x₁ x₂) with hm | hm
        · exact absurd (by simp [hw, hm]) h2
        · exact absurd (by simp [hw, hm]) h1
    have hm0 : msb (reconstAdd x₁ x₂) = 0 := by
      rcases msb_eq_zero_or_one (reconstAdd x₁ x₂) with hm | hm
      · exact hm
      · rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw
        · exact absurd (by simp [hw, hm]) h2
        · exact absurd (by simp [hw, hm]) h1
    have hv : ((reconstAdd x₁ x₂).val : ℤ) = (x₁.val : ℤ) + (x₂.val : ℤ) := by
      have h := reconstAdd_val_eq x₁ x₂
      simp only [hw0, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero] at h
      exact h
    have hmsb_lt : (reconstAdd x₁ x₂).val < 2 ^ (s + 3) := by
      have := (msb_eq_zero_iff (reconstAdd x₁ x₂)).mp hm0
      simpa using this
    have hcast : ((reconstAdd x₁ x₂).val : ℝ) < 8 * (2 : ℝ) ^ s := by
      have h : ((reconstAdd x₁ x₂).val : ℝ) < ((2 ^ (s + 3) : ℕ) : ℝ) := by exact_mod_cast hmsb_lt
      have h23 : ((2 ^ (s + 3) : ℕ) : ℝ) = 8 * (2 : ℝ) ^ s := by
        push_cast
        rw [pow_add]
        norm_num
        ring
      linarith
    have hv' : ((reconstAdd x₁ x₂).val : ℝ) = (x₁.val : ℝ) + (x₂.val : ℝ) := by
      exact_mod_cast hv
    linarith
  have hu1_le : (expSelectedExponents x₁ x₂ (s : ℤ)).1 ≤ 8 := by
    unfold expSelectedExponents
    dsimp only
    split_ifs with h1 h2
    · rw [hpow, hL, div_le_iff₀ h2s]
      linarith
    · rw [hpow, hL, div_le_iff₀ h2s]
      linarith
    · have h12 := hcase00 h1 h2
      have hx2_nn : (0 : ℝ) ≤ x₂.val := Nat.cast_nonneg _
      rw [hpow, div_le_iff₀ h2s]
      linarith
  have hu2_le : (expSelectedExponents x₁ x₂ (s : ℤ)).2 ≤ 8 := by
    unfold expSelectedExponents
    dsimp only
    split_ifs with h1 h2
    · rw [hpow, hL, div_le_iff₀ h2s]
      linarith
    · rw [hpow, hL, div_le_iff₀ h2s]
      linarith
    · have h12 := hcase00 h1 h2
      have hx1_nn : (0 : ℝ) ≤ x₁.val := Nat.cast_nonneg _
      rw [hpow, div_le_iff₀ h2s]
      linarith
  have hle := exp_add_exp_le_of_sum_le (B := 8) (by norm_num) hu1_le hu2_le (by linarith)
  linarith [exp_eight_lt]

/-- Analytical verification of the Table 4 & Table 5 max ULP error bound for `F_exp`
(`main.tex:768-778, 856, 903`): with 4-bit integer width (`l = s + 4`) and `s' ≥ s + 9`,
Algorithm 1 has integer ULP error at most `6` for every `s : ℕ` and every input sharing
`([x]_1, [x]_2)`. -/
theorem exp_ulp_le_six (s s' : ℕ) (hs' : s + 9 ≤ s') (x₁ x₂ : ZMod (2 ^ (s + 4))) :
    Int.natAbs (⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expTruncApprox s s' x₁ x₂ : ℤ)) ≤ 6 := by
  have hs : s ≤ s' := by omega
  have hle := exp_trunc_le_floor s s' hs x₁ x₂
  have hgt := exp_trunc_gt_lower s s' hs x₁ x₂
  have hexp := expSelectedExponents_exp_sum_lt s x₁ x₂
  dsimp only at hgt hexp
  have hpow : (512 : ℝ) ≤ (2 : ℝ) ^ (s' - s) := by
    have h9 : (2 : ℝ) ^ 9 ≤ (2 : ℝ) ^ (s' - s) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h9
    exact h9
  have hdelta : (Real.exp (expSelectedExponents x₁ x₂ (s : ℤ)).1 +
      Real.exp (expSelectedExponents x₁ x₂ (s : ℤ)).2) / (2 : ℝ) ^ (s' - s) < 6 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfl : (⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ : ℝ) ≤
      Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s :=
    Int.floor_le _
  have hdiff_lt : ((⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expTruncApprox s s' x₁ x₂ : ℤ) : ℤ) : ℝ) < 7 := by
    push_cast
    linarith
  have hdiff_lt_int : ⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expTruncApprox s s' x₁ x₂ : ℤ) < 7 := by
    exact_mod_cast hdiff_lt
  omega

/-! ### Section 4.2: Exponential Function with Negative Input Only -/

/-- Exact reconstruction of `rev(x)` when `msb(x) = 1` (`main.tex:492-514`, Table 3 `tab:sfpcase2`
and Eq. `equ:rev2`). -/
theorem rev_neg_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ)
    (hmsb : msb (reconstAdd x₁ x₂) = 1) :
    rev (reconstAdd x₁ x₂) s =
      ((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ) -
        ((wrap x₁ x₂).val : ℝ) * (2 ^ l : ℝ)) / (2 : ℝ) ^ s := by
  rw [rev_reconstAdd_eq, hmsb, zmod2_val_one_real, one_mul]
  ring

/-- Indicator decomposition of `e^{x'_f}` for negative inputs (`main.tex:518-524`,
Eq. `equ:Exponentn`). -/
theorem exp_rev_neg_eq_indicator {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ)
    (hmsb : msb (reconstAdd x₁ x₂) = 1) :
    let w := wrap x₁ x₂
    Real.exp (rev (reconstAdd x₁ x₂) s) =
      Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s) * (w.val : ℝ) +
        Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) *
          ((w + 1).val : ℝ) := by
  dsimp only
  rw [rev_neg_eq x₁ x₂ s hmsb]
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw
  · simp only [hw, zero_add, zmod2_val_zero_real, zmod2_val_one_real,
      zero_mul, mul_zero, mul_one, sub_zero]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [hw, h11, zmod2_val_zero_real, zmod2_val_one_real,
      one_mul, mul_zero, mul_one, add_zero]
    congr 1
    ring

/-- Optimized 1-Mux decomposition of `e^{x'_f}` for negative inputs (`main.tex:528-534`,
Eq. `equ:ExponentnOpt`). -/
theorem exp_rev_neg_eq_opt {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ)
    (hmsb : msb (reconstAdd x₁ x₂) = 1) :
    let w := wrap x₁ x₂
    Real.exp (rev (reconstAdd x₁ x₂) s) =
      (Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - 2 * (2 ^ l : ℝ)) / (2 : ℝ) ^ s) -
          Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)) * (w.val : ℝ) +
        Real.exp (((x₁.val : ℝ) + (x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s) := by
  dsimp only
  rw [rev_neg_eq x₁ x₂ s hmsb]
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw
  · simp only [hw, zmod2_val_zero_real, zero_mul, mul_zero, zero_add, sub_zero]
  · simp only [hw, zmod2_val_one_real, one_mul, mul_one, sub_add_cancel]
    congr 1
    ring

/-- Exact modular cancellation in Algorithm 2 Steps 5–7 (`main.tex:554-556`): in any ring `R`,
`((w = 1) ? (b' - a') : 0) + a'` equals `b'` if `w = 1` and `a'` if `w = 0`. -/
theorem expnRstRing_eq_selected {R : Type*} [Ring R] (w : ZMod 2) (a' b' : R) :
    (if w = 1 then b' - a' else 0) + a' = if w = 1 then b' else a' := by
  split_ifs <;> abel

/-- Selected-branch exponents for Algorithm 2 (`F_expn`, `main.tex:548-556`). -/
noncomputable def expnSelectedExponents {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) : ℝ × ℝ :=
  if wrap x₁ x₂ = 1 then
    (((x₁.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s, ((x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)
  else
    (((x₁.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s,
      ((x₂.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s)

/-- Semantic characterization of `expnSelectedExponents`. -/
theorem expnSelectedExponents_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    expnSelectedExponents x₁ x₂ s =
      if wrap x₁ x₂ = 1 then
        (((x₁.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s, ((x₂.val : ℝ) - (2 ^ l : ℝ)) / (2 : ℝ) ^ s)
      else
        (((x₁.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s,
          ((x₂.val : ℝ) - (2 ^ l : ℝ) / 2) / (2 : ℝ) ^ s) := by rfl

/-- When `msb(x) = 1`, Algorithm 2's selected exponents coincide with Algorithm 1's and sum to
`rev(x)`. -/
theorem expnSelectedExponents_eq_exp {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ)
    (hmsb : msb (reconstAdd x₁ x₂) = 1) :
    expnSelectedExponents x₁ x₂ s = expSelectedExponents x₁ x₂ s := by
  unfold expnSelectedExponents expSelectedExponents
  rcases wrap_eq_zero_or_one x₁ x₂ with hw | hw <;> simp [hw, hmsb]

/-- Exact non-wrapped fixed-point truncated output of Algorithm 2 (Steps 1–8) for scale `s` and
intermediate scale `s'`. -/
noncomputable def expnTruncApprox {l : ℕ} (s s' : ℕ) (x₁ x₂ : ZMod (2 ^ l)) : ℕ :=
  let u := expnSelectedExponents x₁ x₂ (s : ℤ)
  let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
  let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
  (k₁ * k₂) / 2 ^ (2 * s' - s)

/-- Semantic characterization of `expnTruncApprox`. -/
theorem expnTruncApprox_eq {l : ℕ} (s s' : ℕ) (x₁ x₂ : ZMod (2 ^ l)) :
    expnTruncApprox s s' x₁ x₂ =
      let u := expnSelectedExponents x₁ x₂ (s : ℤ)
      (⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat) /
        2 ^ (2 * s' - s) := by rfl

/-- Analytical verification of the Table 4 & Table 5 max ULP error bound for `F_expn`
(`main.tex:786-802, 856-858, 904`): with 4-bit integer width (`l = s + 4`), negative input
(`msb(x) = 1`), and `s' ≥ s + 12`, Algorithm 2 has integer ULP error at most `1` for every
`s : ℕ` and every input sharing `([x]_1, [x]_2)`. -/
theorem expn_ulp_le_one (s s' : ℕ) (hs' : s + 12 ≤ s') (x₁ x₂ : ZMod (2 ^ (s + 4)))
    (hmsb : msb (reconstAdd x₁ x₂) = 1) :
    Int.natAbs (⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expnTruncApprox s s' x₁ x₂ : ℤ)) ≤ 1 := by
  have hs : s ≤ s' := by omega
  have heq : expnTruncApprox s s' x₁ x₂ = expTruncApprox s s' x₁ x₂ := by
    unfold expnTruncApprox expTruncApprox
    rw [expnSelectedExponents_eq_exp x₁ x₂ (s : ℤ) hmsb]
  rw [heq]
  have hle := exp_trunc_le_floor s s' hs x₁ x₂
  have hgt := exp_trunc_gt_lower s s' hs x₁ x₂
  have hexp := expSelectedExponents_exp_sum_lt s x₁ x₂
  dsimp only at hgt hexp
  have hpow : (4096 : ℝ) ≤ (2 : ℝ) ^ (s' - s) := by
    have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ (s' - s) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h12
    exact h12
  have hdelta : (Real.exp (expSelectedExponents x₁ x₂ (s : ℤ)).1 +
      Real.exp (expSelectedExponents x₁ x₂ (s : ℤ)).2) / (2 : ℝ) ^ (s' - s) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfl : (⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ : ℝ) ≤
      Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s :=
    Int.floor_le _
  have hdiff_lt : ((⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expTruncApprox s s' x₁ x₂ : ℤ) : ℤ) : ℝ) < 2 := by
    push_cast
    linarith
  have hdiff_lt_int : ⌊Real.exp (rev (reconstAdd x₁ x₂) (s : ℤ)) * (2 : ℝ) ^ s⌋ -
      (expTruncApprox s s' x₁ x₂ : ℤ) < 2 := by
    exact_mod_cast hdiff_lt
  omega

/-! ### Section 4.3: Sigmoid Symmetry, Fine-Tuning, and Zero-Overflow `negx` -/

/-- Reciprocal range property for `x > 0` (`main.tex:578`): `1 ≤ 1 + e^{-x} < 2`. -/
theorem one_add_exp_neg_mem_Ico {x : ℝ} (hx : 0 < x) :
    1 ≤ 1 + Real.exp (-x) ∧ 1 + Real.exp (-x) < 2 := by
  constructor
  · linarith [Real.exp_pos (-x)]
  · have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

/-- Reciprocal range property for `x < 0` (`main.tex:578`): `1 ≤ 1 + e^x < 2`. -/
theorem one_add_exp_mem_Ico {x : ℝ} (hx : x < 0) :
    1 ≤ 1 + Real.exp x ∧ 1 + Real.exp x < 2 := by
  constructor
  · linarith [Real.exp_pos x]
  · have hlt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    linarith

/-- Boundary failure at `x = 0` motivating OPAF's `ε`-shift (`main.tex:622`): `1 + e^0 = 2`. -/
theorem one_add_exp_zero : 1 + Real.exp 0 = 2 := by
  norm_num

/-- SIRNN three-piece sigmoid identity (`main.tex:580-590`, Eq. `equ:SigmoidPiece`). -/
theorem sigmoid_piecewise_sirnn (x : ℝ) :
    Real.sigmoid x =
      if x = 0 then (1 / 2 : ℝ)
      else if 0 < x then (1 + Real.exp (-x))⁻¹
      else Real.exp x * (1 + Real.exp x)⁻¹ := by
  split_ifs with h0 hpos
  · subst h0
    rw [Real.sigmoid_zero]
    norm_num
  · exact Real.sigmoid_def x
  · rw [Real.sigmoid_def]
    have hpos1 : (0 : ℝ) < 1 + Real.exp x := by positivity
    have hpos2 : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
    rw [Real.exp_neg]
    field_simp
    ring

/-- OPAF symmetry-optimized three-piece sigmoid identity (`main.tex:594-604`,
Eq. `equ:SigmoidOpt1`), eliminating `F_Mult` and `F_TR` on negative inputs. -/
theorem sigmoid_piecewise_symmetry (x : ℝ) :
    Real.sigmoid x =
      if x = 0 then (1 / 2 : ℝ)
      else if 0 < x then (1 + Real.exp (-x))⁻¹
      else 1 - (1 + Real.exp x)⁻¹ := by
  split_ifs with h0 hpos
  · subst h0
    rw [Real.sigmoid_zero]
    norm_num
  · exact Real.sigmoid_def x
  · have hsym := Real.sigmoid_neg (-x)
    rw [neg_neg, Real.sigmoid_def] at hsym
    simpa [Real.sigmoid_def] using hsym

/-- Corrected two-branch sigmoid identity (`main.tex:611-620`, Eq. `equ:SigmoidOpt1-1`, where
the source text has the typographical condition `x_f ≤ 0` for `x_f ≥ 0`). -/
theorem sigmoid_piecewise_two_branch (x : ℝ) :
    Real.sigmoid x =
      if 0 ≤ x then (1 + Real.exp (-x))⁻¹
      else 1 - (1 + Real.exp x)⁻¹ := by
  split_ifs
  · exact Real.sigmoid_def x
  · have hsym := Real.sigmoid_neg (-x)
    rw [neg_neg, Real.sigmoid_def] at hsym
    simpa [Real.sigmoid_def] using hsym

/-- OPAF fine-tuned two-branch sigmoid function with shift `ε = 2^(-s)` on `x ≥ 0`
(`main.tex:624-633`, Eq. `equ:SigmoidOpt2`). -/
noncomputable def sigmoidApprox (s : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (1 + Real.exp (-x - (2 : ℝ) ^ (-s)))⁻¹
  else 1 - (1 + Real.exp x)⁻¹

/-- On negative inputs, `sigmoidApprox s x` is exact (`= Real.sigmoid x`). -/
theorem sigmoidApprox_eq_of_neg (s : ℤ) {x : ℝ} (hx : x < 0) :
    sigmoidApprox s x = Real.sigmoid x := by
  unfold sigmoidApprox
  rw [sigmoid_piecewise_two_branch, ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hx)]

/-- On non-negative inputs, `sigmoidApprox s x = Real.sigmoid (x + 2^(-s))`. -/
theorem sigmoidApprox_eq_of_nonneg (s : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    sigmoidApprox s x = Real.sigmoid (x + (2 : ℝ) ^ (-s)) := by
  unfold sigmoidApprox
  rw [ite_eq_left hx, Real.sigmoid_def]
  congr 2
  rw [neg_add, sub_eq_add_neg]

/-- Analytical `1/4`-ULP precision bound for OPAF's fine-tuning trick (`main.tex:622-633`):
for every scale `s : ℤ` and every `x : ℝ`,
`0 ≤ sigmoidApprox s x - Real.sigmoid x ≤ 2^(-s) / 4`. -/
theorem sigmoidApprox_error_bounds (s : ℤ) (x : ℝ) :
    0 ≤ sigmoidApprox s x - Real.sigmoid x ∧
      sigmoidApprox s x - Real.sigmoid x ≤ (2 : ℝ) ^ (-s) / 4 := by
  by_cases hx : 0 ≤ x
  · rw [sigmoidApprox_eq_of_nonneg s hx]
    set ε : ℝ := (2 : ℝ) ^ (-s)
    have hε : 0 < ε := by positivity
    constructor
    · linarith [Real.sigmoid_le (show x ≤ x + ε by linarith)]
    · have hcont : ContinuousOn Real.sigmoid (Set.Icc x (x + ε)) :=
        continuous_sigmoid.continuousOn
      have hdiff : ∀ t ∈ Set.Ioo x (x + ε),
          HasDerivAt Real.sigmoid (Real.sigmoid t * (1 - Real.sigmoid t)) t :=
        fun t _ => Real.hasDerivAt_sigmoid t
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
        (fun t => Real.sigmoid t * (1 - Real.sigmoid t)) (by linarith : x < x + ε) hcont hdiff
      have hslope : Real.sigmoid (x + ε) - Real.sigmoid x =
          Real.sigmoid c * (1 - Real.sigmoid c) * ε := by
        have h1 : Real.sigmoid c * (1 - Real.sigmoid c) =
            (Real.sigmoid (x + ε) - Real.sigmoid x) / ε := by
          simpa [add_sub_cancel_left] using hc
        field_simp at h1
        linarith
      have hquad : Real.sigmoid c * (1 - Real.sigmoid c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (Real.sigmoid c - 1 / 2)]
      nlinarith
  · rw [sigmoidApprox_eq_of_neg s (not_le.mp hx), sub_self]
    exact ⟨le_rfl, by positivity⟩

/-- Zero-overflow negative-input transformation `negx` (`main.tex:637-641`):
maps non-negative `x` (`msb x = 0`) to `-(x + 1)` and keeps negative `x` (`msb x = 1`) unchanged.
-/
def negx {l : ℕ} (x : ZMod (2 ^ l)) : ZMod (2 ^ l) :=
  if msb x = 0 then -(x + 1) else x

/-- Exact algebraic equivalence with Algorithm 3 Steps 1–4 (`main.tex:677-684`):
`negx x = ((msb x = 1) ? (2 * x + 1) : 0) - x - 1`. -/
theorem negx_eq_mux_formula {l : ℕ} (x : ZMod (2 ^ l)) :
    negx x = (if msb x = 1 then 2 * x + 1 else 0) - x - 1 := by
  unfold negx
  rcases msb_eq_zero_or_one x with h0 | h1
  · simp [h0]
    ring
  · simp [h1]
    ring

/-- Signed integer value of `negx x` for `1 ≤ l`: maps `[0, 2^(l-1) - 1]` bijectively onto
`[-2^(l-1), -1]` with zero overflow even at the maximum positive input `2^(l-1) - 1`. -/
theorem sfp_negx_eq {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) :
    sfp (negx x) = if msb x = 0 then -(sfp x + 1) else sfp x := by
  unfold negx
  rcases msb_eq_zero_or_one x with h0 | h1
  · simp only [h0, ↓reduceIte]
    have hlt : x.val < 2 ^ (l - 1) := (msb_eq_zero_iff x).mp h0
    have hcast : (-(x + 1) : ZMod (2 ^ l)) = ((-(sfp x + 1) : ℤ) : ZMod (2 ^ l)) := by
      push_cast
      rw [intCast_sfp]
    rw [hcast]
    have hsfp : sfp x = (x.val : ℤ) := sfp_eq_val_of_msb_zero h0
    have hlt' : (x.val : ℤ) < (2 : ℤ) ^ (l - 1) := by exact_mod_cast hlt
    exact sfp_intCast_of_bounds hl (by omega) (by omega)
  · simp [h1]

/-- Exact real value of `negx` (`main.tex:644-653`, Eq. `equ:negx`):
`rev(negx x) = -rev x - 2^(-s)` if `msb x = 0`, and `rev x` if `msb x = 1`. -/
theorem rev_negx_eq {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) (s : ℤ) :
    rev (negx x) s = if msb x = 0 then -rev x s - (2 : ℝ) ^ (-s) else rev x s := by
  rw [rev_eq_sfp_div, sfp_negx_eq hl x]
  split_ifs
  · rw [rev_eq_sfp_div]
    push_cast
    rw [zpow_neg, inv_eq_one_div]
    ring
  · rw [rev_eq_sfp_div]

/-- `rev(negx x)` is strictly negative for every `x : ZMod (2 ^ l)` (`1 ≤ l`, `main.tex:654`). -/
theorem rev_negx_neg {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) (s : ℤ) :
    rev (negx x) s < 0 := by
  rw [rev_negx_eq hl x s]
  split_ifs with h0
  · have hnn : 0 ≤ rev x s := (msb_eq_zero_iff_rev_nonneg x s).mp h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s) := by positivity
    linarith
  · have h1 : msb x = 1 := by
      rcases msb_eq_zero_or_one x with h | h
      · exact absurd h h0
      · exact h
    exact (msb_eq_one_iff_rev_neg x s).mp h1

/-- `msb(negx x) = 1` unconditionally for every `x : ZMod (2 ^ l)` (`1 ≤ l`, `main.tex:654`),
so the negative-input precondition of `F_expn` is always satisfied in Algorithm 3 Step 5. -/
theorem msb_negx_eq_one {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) :
    msb (negx x) = 1 :=
  (msb_eq_one_iff_rev_neg (negx x) 0).mpr (rev_negx_neg hl x 0)

/-- Exact two-branch sigmoid formula via `negx` (`main.tex:658-662`). -/
theorem sigmoidApprox_rev_eq_negx {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) (s : ℤ) :
    sigmoidApprox s (rev x s) =
      if msb x = 0 then (1 + Real.exp (rev (negx x) s))⁻¹
      else 1 - (1 + Real.exp (rev (negx x) s))⁻¹ := by
  rw [rev_negx_eq hl x s]
  rcases msb_eq_zero_or_one x with h0 | h1
  · have hnn : 0 ≤ rev x s := (msb_eq_zero_iff_rev_nonneg x s).mp h0
    simp [sigmoidApprox, h0, hnn]
  · have hneg : rev x s < 0 := (msb_eq_one_iff_rev_neg x s).mp h1
    simp [sigmoidApprox, h1, not_le.mpr hneg]

/-- For any strictly negative real `u < 0` and `s < bw`, the fixed-point encoding of `e^u` has
canonical value strictly less than `2 ^ s`. -/
theorem fix_exp_neg_val_lt {bw s : ℕ} (hsbw : s < bw) {u : ℝ} (hu : u < 0) :
    (fix bw (Real.exp u) (s : ℤ)).val < 2 ^ s := by
  have h0 : (0 : ℝ) ≤ Real.exp u * (2 : ℝ) ^ (s : ℤ) := by positivity
  have h1 : Real.exp u * (2 : ℝ) ^ (s : ℤ) < (2 ^ s : ℕ) := by
    have hexp : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
    have h2 : (2 : ℝ) ^ (s : ℤ) = ((2 ^ s : ℕ) : ℝ) := by simp [zpow_natCast]
    have hpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    rw [h2]
    nlinarith
  have hfl_nn : 0 ≤ ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ := Int.floor_nonneg.mpr h0
  have hfl_lt : ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ < (2 ^ s : ℕ) := Int.floor_lt.mpr h1
  have h2lt : (2 : ℕ) ^ s < 2 ^ bw := Nat.pow_lt_pow_right (by norm_num) hsbw
  rw [fix_eq_intCast]
  have hval : ((⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ : ZMod (2 ^ bw)).val : ℤ) =
      ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ % (2 ^ bw : ℤ) := by
    simpa using ZMod.val_intCast ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ (n := 2 ^ bw)
  have hmod : ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ % (2 ^ bw : ℤ) =
      ⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ :=
    Int.emod_eq_of_lt hfl_nn (by
      have : ((2 ^ s : ℕ) : ℤ) < (2 : ℤ) ^ bw := by exact_mod_cast h2lt
      omega)
  rw [hmod] at hval
  have : ((⌊Real.exp u * (2 : ℝ) ^ (s : ℤ)⌋ : ZMod (2 ^ bw)).val : ℤ) < (2 ^ s : ℕ) := by
    omega
  exact_mod_cast this

/-- Fixed-point reciprocal precondition guarantee for Algorithm 3 Steps 6–7
(`main.tex:352, 686-687`): whenever `s + 2 ≤ bw` and `e.val < 2 ^ s` (in particular for
`e = fix bw (exp (rev (negx x) s)) s` by `fix_exp_neg_val_lt` and `rev_negx_neg`), adding
`fix bw 1 s` yields `rev(1 + e) ∈ [1, 2)`. -/
theorem rec_input_in_range {bw s : ℕ} (hbw : s + 2 ≤ bw) {e : ZMod (2 ^ bw)}
    (he : e.val < 2 ^ s) :
    1 ≤ rev (fix bw 1 (s : ℤ) + e) (s : ℤ) ∧ rev (fix bw 1 (s : ℤ) + e) (s : ℤ) < 2 := by
  have h1val : (fix bw 1 (s : ℤ)).val = 2 ^ s := fix_one_val (by omega)
  have hpow : (2 : ℕ) ^ (s + 1) ≤ 2 ^ (bw - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2bw : (2 : ℕ) ^ (bw - 1) < 2 ^ bw := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsum_lt : (fix bw 1 (s : ℤ)).val + e.val < 2 ^ (bw - 1) := by
    have : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by ring
    omega
  have hval : (fix bw 1 (s : ℤ) + e).val = 2 ^ s + e.val := by
    rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have hmsb : msb (fix bw 1 (s : ℤ) + e) = 0 := by
    rw [msb_eq_zero_iff, hval]
    omega
  rw [rev_eq_sfp_div, sfp_eq_val_of_msb_zero hmsb, hval]
  have h2s : (2 : ℝ) ^ (s : ℤ) = ((2 ^ s : ℕ) : ℝ) := by simp [zpow_natCast]
  rw [h2s]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have he_nn : (0 : ℝ) ≤ e.val := Nat.cast_nonneg _
    push_cast
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have he' : (e.val : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast he
    push_cast
    linarith

/-- Exact algebraic correctness of Algorithm 3 Steps 8–10 (`main.tex:688-694`):
`r + ((msb = 1) ? (one - 2 * r) : 0)` equals `r` when `msb = 0` and `one - r` when `msb = 1`. -/
theorem sigmoid_output_mux_formula {R : Type*} [Ring R] (m : ZMod 2) (one r : R) :
    r + (if m = 1 then one - 2 * r else 0) = if m = 0 then r else one - r := by
  rcases zmod2_cases m with rfl | rfl
  · simp
  · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
    rw [two_mul]
    abel

/-! ### Section 4.4: Hyperbolic Tangent Identities -/

/-- Exponential formula for `Real.tanh` (`main.tex:704`):
`tanh(x) = (1 - e^{-2x}) / (1 + e^{-2x})`. -/
theorem tanh_eq_one_sub_exp_div (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq]
  have h1 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-2 * x) ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2, h1]
  have hident : (Real.exp x - Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-x)) =
      (1 - Real.exp (-x) * Real.exp (-x)) * (Real.exp x + Real.exp (-x)) +
      (Real.exp x * Real.exp (-x) - 1) * (2 * Real.exp (-x)) := by ring
  rw [hident, hprod]
  ring

/-- Reduction of `Real.tanh` to `Real.sigmoid` (`main.tex:228, 707`):
`tanh(x) = 2 * sigmoid(2 * x) - 1`. -/
theorem tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [tanh_eq_one_sub_exp_div, Real.sigmoid_def]
  have hd : 1 + Real.exp (-(2 * x)) ≠ 0 := by positivity
  have hneg : -(2 * x) = -2 * x := by ring
  rw [hneg]
  field_simp
  ring

end Papers.arxiv_2403_00239
