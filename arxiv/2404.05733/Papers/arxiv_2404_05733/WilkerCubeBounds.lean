module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v1),
   https://arxiv.org/abs/2404.05733v1, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.NikeExtrema
public import PaperLib.Analysis.Real.StratifiedMinimax
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_05733.MtpAppendices

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stratified Improvement of Mortici's First Wilker-Cube Inequality: Monotonicity and Regimes

This module formalizes the definitions, regularity, monotonicity, endpoint limits, range
characterization, and the three sign regimes (`statement1_i`–`statement1_iii`) for the stratified
family `phi1` and ratio `g1` improving Mortici's first Wilker-cube inequality on `(0, π / 2)` from
Banjac, Malesevic, Micovic, Mihailovic, and Savatovic (`arXiv:2404.05733v1`), entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Constants and Bounds**: `A1`, `B1`, `phi1`, `g1`, `phi1_b`, positivity, `A1_lt_B1`,
   `A1_bounds`, and `B1_bounds`.
2. **Stratification, Monotonicity, and Analytic Extension**: `lemma2_phi1_increasinglyStratified`,
   `g1_hasDerivAt`, `lemma3_g1_strictAntiOn` (from `fA1_pos`), `phi1Smooth` via `Real.sinc`,
   endpoint limits at `(π / 2)⁻` (`A1`) and `0⁺` (`B1`), and `g1_range_eq`.
3. **Regime Classification**: `statement1_i`, `statement1_ii`, and `statement1_iii`.

See `Papers/arxiv_2404_05733/WilkerCubeMinimax.lean` for the higher-derivative sign-change
analysis, `statement1_iv_v`, certified minimax brackets, `proposition1`, and `theorem1_mortici`.
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Set
open scoped Nat Topology Real

/-! ### Definitions and Basic Bounds -/

/-- Optimal lower constant `A₁ = (4 * π ^ 7 - 7680) / (15 * π ^ 9)` for Statement 1. -/
noncomputable def A1 : ℝ :=
  (4 * π ^ 7 - 7680) / (15 * π ^ 9)

/-- Definitional expansion of `A1`. -/
theorem A1_def : A1 = (4 * π ^ 7 - 7680) / (15 * π ^ 9) := by
  rfl

/-- Evaluation lemma for `A1`. -/
@[simp]
theorem A1_apply : A1 = (4 * π ^ 7 - 7680) / (15 * π ^ 9) := by
  rfl

/-- Optimal upper constant `B₁ = 23 / 1890` for Statement 1. -/
noncomputable def B1 : ℝ :=
  23 / 1890

/-- Definitional expansion of `B1`. -/
theorem B1_def : B1 = 23 / 1890 := by
  rfl

/-- Evaluation lemma for `B1`. -/
@[simp]
theorem B1_apply : B1 = 23 / 1890 := by
  rfl

/-- Positivity of `A1`. -/
theorem A1_pos : 0 < A1 := by
  rw [A1_def]
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi7 : (3 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi3 (by positivity) (by decide)
  norm_num at hpi7
  exact div_pos (by linarith) (by positivity [Real.pi_pos])

/-- Strict ordering `A1 < B1`. -/
theorem A1_lt_B1 : A1 < B1 := by
  rw [A1_def, B1_def]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi7_hi : π ^ 7 < (3.1416 : ℝ) ^ 7 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi9_lo : (3.1415 : ℝ) ^ 9 < π ^ 9 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  norm_num at hpi7_hi hpi9_lo
  rw [div_lt_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]
  linarith

/-- Positivity of `B1`. -/
theorem B1_pos : 0 < B1 := by
  rw [B1_def]
  norm_num

/-- Certified decimal bracket `0.0098430 < A1 < 0.0098431`. -/
theorem A1_bounds : (0.0098430 : ℝ) < A1 ∧ A1 < 0.0098431 := by
  rw [A1_def]
  have hpi_lo : (3.14159265358 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < (3.14159265359 : ℝ) := by linarith [Real.pi_lt_d20]
  have hpi7_lo : (3.14159265358 : ℝ) ^ 7 < π ^ 7 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi7_hi : π ^ 7 < (3.14159265359 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi9_lo : (3.14159265358 : ℝ) ^ 9 < π ^ 9 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi9_hi : π ^ 9 < (3.14159265359 : ℝ) ^ 9 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi7_lo hpi7_hi hpi9_lo hpi9_hi
  constructor
  · rw [lt_div_iff₀ (by positivity [Real.pi_pos])]
    linarith
  · rw [div_lt_iff₀ (by positivity [Real.pi_pos])]
    linarith

/-- Certified decimal bracket `0.012169 < B1 < 0.012170`. -/
theorem B1_bounds : (0.012169 : ℝ) < B1 ∧ B1 < 0.012170 := by
  rw [B1_def]
  constructor <;> norm_num

/-- Stratified function family for Statement 1:
`φ₁(p, x) = -cos x + (sin x / x) ^ 3 - x ^ 4 / 15 + p * x ^ 6`. -/
noncomputable def phi1 (p x : ℝ) : ℝ :=
  -Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15 + p * x ^ 6

/-- Definitional expansion of `phi1`. -/
theorem phi1_def :
    phi1 = fun p x : ℝ ↦ -Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15 + p * x ^ 6 := by
  rfl

/-- Pointwise evaluation lemma for `phi1`. -/
@[simp]
theorem phi1_apply (p x : ℝ) :
    phi1 p x = -Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15 + p * x ^ 6 := by
  rfl

/-- Stratification ratio function `g₁` associated with `phi1`. -/
noncomputable def g1 (x : ℝ) : ℝ :=
  (x ^ 7 + 15 * x ^ 3 * Real.cos x - 15 * Real.sin x ^ 3) / (15 * x ^ 9)

/-- Definitional expansion of `g1`. -/
theorem g1_def :
    g1 = fun x : ℝ ↦ (x ^ 7 + 15 * x ^ 3 * Real.cos x - 15 * Real.sin x ^ 3) / (15 * x ^ 9) := by
  rfl

/-- Pointwise evaluation lemma for `g1`. -/
@[simp]
theorem g1_apply (x : ℝ) :
    g1 x = (x ^ 7 + 15 * x ^ 3 * Real.cos x - 15 * Real.sin x ^ 3) / (15 * x ^ 9) := by
  rfl

/-- Right-endpoint limit `φ₁_b(p) = φ₁(p, π / 2)` as a function of `p`. -/
noncomputable def phi1_b (p : ℝ) : ℝ :=
  8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * p

/-- Definitional expansion of `phi1_b`. -/
theorem phi1_b_def : phi1_b = fun p : ℝ ↦ 8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * p := by
  rfl

/-- Pointwise evaluation lemma for `phi1_b`. -/
@[simp]
theorem phi1_b_apply (p : ℝ) : phi1_b p = 8 / π ^ 3 - π ^ 4 / 240 + π ^ 6 / 64 * p := by
  rfl

/-- Factorization `phi1_b p = (p - A1) * (π / 2) ^ 6`. -/
theorem phi1_b_eq_sub_mul (p : ℝ) : phi1_b p = (p - A1) * (π / 2) ^ 6 := by
  rw [phi1_b_apply, A1_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Vanishing of `phi1_b` at `A1`. -/
theorem phi1_b_A1 : phi1_b A1 = 0 := by
  rw [phi1_b_eq_sub_mul, sub_self, zero_mul]

/-- Positivity of `phi1_b p` for `A1 < p`. -/
theorem phi1_b_pos {p : ℝ} (hp : A1 < p) : 0 < phi1_b p := by
  rw [phi1_b_eq_sub_mul]
  exact mul_pos (sub_pos.mpr hp) (by positivity [Real.pi_pos])

/-- Strict monotonicity of `phi1_b`. -/
theorem phi1_b_strictMono : StrictMono phi1_b := by
  intro p₁ p₂ hp
  rw [phi1_b_apply, phi1_b_apply]
  have hpos : 0 < π ^ 6 / 64 := by positivity [Real.pi_pos]
  nlinarith

/-- `phi1 p` is `C^∞` on `(0, π)`. -/
theorem phi1_contDiffOn_Ioo_pi (p : ℝ) : ContDiffOn ℝ ⊤ (phi1 p) (Set.Ioo 0 π) := by
  have hx : ∀ x ∈ Set.Ioo (0 : ℝ) π, x ≠ 0 := fun _ h ↦ h.1.ne'
  have hEq : Set.EqOn (phi1 p)
      (fun x : ℝ ↦ -Real.cos x + (Real.sin x / x) ^ 3 - x ^ 4 / 15 + p * x ^ 6)
      (Set.Ioo 0 π) := fun x _ ↦ phi1_apply p x
  exact ((((Real.contDiff_cos.neg.contDiffOn).add
      ((Real.contDiff_sin.contDiffOn.div contDiffOn_id hx).pow 3)).sub
      ((contDiffOn_id.pow 4).div_const 15)).add
      (contDiffOn_const.mul (contDiffOn_id.pow 6))).congr hEq

/-- `phi1 p` is `C^∞` on `(0, π / 2)`. -/
theorem phi1_contDiffOn (p : ℝ) : ContDiffOn ℝ ⊤ (phi1 p) (Set.Ioo 0 (π / 2)) :=
  (phi1_contDiffOn_Ioo_pi p).mono fun _ hx ↦ ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩

/-- `phi1 p` is continuous on `(0, π / 2)`. -/
theorem phi1_continuousOn (p : ℝ) : ContinuousOn (phi1 p) (Set.Ioo 0 (π / 2)) :=
  (phi1_contDiffOn p).continuousOn

/-- Every iterated derivative of `phi1 p` is differentiable on `(0, π / 2)`. -/
theorem phi1_differentiableOn_iteratedDeriv (p : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv k (phi1 p)) (Set.Ioo 0 (π / 2)) :=
  ((phi1_contDiffOn p).differentiableOn_iteratedDerivWithin (m := k) (by simp)
    (uniqueDiffOn_Ioo 0 (π / 2))).congr fun _ hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

/-- Left-hand limit of `phi1 p` at `π / 2`. -/
theorem phi1_tendsto_nhdsLT_pi_div_two (p : ℝ) :
    Tendsto (phi1 p) (𝓝[<] (π / 2)) (𝓝 (phi1_b p)) := by
  have hmem : π / 2 ∈ Set.Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hcont : ContinuousAt (phi1 p) (π / 2) :=
    (phi1_contDiffOn_Ioo_pi p).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hval : phi1 p (π / 2) = phi1_b p := by
    rw [phi1_apply, phi1_b_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Lemmas 2 and 3, Analytic Extension, and Limits -/

/-- Lemma 2: `phi1` is increasingly stratified with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem lemma2_phi1_increasinglyStratified :
    Real.IsIncreasinglyStratified phi1 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isIncreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hx6 : 0 < x ^ 6 := pow_pos hx.1 6
  simp only [phi1_apply]
  constructor <;> intro h <;> nlinarith

/-- Factorization `phi1 p x = (p - g1 x) * x ^ 6` for `x ≠ 0`. -/
theorem phi1_eq_sub_mul {p x : ℝ} (hx : x ≠ 0) : phi1 p x = (p - g1 x) * x ^ 6 := by
  rw [phi1_apply, g1_apply]
  field_simp [hx]
  ring

/-- Equivalence `phi1 p x = 0 ↔ p = g1 x` for `x ≠ 0`. -/
theorem phi1_eq_zero_iff_eq_g1 {p x : ℝ} (hx : x ≠ 0) : phi1 p x = 0 ↔ p = g1 x := by
  rw [phi1_eq_sub_mul hx, mul_eq_zero, sub_eq_zero, or_iff_left (pow_ne_zero 6 hx)]

/-- Exact derivative of `g1` away from zero: `g1' x = -fA1 x / (15 * x ^ 10)`. -/
theorem g1_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt g1 (-fA1 x / (15 * x ^ 10)) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 7 + 15 * t ^ 3 * Real.cos t - 15 * Real.sin t ^ 3)
      (7 * x ^ 6 + (15 * (3 * x ^ 2) * Real.cos x + 15 * x ^ 3 * (-Real.sin x)) -
        15 * (3 * Real.sin x ^ 2 * Real.cos x)) x := by
    have hp7 : HasDerivAt (fun t : ℝ ↦ t ^ 7) (7 * x ^ 6) x := by
      simpa using hasDerivAt_pow 7 x
    have hp3 : HasDerivAt (fun t : ℝ ↦ 15 * t ^ 3) (15 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul 15
    have hsin3 : HasDerivAt (fun t : ℝ ↦ 15 * Real.sin t ^ 3)
        (15 * (3 * Real.sin x ^ 2 * Real.cos x)) x := by
      simpa [mul_assoc] using ((Real.hasDerivAt_sin x).pow 3).const_mul 15
    exact (hp7.add (hp3.mul (Real.hasDerivAt_cos x))).sub hsin3
  have hden : HasDerivAt (fun t : ℝ ↦ 15 * t ^ 9) (15 * (9 * x ^ 8)) x := by
    simpa using (hasDerivAt_pow 9 x).const_mul 15
  have hdiv := hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 9 hx))
  rw [show g1 = fun t : ℝ ↦ (t ^ 7 + 15 * t ^ 3 * Real.cos t - 15 * Real.sin t ^ 3) /
      (15 * t ^ 9) from g1_def]
  convert hdiv using 1
  rw [fA1_apply]
  have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  have hsin3 : Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
  field_simp [hx]
  rw [hsin3, hsc]
  ring

/-- `g1` is continuous on `(0, π / 2)`. -/
theorem g1_continuousOn : ContinuousOn g1 (Set.Ioo 0 (π / 2)) :=
  fun _ hx ↦ (g1_hasDerivAt hx.1.ne').continuousAt.continuousWithinAt

/-- Lemma 3: `g1` is strictly decreasing on `(0, π / 2)`. -/
theorem lemma3_g1_strictAntiOn : StrictAntiOn g1 (Set.Ioo 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2)) g1_continuousOn fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(g1_hasDerivAt hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA1_pos hx))
    (mul_pos (by norm_num) (pow_pos hx.1 10))

private lemma g1_pi_div_two : g1 (π / 2) = A1 := by
  rw [g1_apply, A1_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

private lemma g1_strictAntiOn_Ioc : StrictAntiOn g1 (Set.Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2))
    (fun _ hx ↦ (g1_hasDerivAt hx.1.ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(g1_hasDerivAt hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA1_pos hx))
    (mul_pos (by norm_num) (pow_pos hx.1 10))

/-- Left-hand limit of `g1` at `π / 2` equals `A1`. -/
theorem g1_tendsto_nhdsLT_pi_div_two : Tendsto g1 (𝓝[<] (π / 2)) (𝓝 A1) := by
  rw [← g1_pi_div_two]
  exact (g1_hasDerivAt (half_pos Real.pi_pos).ne').continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

/-- Smooth extension of `phi1 p` across `0` using `Real.sinc`. -/
noncomputable def phi1Smooth (p x : ℝ) : ℝ :=
  -Real.cos x + (Real.sinc x) ^ 3 - x ^ 4 / 15 + p * x ^ 6

/-- Definitional expansion of `phi1Smooth`. -/
theorem phi1Smooth_def :
    phi1Smooth = fun p x : ℝ ↦ -Real.cos x + (Real.sinc x) ^ 3 - x ^ 4 / 15 + p * x ^ 6 := by
  rfl

/-- Pointwise evaluation lemma for `phi1Smooth`. -/
@[simp]
theorem phi1Smooth_apply (p x : ℝ) :
    phi1Smooth p x = -Real.cos x + (Real.sinc x) ^ 3 - x ^ 4 / 15 + p * x ^ 6 := by
  rfl

/-- `phi1Smooth p` is `C^∞` on `ℝ`. -/
theorem phi1Smooth_contDiff (p : ℝ) : ContDiff ℝ ⊤ (phi1Smooth p) := by
  rw [phi1Smooth_def]
  exact (((Real.contDiff_cos.neg.add (PaperLib.Real.contDiff_sinc.pow 3)).sub
    ((contDiff_id.pow 4).div_const 15)).add (contDiff_const.mul (contDiff_id.pow 6)))

/-- `phi1Smooth p x = phi1 p x` for `x ≠ 0`. -/
theorem phi1Smooth_eq_phi1 {p x : ℝ} (hx : x ≠ 0) : phi1Smooth p x = phi1 p x := by
  simp [phi1Smooth_apply, phi1_apply, Real.sinc_of_ne_zero hx]

/-- `phi1 p` agrees with `phi1Smooth p` on `(0, ∞)`. -/
theorem phi1_eqOn_phi1Smooth_Ioi (p : ℝ) : Set.EqOn (phi1 p) (phi1Smooth p) (Set.Ioi 0) :=
  fun _ hx ↦ (phi1Smooth_eq_phi1 hx.ne').symm

/-- `phi1 p` agrees with `phi1Smooth p` on `(0, π)`. -/
theorem phi1_eqOn_phi1Smooth_Ioo_pi (p : ℝ) : Set.EqOn (phi1 p) (phi1Smooth p) (Set.Ioo 0 π) :=
  (phi1_eqOn_phi1Smooth_Ioi p).mono fun _ hx ↦ hx.1

/-- `phi1 p` is continuous on `(0, ∞)`. -/
theorem phi1_continuousOn_Ioi (p : ℝ) : ContinuousOn (phi1 p) (Set.Ioi 0) :=
  (phi1Smooth_contDiff p).continuous.continuousOn.congr (phi1_eqOn_phi1Smooth_Ioi p)

/-- Iterated derivatives of `Real.cos` at `0`. -/
theorem iteratedDeriv_cos_zero (k : ℕ) :
    iteratedDeriv k Real.cos 0 =
      if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) = 4 * j by omega, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3) with h | h <;> simp [h]

/-- Iterated derivatives of `Real.sin` at `0`. -/
theorem iteratedDeriv_sin_zero (k : ℕ) :
    iteratedDeriv k Real.sin 0 =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2) with h | h <;> simp [h]
  · rw [Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) + 1 = 4 * j + 1 by omega, Nat.add_mod, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]

private lemma iteratedDeriv_sinc_sq_zero (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (fun x : ℝ ↦ Real.sinc x * Real.sinc x) 0 =
      match k with
      | 0 => 1
      | 1 => 0
      | 2 => -2 / 3
      | 3 => 0
      | 4 => 16 / 15
      | 5 => 0
      | 6 => -16 / 7
      | _ + 7 => 0 := by
  have hs := PaperLib.Real.contDiff_sinc.contDiffAt (x := (0 : ℝ))
  rw [iteratedDeriv_fun_mul (hs.of_le le_top) (hs.of_le le_top)]
  have h0 : iteratedDeriv 0 Real.sinc 0 = 1 := by simp
  have h1 : iteratedDeriv 1 Real.sinc 0 = 0 := by
    rw [iteratedDeriv_one]; exact PaperLib.Real.deriv_sinc_zero
  have h2 := PaperLib.Real.iteratedDeriv_two_sinc_zero
  have h3 := PaperLib.Real.iteratedDeriv_three_sinc_zero
  have h4 := PaperLib.Real.iteratedDeriv_four_sinc_zero
  have h5 := PaperLib.Real.iteratedDeriv_five_sinc_zero
  have h6 := PaperLib.Real.iteratedDeriv_six_sinc_zero
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · simp [h0]
  · simp [Finset.sum_range_succ, h0, h1]
  · simp [Finset.sum_range_succ, h0, h1, h2]; norm_num
  · simp [Finset.sum_range_succ, h0, h1, h2, h3, Nat.choose]
  · simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, Nat.choose]; norm_num
  · simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, Nat.choose]
  · simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, Nat.choose]; norm_num
  · omega

private lemma iteratedDeriv_sinc_cube_zero (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (fun x : ℝ ↦ (Real.sinc x) ^ 3) 0 =
      match k with
      | 0 => 1
      | 1 => 0
      | 2 => -1
      | 3 => 0
      | 4 => 13 / 5
      | 5 => 0
      | 6 => -205 / 21
      | _ + 7 => 0 := by
  have heq : (fun x : ℝ ↦ (Real.sinc x) ^ 3) =
      fun x : ℝ ↦ (Real.sinc x * Real.sinc x) * Real.sinc x := by
    ext x; ring
  rw [heq]
  have hs := PaperLib.Real.contDiff_sinc.contDiffAt (x := (0 : ℝ))
  have hs2 :=
    (PaperLib.Real.contDiff_sinc.mul PaperLib.Real.contDiff_sinc).contDiffAt (x := (0 : ℝ))
  rw [iteratedDeriv_fun_mul (hs2.of_le le_top) (hs.of_le le_top)]
  have h0 : iteratedDeriv 0 Real.sinc 0 = 1 := by simp
  have h1 : iteratedDeriv 1 Real.sinc 0 = 0 := by
    rw [iteratedDeriv_one]; exact PaperLib.Real.deriv_sinc_zero
  have h2 := PaperLib.Real.iteratedDeriv_two_sinc_zero
  have h3 := PaperLib.Real.iteratedDeriv_three_sinc_zero
  have h4 := PaperLib.Real.iteratedDeriv_four_sinc_zero
  have h5 := PaperLib.Real.iteratedDeriv_five_sinc_zero
  have h6 := PaperLib.Real.iteratedDeriv_six_sinc_zero
  have s0 := iteratedDeriv_sinc_sq_zero 0 (by decide)
  have s1 := iteratedDeriv_sinc_sq_zero 1 (by decide)
  have s2 := iteratedDeriv_sinc_sq_zero 2 (by decide)
  have s3 := iteratedDeriv_sinc_sq_zero 3 (by decide)
  have s4 := iteratedDeriv_sinc_sq_zero 4 (by decide)
  have s5 := iteratedDeriv_sinc_sq_zero 5 (by decide)
  have s6 := iteratedDeriv_sinc_sq_zero 6 (by decide)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · simp [s0, h0]
  · simp [Finset.sum_range_succ, s0, s1, h0, h1]
  · simp [Finset.sum_range_succ, s0, s1, s2, h0, h1, h2]; norm_num
  · simp [Finset.sum_range_succ, s0, s1, s2, s3, h0, h1, h2, h3, Nat.choose]
  · simp [Finset.sum_range_succ, s0, s1, s2, s3, s4, h0, h1, h2, h3, h4, Nat.choose]; norm_num
  · simp [Finset.sum_range_succ, s0, s1, s2, s3, s4, s5, h0, h1, h2, h3, h4, h5, Nat.choose]
  · simp [Finset.sum_range_succ, s0, s1, s2, s3, s4, s5, s6, h0, h1, h2, h3, h4, h5, h6,
      Nat.choose]; norm_num
  · omega

/-- Iterated derivatives of `phi1Smooth p` at `0` for orders `k ≤ 6`. -/
theorem phi1Smooth_iteratedDeriv_zero (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (phi1Smooth p) 0 = if k = 6 then 720 * (p - B1) else 0 := by
  have hc : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ -Real.cos x) 0 := Real.contDiff_cos.neg.contDiffAt
  have hs3 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (Real.sinc x) ^ 3) 0 :=
    (PaperLib.Real.contDiff_sinc.pow 3).contDiffAt
  have hp4 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ 4 / 15) 0 :=
    ((contDiff_id.pow 4).div_const 15).contDiffAt
  have hp6 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ p * x ^ 6) 0 :=
    (contDiff_const.mul (contDiff_id.pow 6)).contDiffAt
  rw [show phi1Smooth p = fun x : ℝ ↦
      ((-Real.cos x + (Real.sinc x) ^ 3) - x ^ 4 / 15) + p * x ^ 6 by
    ext x; simp [phi1Smooth_apply]]
  rw [iteratedDeriv_fun_add ((hc.add hs3).sub hp4 |>.of_le le_top) (hp6.of_le le_top),
    iteratedDeriv_fun_sub ((hc.add hs3).of_le le_top) (hp4.of_le le_top),
    iteratedDeriv_fun_add (hc.of_le le_top) (hs3.of_le le_top),
    iteratedDeriv_fun_neg, iteratedDeriv_cos_zero, iteratedDeriv_sinc_cube_zero k hk,
    iteratedDeriv_div_const, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero, B1_def]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> norm_num [Nat.factorial]
  · ring
  · omega

/-- Right-hand limit of `phi1 p` at `0` is `0`. -/
theorem phi1_tendsto_nhdsGT_zero (p : ℝ) : Tendsto (phi1 p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (phi1Smooth p) 0 := (phi1Smooth_contDiff p).continuous.continuousAt
  have h0 : phi1Smooth p 0 = 0 := by simp [phi1Smooth_apply]
  have ht : Tendsto (phi1Smooth p) (𝓝[>] 0) (𝓝 0) := by
    simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
  exact (phi1_eqOn_phi1Smooth_Ioo_pi p hx).symm

/-- Right-hand limit of `g1` at `0` equals `B1`. -/
theorem g1_tendsto_nhdsGT_zero : Tendsto g1 (𝓝[>] 0) (𝓝 B1) := by
  have htay : Tendsto (fun x : ℝ ↦
      (phi1Smooth 0 x - taylorWithinEval (phi1Smooth 0) 6 Set.univ 0 x) / (x - 0) ^ 6)
      (𝓝[Set.univ] 0) (𝓝 0) :=
    Real.taylor_tendsto convex_univ (Set.mem_univ 0)
      ((phi1Smooth_contDiff 0).of_le le_top).contDiffOn
  rw [nhdsWithin_univ] at htay
  have htay_poly : ∀ x : ℝ,
      taylorWithinEval (phi1Smooth 0) 6 Set.univ 0 x = -B1 * x ^ 6 := fun x ↦ by
    rw [taylor_within_apply]
    simp_rw [iteratedDerivWithin_univ, smul_eq_mul, sub_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [phi1Smooth_iteratedDeriv_zero]
    norm_num [Nat.factorial]; ring
  have ht_pos : Tendsto (fun x : ℝ ↦ B1 - g1 x) (𝓝[>] 0) (𝓝 0) := by
    refine (htay.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    rw [htay_poly x, sub_zero, ← phi1_eqOn_phi1Smooth_Ioo_pi 0 hx, phi1_eq_sub_mul hx.1.ne']
    have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx.1.ne'
    field_simp [hx.1.ne', hx6]; ring
  have hsub : Tendsto (fun x : ℝ ↦ B1 - (B1 - g1 x)) (𝓝[>] 0) (𝓝 (B1 - 0)) :=
    (tendsto_const_nhds (x := B1)).sub ht_pos
  simpa only [sub_zero, sub_sub_cancel] using hsub

/-- Lower bound `A1 < g1 x` on `(0, π / 2)`. -/
theorem A1_lt_g1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A1 < g1 x := by
  rw [← g1_pi_div_two]
  exact g1_strictAntiOn_Ioc ⟨hx.1, hx.2.le⟩ ⟨half_pos Real.pi_pos, le_rfl⟩ hx.2

/-- Upper bound `g1 x < B1` on `(0, π / 2)`. -/
theorem g1_lt_B1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g1 x < B1 := by
  have hy : x / 2 ∈ Set.Ioo 0 (π / 2) := ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩
  have hle : g1 (x / 2) ≤ B1 := by
    refine ge_of_tendsto g1_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact (lemma3_g1_strictAntiOn ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2).le
  exact (lemma3_g1_strictAntiOn hy hx (half_lt_self hx.1)).trans_le hle

/-- Image of `(0, π / 2)` under `g1` is `(A1, B1)`. -/
theorem g1_range_eq : g1 '' Set.Ioo 0 (π / 2) = Set.Ioo A1 B1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨A1_lt_g1 hx, g1_lt_B1 hx⟩
  · intro p hp
    have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨π / 2, hpi2⟩
    have : NeBot (𝓝[<] (π / 2)) := nhdsLT_neBot_of_exists_lt ⟨0, hpi2⟩
    obtain ⟨u, hu_gt, hu_Ioo⟩ := Filter.Eventually.exists
      ((g1_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hp.2)).and (Ioo_mem_nhdsGT hpi2))
    obtain ⟨v, hv_lt, hv_Ioo⟩ := Filter.Eventually.exists
      ((g1_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hp.1)).and (Ioo_mem_nhdsLT hpi2))
    have huv : u < v := by
      by_contra hvu
      rcases (le_of_not_gt hvu).eq_or_lt with rfl | hlt
      · linarith
      · have := lemma3_g1_strictAntiOn hv_Ioo hu_Ioo hlt
        linarith
    have hsub : Set.Icc u v ⊆ Set.Ioo 0 (π / 2) :=
      fun y hy ↦ ⟨hu_Ioo.1.trans_le hy.1, hy.2.trans_lt hv_Ioo.2⟩
    obtain ⟨x, hx_uv, hx_eq⟩ :=
      intermediate_value_Icc' huv.le (g1_continuousOn.mono hsub) ⟨hv_lt.le, hu_gt.le⟩
    exact ⟨x, hsub hx_uv, hx_eq⟩

/-! ### Statement 1 (Regimes i–iii) -/

/-- Statement 1(i): for `p ∈ (0, A₁]`, `-x ^ 4 / 15 + p * x ^ 6 < cos x - (sin x / x) ^ 3`
holds on `(0, π / 2)`. -/
theorem statement1_i :
    ∀ p ∈ Set.Ioc 0 A1, ∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 15 + p * x ^ 6 ≤ -x ^ 4 / 15 + A1 * x ^ 6 ∧
        -x ^ 4 / 15 + A1 * x ^ 6 < Real.cos x - (Real.sin x / x) ^ 3 := by
  intro p hp x hx
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1.le 6
  have hp' : p ≤ A1 := hp.2
  refine ⟨by nlinarith, ?_⟩
  have hlt : phi1 A1 x < 0 := by
    rw [phi1_eq_sub_mul hx.1.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (A1_lt_g1 hx)) (pow_pos hx.1 6)
  rw [phi1_apply] at hlt
  linarith

/-- Statement 1(ii): for `p ∈ (A₁, B₁)`, `phi1 p` has a unique zero `x₀ ∈ (0, π / 2)`,
negative on `(0, x₀)` and positive on `(x₀, π / 2)`. -/
theorem statement1_ii :
    ∀ p ∈ Set.Ioo A1 B1, ∃! x₀ ∈ Set.Ioo 0 (π / 2),
      phi1 p x₀ = 0 ∧
      (∀ x ∈ Set.Ioo 0 x₀, -x ^ 4 / 15 + p * x ^ 6 < Real.cos x - (Real.sin x / x) ^ 3) ∧
      (∀ x ∈ Set.Ioo x₀ (π / 2),
        Real.cos x - (Real.sin x / x) ^ 3 < -x ^ 4 / 15 + p * x ^ 6) := by
  intro p hp
  have hmem : p ∈ g1 '' Set.Ioo 0 (π / 2) := g1_range_eq.symm ▸ hp
  obtain ⟨x₀, hx₀_Ioo, hx₀_eq⟩ := hmem
  refine ⟨x₀, ⟨hx₀_Ioo, (phi1_eq_zero_iff_eq_g1 hx₀_Ioo.1.ne').mpr hx₀_eq.symm, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀_Ioo.2⟩
    have hg : p < g1 x := hx₀_eq ▸ lemma3_g1_strictAntiOn hx_Ioo hx₀_Ioo hx.2
    have hphi : phi1 p x < 0 := by
      rw [phi1_eq_sub_mul hx.1.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hg) (pow_pos hx.1 6)
    rw [phi1_apply] at hphi
    linarith
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀_Ioo.1.trans hx.1, hx.2⟩
    have hg : g1 x < p := hx₀_eq ▸ lemma3_g1_strictAntiOn hx₀_Ioo hx_Ioo hx.1
    have hphi : 0 < phi1 p x := by
      rw [phi1_eq_sub_mul hx_Ioo.1.ne']
      exact mul_pos (sub_pos.mpr hg) (pow_pos hx_Ioo.1 6)
    rw [phi1_apply] at hphi
    linarith
  · intro y ⟨hy_Ioo, hy_zero, _⟩
    have hy_eq : g1 y = p := ((phi1_eq_zero_iff_eq_g1 hy_Ioo.1.ne').mp hy_zero).symm
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · have := lemma3_g1_strictAntiOn hy_Ioo hx₀_Ioo hlt
      linarith
    · rfl
    · have := lemma3_g1_strictAntiOn hx₀_Ioo hy_Ioo hgt
      linarith

/-- Statement 1(iii): for `p ∈ [B₁, ∞)`, `cos x - (sin x / x) ^ 3 < -x ^ 4 / 15 + p * x ^ 6`
holds on `(0, π / 2)`. -/
theorem statement1_iii :
    ∀ p ∈ Set.Ici B1, ∀ x ∈ Set.Ioo 0 (π / 2),
      Real.cos x - (Real.sin x / x) ^ 3 < -x ^ 4 / 15 + B1 * x ^ 6 ∧
        -x ^ 4 / 15 + B1 * x ^ 6 ≤ -x ^ 4 / 15 + p * x ^ 6 := by
  intro p hp x hx
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1.le 6
  have hp' : B1 ≤ p := hp
  refine ⟨?_, by nlinarith⟩
  have hgt : 0 < phi1 B1 x := by
    rw [phi1_eq_sub_mul hx.1.ne']
    exact mul_pos (sub_pos.mpr (g1_lt_B1 hx)) (pow_pos hx.1 6)
  rw [phi1_apply] at hgt
  linarith

end

end Papers.arxiv_2404_05733
