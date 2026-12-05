module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11102.EntireOrder

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# SCV Order Closure, Holomorphic Logarithm, and Fermat Factorization

This module develops, under standard Lean axioms, the algebraic and differential closure
properties of finite SCV Nevanlinna growth order on $\mathbb{C}^n$ (`Fin n → ℂ`), polynomial
Liouville characterization, global holomorphic logarithms of nowhere-vanishing entire functions,
and Fermat circular and constant-product factorizations:

* Vanishing SCV order of constants and multivariate polynomials, non-zero order criterion for
  transcendence (`isTranscendentalEntire_of_scvOrder_ne_zero`), exact integer-order determination
  via upper bounds and ray lower bounds (`scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound`),
  and closure of `IsFiniteSCVOrder` under addition, negation, subtraction, multiplication, affine
  and shift pullbacks, `firstPartial`, and composition of `exp`, `cos`, and `sin` with multivariate
  polynomials.
* Multivariate polynomial Liouville theorem (`exists_mvPolynomial_of_norm_le_pow`), global
  holomorphic logarithms on `Fin n → ℂ` (`exists_holomorphic_log_of_ne_zero`), and
  Borel--Carathéodory exponential-polynomial factorization of nowhere-zero finite-order entire
  functions (`exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder`).
* Entire (`exists_entire_cos_sin_of_sq_add_sq_eq_one`), rational
  (`sq_add_sq_eq_one_iff_exists_rat_param`), and finite-order polynomial-trigonometric
  (`exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one`) parameterizations of the circular Fermat
  equation $f^2 + g^2 = 1$, together with finite-order constant-product factorization
  (`exists_mvPolynomial_of_mul_eq_const`).

## Main declarations

* `Papers.«arxiv-2404.11102».scvOrder_mvPolynomial_eval`,
  `Papers.«arxiv-2404.11102».isTranscendentalEntire_of_scvOrder_ne_zero`,
  `Papers.«arxiv-2404.11102».scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound`,
  `Papers.«arxiv-2404.11102».isFiniteOrderTranscendentalEntire_of_hasSCVOrderLE_of_ray_lower_bound`
* `Papers.«arxiv-2404.11102».IsFiniteSCVOrder.add`,
  `Papers.«arxiv-2404.11102».IsFiniteSCVOrder.mul`,
  `Papers.«arxiv-2404.11102».IsFiniteSCVOrder.comp_affine`,
  `Papers.«arxiv-2404.11102».IsFiniteSCVOrder.shift`,
  `Papers.«arxiv-2404.11102».IsFiniteSCVOrder.firstPartial`
* `Papers.«arxiv-2404.11102».exists_mvPolynomial_of_norm_le_pow`,
  `Papers.«arxiv-2404.11102».exists_holomorphic_log_of_ne_zero`,
  `Papers.«arxiv-2404.11102».exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder`
* `Papers.«arxiv-2404.11102».exists_entire_cos_sin_of_sq_add_sq_eq_one`,
  `Papers.«arxiv-2404.11102».sq_add_sq_eq_one_iff_exists_rat_param`,
  `Papers.«arxiv-2404.11102».exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one`,
  `Papers.«arxiv-2404.11102».exists_mvPolynomial_of_mul_eq_const`

## Source correspondence

In `arXiv:2404.11102`:
* Section 1, Theorem A(i)--(ii) (lines 301--307): `exists_entire_cos_sin_of_sq_add_sq_eq_one`,
  `sq_add_sq_eq_one_iff_exists_rat_param`.
* Section 2 (lines 488--510, finite-order growth properties, Lemmas A--B): `OrderClosure` lemmas,
  `isTranscendentalEntire_of_scvOrder_ne_zero`,
  `scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound`,
  `exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder`,
  `exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one`, `exists_mvPolynomial_of_mul_eq_const`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2404_11102

/-! ### Closure Properties of Finite SCV Order -/

section OrderClosure

/-- For `[NeZero n]`, the spherical proximity of a constant function `w` is `Real.posLog ‖w‖`. -/
@[simp]
theorem scvProximity_const {n : ℕ} [NeZero n] (w : ℂ) (r : ℝ) :
    scvProximity (fun _ : Fin n → ℂ ↦ w) r = Real.posLog ‖w‖ := by
  rw [scvProximity_def]
  split_ifs with hr
  · have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
    have : NeZero (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere :=
      ⟨Measure.toSphere_ne_zero _⟩
    exact average_const _ _
  · rfl

/-- Every constant function on `Fin n → ℂ` has `HasSCVOrderLE` at `0`. -/
theorem hasSCVOrderLE_const {n : ℕ} (w : ℂ) :
    HasSCVOrderLE (fun _ : Fin n → ℂ ↦ w) 0 := by
  intro σ' hσ'
  refine IsBigO.of_bound (Real.posLog ‖w‖ + 1) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  rw [Real.norm_of_nonneg (scvProximity_nonneg _ r),
    Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le σ')]
  have hle : scvProximity (fun _ : Fin n → ℂ ↦ w) r ≤ Real.posLog ‖w‖ := by
    rw [scvProximity_of_pos _ hr_pos, average_eq, smul_eq_mul, integral_const, smul_eq_mul]
    by_cases h0 : (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real univ = 0
    · simp [h0, Real.posLog_nonneg]
    · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have hpos : 0 ≤ Real.posLog ‖w‖ + 1 := add_nonneg Real.posLog_nonneg zero_le_one
  calc scvProximity (fun _ : Fin n → ℂ ↦ w) r
      ≤ Real.posLog ‖w‖ + 1 := hle.trans (by linarith)
    _ ≤ (Real.posLog ‖w‖ + 1) * r ^ σ' :=
        le_mul_of_one_le_right hpos (Real.one_le_rpow hr1 hσ'.le)

/-- Every constant function on `Fin n → ℂ` has SCV order `0`. -/
@[simp]
theorem scvOrder_const {n : ℕ} (w : ℂ) : scvOrder (fun _ : Fin n → ℂ ↦ w) = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  exact (scvOrder_le_ofReal_iff le_rfl).mpr (hasSCVOrderLE_const w)

/-- Every constant function on `Fin n → ℂ` has finite SCV order. -/
theorem isFiniteSCVOrder_const {n : ℕ} (w : ℂ) :
    IsFiniteSCVOrder (fun _ : Fin n → ℂ ↦ w) := by simp

private lemma norm_mvPolynomial_eval_le_pow_totalDegree {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ z : Fin n → ℂ, ‖MvPolynomial.eval z P‖ ≤ K * (1 + ‖z‖) ^ P.totalDegree := by
  let K : ℝ := (∑ m ∈ P.support, ‖P.coeff m‖) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  refine ⟨K, hK, fun z ↦ ?_⟩
  rw [MvPolynomial.eval_eq]
  have h1z : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  calc ‖∑ m ∈ P.support, P.coeff m * ∏ i ∈ m.support, z i ^ m i‖
      ≤ ∑ m ∈ P.support, ‖P.coeff m‖ * ∏ i ∈ m.support, ‖z i‖ ^ m i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, norm_prod]; simp_rw [norm_pow]; exact le_rfl
    _ ≤ ∑ m ∈ P.support, ‖P.coeff m‖ * (1 + ‖z‖) ^ P.totalDegree := by
        refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∏ i ∈ m.support, ‖z i‖ ^ m i
            ≤ ∏ i ∈ m.support, (1 + ‖z‖) ^ m i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)) _
          _ = (1 + ‖z‖) ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (1 + ‖z‖) ^ P.totalDegree :=
              pow_le_pow_right₀ h1z (MvPolynomial.le_totalDegree hm)
    _ = (∑ m ∈ P.support, ‖P.coeff m‖) * (1 + ‖z‖) ^ P.totalDegree := (Finset.sum_mul ..).symm
    _ ≤ K * (1 + ‖z‖) ^ P.totalDegree :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg (by positivity) _)

/-- Every multivariate polynomial `P : MvPolynomial (Fin n) ℂ` satisfies `HasSCVOrderLE` at `0`. -/
theorem hasSCVOrderLE_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    HasSCVOrderLE (fun z ↦ MvPolynomial.eval z P) 0 := by
  by_cases hn : n = 0
  · subst hn
    have heq : (fun z : Fin 0 → ℂ ↦ MvPolynomial.eval z P) = fun _ ↦ MvPolynomial.eval 0 P := by
      ext z; rw [Subsingleton.elim z 0]
    rw [heq]; exact hasSCVOrderLE_const _
  · have : NeZero n := ⟨hn⟩
    rw [hasSCVOrderLE_iff_forall_exp_norm_bound (MvPolynomial.differentiable_eval P) le_rfl]
    intro σ' hσ'
    obtain ⟨K, hK, hP⟩ := norm_mvPolynomial_eval_le_pow_totalDegree P
    let d := P.totalDegree
    let α := σ' / 2
    have hα : 0 < α := half_pos hσ'
    have hlog_rpow (s : ℝ) (hs : 0 ≤ s) :
        (d : ℝ) * Real.log (1 + s) ≤ ((d : ℝ) / α) * (1 + s) ^ α := by
      have h1 : 0 < 1 + s := by linarith
      have h2 : α * Real.log (1 + s) ≤ (1 + s) ^ α := by
        rw [← Real.log_rpow h1]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1 α)]
      have h3 : Real.log (1 + s) ≤ α⁻¹ * (1 + s) ^ α := (le_inv_mul_iff₀ hα).mpr h2
      calc (d : ℝ) * Real.log (1 + s) ≤ (d : ℝ) * (α⁻¹ * (1 + s) ^ α) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
        _ = ((d : ℝ) / α) * (1 + s) ^ α := by ring
    have h1s_α (s : ℝ) (hs : 0 ≤ s) : (1 + s) ^ α ≤ (2 : ℝ) ^ α + (2 : ℝ) ^ α * s ^ α := by
      rcases le_or_gt s 1 with hs1 | hs1
      · calc (1 + s) ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα.le
          _ ≤ (2 : ℝ) ^ α + (2 : ℝ) ^ α * s ^ α := le_add_of_nonneg_right (by positivity)
      · calc (1 + s) ^ α ≤ (2 * s) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα.le
          _ = (2 : ℝ) ^ α * s ^ α := Real.mul_rpow zero_le_two hs
          _ ≤ (2 : ℝ) ^ α + (2 : ℝ) ^ α * s ^ α := le_add_of_nonneg_left (by positivity)
    let K₃ := ((d : ℝ) / α) * (2 : ℝ) ^ α
    obtain ⟨D₂, _, hD₂⟩ := const_mul_rpow_le_const_add_rpow (by positivity : 0 ≤ K₃)
      hα (half_lt_self hσ')
    refine ⟨K * Real.exp (K₃ + D₂), mul_pos hK (Real.exp_pos _), fun z ↦ ?_⟩
    have h1z_pos : 0 < 1 + ‖z‖ := by positivity
    have hpow_exp : (1 + ‖z‖) ^ d = Real.exp ((d : ℝ) * Real.log (1 + ‖z‖)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h1z_pos, Real.rpow_natCast]
    have hexp_le : (d : ℝ) * Real.log (1 + ‖z‖) ≤ K₃ + D₂ + ‖z‖ ^ σ' := by
      have hstep1 := hlog_rpow ‖z‖ (norm_nonneg z)
      have hstep2 : ((d : ℝ) / α) * (1 + ‖z‖) ^ α ≤ K₃ + K₃ * ‖z‖ ^ α := by
        calc ((d : ℝ) / α) * (1 + ‖z‖) ^ α
            ≤ ((d : ℝ) / α) * ((2 : ℝ) ^ α + (2 : ℝ) ^ α * ‖z‖ ^ α) :=
              mul_le_mul_of_nonneg_left (h1s_α ‖z‖ (norm_nonneg z)) (by positivity)
          _ = K₃ + K₃ * ‖z‖ ^ α := by dsimp [K₃]; ring
      linarith [hD₂ ‖z‖ (norm_nonneg z)]
    calc ‖MvPolynomial.eval z P‖
        ≤ K * (1 + ‖z‖) ^ d := hP z
      _ = K * Real.exp ((d : ℝ) * Real.log (1 + ‖z‖)) := by rw [hpow_exp]
      _ ≤ K * Real.exp (K₃ + D₂ + ‖z‖ ^ σ') :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hK.le
      _ = (K * Real.exp (K₃ + D₂)) * Real.exp (‖z‖ ^ σ') := by rw [Real.exp_add, mul_assoc]

/-- Every multivariate polynomial evaluation on `Fin n → ℂ` has SCV order `0`. -/
@[simp]
theorem scvOrder_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    scvOrder (fun z ↦ MvPolynomial.eval z P) = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  exact (scvOrder_le_ofReal_iff le_rfl).mpr (hasSCVOrderLE_mvPolynomial_eval P)

/-- Every multivariate polynomial evaluation on `Fin n → ℂ` has finite SCV order. -/
theorem isFiniteSCVOrder_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteSCVOrder (fun z ↦ MvPolynomial.eval z P) := by simp

/-- Any entire map `f : (Fin n → ℂ) → ℂ` with `scvOrder f ≠ 0` is transcendental
(`IsTranscendentalEntire f`). -/
theorem isTranscendentalEntire_of_scvOrder_ne_zero {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hord : scvOrder f ≠ 0) :
    IsTranscendentalEntire f := by
  rw [isTranscendentalEntire_iff]
  refine ⟨hf, ?_⟩
  rintro ⟨P, hP⟩
  exact hord ((congr_arg scvOrder (funext hP)).trans (scvOrder_mvPolynomial_eval P))

/-- Combining `HasSCVOrderLE f d` with an exponential-of-`t ^ d` lower bound along a non-zero
ray `t ↦ (t : ℂ) • v` determines the exact SCV order `scvOrder f = (d : ENNReal)`. -/
theorem scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound {n : ℕ} [NeZero n]
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {d : ℕ}
    (hupper : HasSCVOrderLE f d) {v : Fin n → ℂ} (hv : v ≠ 0) {c₀ c₁ R₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hray : ∀ t : ℝ, R₀ ≤ t → c₀ * Real.exp (c₁ * t ^ (d : ℝ)) ≤ ‖f ((t : ℂ) • v)‖) :
    scvOrder f = (d : ENNReal) := by
  have hle : scvOrder f ≤ (d : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    exact (scvOrder_le_ofReal_iff (Nat.cast_nonneg d)).mpr hupper
  have hge : (d : ENNReal) ≤ scvOrder f := by
    rw [← ENNReal.ofReal_natCast]
    exact ofReal_le_scvOrder_of_ray_exp_lower_bound hf (Nat.cast_nonneg d) hv hc₀ hc₁ hray
  exact le_antisymm hle hge

/-- When `1 ≤ d`, combining `HasSCVOrderLE f d` with an exponential-of-`t ^ d` ray lower bound
yields `IsFiniteOrderTranscendentalEntire f` together with `scvOrder f = (d : ENNReal)`. -/
theorem isFiniteOrderTranscendentalEntire_of_hasSCVOrderLE_of_ray_lower_bound {n : ℕ}
    [NeZero n] {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {d : ℕ} (hd : 1 ≤ d)
    (hupper : HasSCVOrderLE f d) {v : Fin n → ℂ} (hv : v ≠ 0) {c₀ c₁ R₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hray : ∀ t : ℝ, R₀ ≤ t → c₀ * Real.exp (c₁ * t ^ (d : ℝ)) ≤ ‖f ((t : ℂ) • v)‖) :
    IsFiniteOrderTranscendentalEntire f ∧ scvOrder f = (d : ENNReal) := by
  have hord :=
    scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound hf hupper hv hc₀ hc₁ hray
  refine ⟨isFiniteOrderTranscendentalEntire_iff.mpr ⟨?_, ?_⟩, hord⟩
  · refine isTranscendentalEntire_of_scvOrder_ne_zero hf ?_
    rw [hord]
    exact Nat.cast_ne_zero.mpr (by omega)
  · rw [isFiniteSCVOrder_iff, hord]
    exact ENNReal.natCast_lt_top d

private lemma rpow_le_one_add_rpow_of_le {s A B : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hAB : A ≤ B) :
    s ^ A ≤ 1 + s ^ B := by
  rcases le_or_gt s 1 with h1 | h1
  · exact (Real.rpow_le_one hs h1 hA.le).trans (le_add_of_nonneg_right (Real.rpow_nonneg hs B))
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le hAB).trans (le_add_of_nonneg_left zero_le_one)

private lemma affine_rpow_le_const_add_rpow {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 ≤ s → (a * s + b) ^ A ≤ D + s ^ (A + 1) := by
  obtain ⟨D₁, _, h1⟩ := const_mul_rpow_le_const_add_rpow
    (Real.rpow_nonneg (by positivity) A : 0 ≤ (2 * a) ^ A) hA (by linarith : A < A + 1)
  refine ⟨(2 * b) ^ A + D₁, by positivity, fun s hs ↦ ?_⟩
  have hstep : (a * s + b) ^ A ≤ (2 * b) ^ A + (2 * a) ^ A * s ^ A := by
    rcases le_or_gt (a * s) b with hle | hgt
    · calc (a * s + b) ^ A ≤ (2 * b) ^ A :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA.le
        _ ≤ (2 * b) ^ A + (2 * a) ^ A * s ^ A := le_add_of_nonneg_right (by positivity)
    · calc (a * s + b) ^ A ≤ (2 * (a * s)) ^ A :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA.le
        _ = (2 * a) ^ A * s ^ A := by rw [← mul_assoc, Real.mul_rpow (by positivity) hs]
        _ ≤ (2 * b) ^ A + (2 * a) ^ A * s ^ A := le_add_of_nonneg_left (by positivity)
  linarith [h1 s hs]

/-- Finite SCV order is closed under addition of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.add {n : ℕ} [NeZero n] {f g : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf_ord : IsFiniteSCVOrder f) (hg_ord : IsFiniteSCVOrder g) :
    IsFiniteSCVOrder (fun z ↦ f z + g z) := by
  obtain ⟨A₁, hA₁, C₁, hC₁, hb₁⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  obtain ⟨A₂, hA₂, C₂, hC₂, hb₂⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hg).mp hg_ord
  refine (isFiniteSCVOrder_iff_exists_exp_norm_bound (hf.add hg)).mpr
    ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _),
      (C₁ + C₂) * Real.exp 1, by positivity, fun z ↦ ?_⟩
  have he₁ : Real.exp (‖z‖ ^ A₁) ≤ Real.exp 1 * Real.exp (‖z‖ ^ max A₁ A₂) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rpow_le_one_add_rpow_of_le (norm_nonneg z) hA₁ (le_max_left _ _))
  have he₂ : Real.exp (‖z‖ ^ A₂) ≤ Real.exp 1 * Real.exp (‖z‖ ^ max A₁ A₂) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rpow_le_one_add_rpow_of_le (norm_nonneg z) hA₂ (le_max_right _ _))
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * Real.exp (‖z‖ ^ A₁) + C₂ * Real.exp (‖z‖ ^ A₂) := add_le_add (hb₁ z) (hb₂ z)
    _ ≤ C₁ * (Real.exp 1 * Real.exp (‖z‖ ^ max A₁ A₂)) +
          C₂ * (Real.exp 1 * Real.exp (‖z‖ ^ max A₁ A₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left he₁ hC₁.le) (mul_le_mul_of_nonneg_left he₂ hC₂.le)
    _ = ((C₁ + C₂) * Real.exp 1) * Real.exp (‖z‖ ^ max A₁ A₂) := by ring

/-- Finite SCV order is closed under negation of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.neg {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f) :
    IsFiniteSCVOrder (fun z ↦ -f z) := by
  obtain ⟨A, hA, C, hC, hb⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  exact (isFiniteSCVOrder_iff_exists_exp_norm_bound hf.neg).mpr
    ⟨A, hA, C, hC, fun z ↦ by simpa using hb z⟩

/-- Finite SCV order is closed under subtraction of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.sub {n : ℕ} [NeZero n] {f g : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf_ord : IsFiniteSCVOrder f) (hg_ord : IsFiniteSCVOrder g) :
    IsFiniteSCVOrder (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf_ord.add hf hg.neg (hg_ord.neg hg)

/-- Finite SCV order is closed under scalar multiplication of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.const_mul {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f) (c : ℂ) :
    IsFiniteSCVOrder (fun z ↦ c * f z) := by
  obtain ⟨A, hA, C, hC, hb⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  refine (isFiniteSCVOrder_iff_exists_exp_norm_bound (hf.const_mul c)).mpr
    ⟨A, hA, (‖c‖ + 1) * C, by positivity, fun z ↦ ?_⟩
  calc ‖c * f z‖ = ‖c‖ * ‖f z‖ := norm_mul c (f z)
    _ ≤ (‖c‖ + 1) * (C * Real.exp (‖z‖ ^ A)) :=
        mul_le_mul (by linarith) (hb z) (norm_nonneg _) (by positivity)
    _ = ((‖c‖ + 1) * C) * Real.exp (‖z‖ ^ A) := (mul_assoc ..).symm

/-- Finite SCV order is closed under multiplication of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.mul {n : ℕ} [NeZero n] {f g : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf_ord : IsFiniteSCVOrder f) (hg_ord : IsFiniteSCVOrder g) :
    IsFiniteSCVOrder (fun z ↦ f z * g z) := by
  obtain ⟨A₁, hA₁, C₁, hC₁, hb₁⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  obtain ⟨A₂, hA₂, C₂, hC₂, hb₂⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hg).mp hg_ord
  let M := max A₁ A₂
  have hM : 0 < M := lt_of_lt_of_le hA₁ (le_max_left _ _)
  obtain ⟨D, _, hD⟩ := const_mul_rpow_le_const_add_rpow zero_le_two hM (by linarith : M < M + 1)
  refine (isFiniteSCVOrder_iff_exists_exp_norm_bound (hf.mul hg)).mpr
    ⟨M + 1, by linarith, C₁ * C₂ * Real.exp (2 + D), by positivity, fun z ↦ ?_⟩
  have hsum : ‖z‖ ^ A₁ + ‖z‖ ^ A₂ ≤ 2 + D + ‖z‖ ^ (M + 1) := by
    have h1 := rpow_le_one_add_rpow_of_le (norm_nonneg z) hA₁ (le_max_left A₁ A₂)
    have h2 := rpow_le_one_add_rpow_of_le (norm_nonneg z) hA₂ (le_max_right A₁ A₂)
    have h3 := hD ‖z‖ (norm_nonneg z)
    dsimp [M] at h3 ⊢; linarith
  calc ‖f z * g z‖ = ‖f z‖ * ‖g z‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (‖z‖ ^ A₁)) * (C₂ * Real.exp (‖z‖ ^ A₂)) :=
        mul_le_mul (hb₁ z) (hb₂ z) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (‖z‖ ^ A₁ + ‖z‖ ^ A₂) := by rw [Real.exp_add]; ring
    _ ≤ C₁ * C₂ * Real.exp (2 + D + ‖z‖ ^ (M + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity)
    _ = (C₁ * C₂ * Real.exp (2 + D)) * Real.exp (‖z‖ ^ (M + 1)) := by
        rw [Real.exp_add]; ring

/-- Finite SCV order is closed under continuous linear-plus-translation pullback `z ↦ f (L z + c)`
of an entire function (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.comp_affine {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f)
    (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (c : Fin n → ℂ) :
    IsFiniteSCVOrder (fun z ↦ f (L z + c)) := by
  obtain ⟨A, hA, C, hC, hb⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  obtain ⟨D, _, hD⟩ := affine_rpow_le_const_add_rpow (norm_nonneg L) (norm_nonneg c) hA
  have hdiff : Differentiable ℂ (fun z ↦ f (L z + c)) :=
    hf.comp (L.differentiable.add (differentiable_const c))
  refine (isFiniteSCVOrder_iff_exists_exp_norm_bound hdiff).mpr
    ⟨A + 1, by linarith, C * Real.exp D, by positivity, fun z ↦ ?_⟩
  have hnorm : ‖L z + c‖ ≤ ‖L‖ * ‖z‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (L.le_opNorm z) le_rfl)
  have hrpow : ‖L z + c‖ ^ A ≤ D + ‖z‖ ^ (A + 1) :=
    (Real.rpow_le_rpow (norm_nonneg _) hnorm hA.le).trans (hD ‖z‖ (norm_nonneg z))
  calc ‖f (L z + c)‖ ≤ C * Real.exp (‖L z + c‖ ^ A) := hb (L z + c)
    _ ≤ C * Real.exp (D + ‖z‖ ^ (A + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrpow) hC.le
    _ = (C * Real.exp D) * Real.exp (‖z‖ ^ (A + 1)) := by rw [Real.exp_add, mul_assoc]

/-- Finite SCV order is closed under shifts `z ↦ f (z + c)` of entire functions (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.shift {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f) (c : Fin n → ℂ) :
    IsFiniteSCVOrder (fun z ↦ f (z + c)) :=
  hf_ord.comp_affine hf (ContinuousLinearMap.id ℂ _) c

/-- Shift invariance equivalence for `IsFiniteSCVOrder` on entire functions (`[NeZero n]`). -/
theorem isFiniteSCVOrder_shift_iff {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (c : Fin n → ℂ) :
    IsFiniteSCVOrder (fun z ↦ f (z + c)) ↔ IsFiniteSCVOrder f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift hf c⟩
  have h' := h.shift (hf.comp (differentiable_id.add (differentiable_const c))) (-c)
  simpa using h'

/-- Finite SCV order is closed under continuous linear pullback `z ↦ f (L z)` of entire functions
(`[NeZero n]`). -/
theorem IsFiniteSCVOrder.comp_linear {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f)
    (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    IsFiniteSCVOrder (fun z ↦ f (L z)) := by simpa using hf_ord.comp_affine hf L 0

/-- Finite SCV order is closed under taking the first partial derivative `firstPartial f` of an
entire function (`[NeZero n]`). -/
theorem IsFiniteSCVOrder.firstPartial {n : ℕ} [NeZero n] {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hf_ord : IsFiniteSCVOrder f) :
    IsFiniteSCVOrder (firstPartial f) := by
  obtain ⟨A, hA, C, hC, hb⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hf).mp hf_ord
  obtain ⟨D, _, hD⟩ := affine_rpow_le_const_add_rpow zero_le_one zero_le_one hA
  refine (isFiniteSCVOrder_iff_exists_exp_norm_bound (differentiable_firstPartial hf)).mpr
    ⟨A + 1, by linarith, C * Real.exp D, by positivity, fun z ↦ ?_⟩
  rw [firstPartial_eq_holomorphicTaylorCoeff]
  have htorus : ∀ ζ ∈ (univ : Set (Fin n)).pi (fun j ↦ sphere (z j) 1),
      ‖f ζ‖ ≤ C * Real.exp ((1 * ‖z‖ + 1) ^ A) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ ≤ 1 * ‖z‖ + 1 := by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      have hj : ‖ζ j - z j‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hζ j trivial
      calc ‖ζ j‖ = ‖(ζ j - z j) + z j‖ := by ring_nf
        _ ≤ ‖ζ j - z j‖ + ‖z j‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 1 := by linarith [norm_le_pi_norm z j]
    exact (hb ζ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Real.rpow_le_rpow (norm_nonneg ζ) hζ_norm hA.le)) hC.le)
  have hcauchy := Complex.norm_holomorphicTaylorCoeff_le (U := univ) (c := z) (R := fun _ ↦ 1)
    isOpen_univ hf.differentiableOn (fun _ ↦ zero_lt_one) (subset_univ _) htorus
    (Pi.single 0 (1 : ℕ))
  simp only [inv_one, one_pow, Finset.prod_const_one, mul_one] at hcauchy
  calc ‖Complex.holomorphicTaylorCoeff f z (Pi.single 0 (1 : ℕ))‖
      ≤ C * Real.exp ((1 * ‖z‖ + 1) ^ A) := hcauchy
    _ ≤ C * Real.exp (D + ‖z‖ ^ (A + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hD ‖z‖ (norm_nonneg z))) hC.le
    _ = (C * Real.exp D) * Real.exp (‖z‖ ^ (A + 1)) := by rw [Real.exp_add, mul_assoc]

private lemma exp_norm_mvPolynomial_orderLE {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {B : ℝ} (hB : 0 < B)
    (hg_norm : ∀ w : ℂ, ‖g w‖ ≤ B * Real.exp ‖w‖) :
    HasSCVOrderLE (fun z ↦ g (MvPolynomial.eval z P)) P.totalDegree := by
  have hdiff : Differentiable ℂ (fun z ↦ g (MvPolynomial.eval z P)) :=
    hg.comp (MvPolynomial.differentiable_eval P)
  rw [hasSCVOrderLE_iff_forall_exp_norm_bound hdiff (Nat.cast_nonneg P.totalDegree)]
  intro σ' hσ'
  rcases Nat.eq_zero_or_pos P.totalDegree with hd0 | hd_pos
  · obtain ⟨K, hK, hP⟩ := norm_mvPolynomial_eval_le_pow_totalDegree P
    refine ⟨B * Real.exp K, mul_pos hB (Real.exp_pos K), fun z ↦ ?_⟩
    have hPz : ‖MvPolynomial.eval z P‖ ≤ K := by simpa [hd0] using hP z
    calc ‖g (MvPolynomial.eval z P)‖
        ≤ B * Real.exp ‖MvPolynomial.eval z P‖ := hg_norm _
      _ ≤ B * Real.exp K := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hPz) hB.le
      _ ≤ (B * Real.exp K) * Real.exp (‖z‖ ^ σ') :=
          le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) σ'))
  · obtain ⟨K, hK, hP⟩ := norm_mvPolynomial_eval_le_pow_totalDegree P
    let d := P.totalDegree
    obtain ⟨D, _, hD⟩ := const_mul_rpow_le_const_add_rpow
      (by positivity : 0 ≤ K * (2 : ℝ) ^ d) (Nat.cast_pos.mpr hd_pos) hσ'
    refine ⟨B * Real.exp (K * (2 : ℝ) ^ d + D), by positivity, fun z ↦ ?_⟩
    have h1z : (1 + ‖z‖) ^ d ≤ (2 : ℝ) ^ d + (2 : ℝ) ^ d * ‖z‖ ^ (d : ℝ) := by
      rw [Real.rpow_natCast]
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1
      · calc (1 + ‖z‖) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ ≤ (2 : ℝ) ^ d + (2 : ℝ) ^ d * ‖z‖ ^ d := le_add_of_nonneg_right (by positivity)
      · calc (1 + ‖z‖) ^ d ≤ (2 * ‖z‖) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ = (2 : ℝ) ^ d * ‖z‖ ^ d := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ d + (2 : ℝ) ^ d * ‖z‖ ^ d := le_add_of_nonneg_left (by positivity)
    have hPz : ‖MvPolynomial.eval z P‖ ≤ K * (2 : ℝ) ^ d + D + ‖z‖ ^ σ' := by
      have h1 := hP z
      have h2 : K * (1 + ‖z‖) ^ d ≤ K * (2 : ℝ) ^ d + (K * (2 : ℝ) ^ d) * ‖z‖ ^ (d : ℝ) := by
        calc K * (1 + ‖z‖) ^ d
            ≤ K * ((2 : ℝ) ^ d + (2 : ℝ) ^ d * ‖z‖ ^ (d : ℝ)) :=
              mul_le_mul_of_nonneg_left h1z hK.le
          _ = K * (2 : ℝ) ^ d + (K * (2 : ℝ) ^ d) * ‖z‖ ^ (d : ℝ) := by ring
      linarith [hD ‖z‖ (norm_nonneg z)]
    calc ‖g (MvPolynomial.eval z P)‖
        ≤ B * Real.exp ‖MvPolynomial.eval z P‖ := hg_norm _
      _ ≤ B * Real.exp (K * (2 : ℝ) ^ d + D + ‖z‖ ^ σ') :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hPz) hB.le
      _ = (B * Real.exp (K * (2 : ℝ) ^ d + D)) * Real.exp (‖z‖ ^ σ') := by
          rw [Real.exp_add, mul_assoc]

/-- For `[NeZero n]` and any `P : MvPolynomial (Fin n) ℂ`, `z ↦ Complex.exp (MvPolynomial.eval z P)`
has SCV order at most `P.totalDegree`. -/
theorem hasSCVOrderLE_exp_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    HasSCVOrderLE (fun z ↦ Complex.exp (MvPolynomial.eval z P)) P.totalDegree :=
  exp_norm_mvPolynomial_orderLE P Complex.differentiable_exp zero_lt_one fun w ↦ by
    rw [one_mul, Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm w)

/-- For `[NeZero n]` and any `P : MvPolynomial (Fin n) ℂ`, `z ↦ Complex.cos (MvPolynomial.eval z P)`
has SCV order at most `P.totalDegree`. -/
theorem hasSCVOrderLE_cos_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    HasSCVOrderLE (fun z ↦ Complex.cos (MvPolynomial.eval z P)) P.totalDegree :=
  exp_norm_mvPolynomial_orderLE P Complex.differentiable_cos zero_lt_one fun w ↦ by
    rw [one_mul, Complex.cos, norm_div, Complex.norm_ofNat]
    have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
    have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
    linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]

/-- For `[NeZero n]` and any `P : MvPolynomial (Fin n) ℂ`, `z ↦ Complex.sin (MvPolynomial.eval z P)`
has SCV order at most `P.totalDegree`. -/
theorem hasSCVOrderLE_sin_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    HasSCVOrderLE (fun z ↦ Complex.sin (MvPolynomial.eval z P)) P.totalDegree :=
  exp_norm_mvPolynomial_orderLE P Complex.differentiable_sin zero_lt_one fun w ↦ by
    rw [one_mul, Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
    have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
    linarith [norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))]

/-- `z ↦ Complex.exp (MvPolynomial.eval z P)` has finite SCV order (`[NeZero n]`). -/
theorem isFiniteSCVOrder_exp_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteSCVOrder (fun z ↦ Complex.exp (MvPolynomial.eval z P)) :=
  isFiniteSCVOrder_iff_exists_hasSCVOrderLE.mpr
    ⟨P.totalDegree, Nat.cast_nonneg _, hasSCVOrderLE_exp_mvPolynomial P⟩

/-- `z ↦ Complex.cos (MvPolynomial.eval z P)` has finite SCV order (`[NeZero n]`). -/
theorem isFiniteSCVOrder_cos_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteSCVOrder (fun z ↦ Complex.cos (MvPolynomial.eval z P)) :=
  isFiniteSCVOrder_iff_exists_hasSCVOrderLE.mpr
    ⟨P.totalDegree, Nat.cast_nonneg _, hasSCVOrderLE_cos_mvPolynomial P⟩

/-- `z ↦ Complex.sin (MvPolynomial.eval z P)` has finite SCV order (`[NeZero n]`). -/
theorem isFiniteSCVOrder_sin_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteSCVOrder (fun z ↦ Complex.sin (MvPolynomial.eval z P)) :=
  isFiniteSCVOrder_iff_exists_hasSCVOrderLE.mpr
    ⟨P.totalDegree, Nat.cast_nonneg _, hasSCVOrderLE_sin_mvPolynomial P⟩

end OrderClosure

/-! ### Section 2: Polynomial Liouville, Holomorphic Logarithm, and Fermat Factorization -/

/-- **Multivariate polynomial Liouville theorem**: every entire map `f : (Fin n → ℂ) → ℂ`
satisfying `‖f z‖ ≤ C * (1 + ‖z‖) ^ d` for all `z` equals evaluation of a multivariate polynomial
`P : MvPolynomial (Fin n) ℂ` of total degree at most `d`. -/
theorem exists_mvPolynomial_of_norm_le_pow {n d : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hbound : ∃ C > 0, ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ d) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ d ∧ ∀ z, f z = MvPolynomial.eval z P := by
  classical
  obtain ⟨C, hC, hb⟩ := hbound
  have hvanish (α : Fin n → ℕ) (hα : d < ∑ j, α j) :
      Complex.holomorphicTaylorCoeff f 0 α = 0 := by
    have hnorm_le (r : ℝ) (hr : 1 ≤ r) :
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ≤ C * (2 : ℝ) ^ d * r⁻¹ := by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have htorus : ∀ ζ ∈ (univ : Set (Fin n)).pi (fun _ ↦ sphere (0 : ℂ) r),
          ‖f ζ‖ ≤ C * (1 + r) ^ d := fun ζ hζ ↦ by
        have hζr : ‖ζ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr_pos.le).mpr fun j ↦
          (mem_sphere_zero_iff_norm.mp (hζ j trivial)).le
        exact (hb ζ).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le)
      have hcauchy := Complex.norm_holomorphicTaylorCoeff_le (U := univ) (c := 0)
        (R := fun _ ↦ r) isOpen_univ hf.differentiableOn (fun _ ↦ hr_pos) (subset_univ _)
        htorus α
      rw [Finset.prod_pow_eq_pow_sum] at hcauchy
      set k := ∑ j, α j - d
      have hsplit : ∑ j, α j = d + k := (Nat.add_sub_of_le hα.le).symm
      have hk_pos : 1 ≤ k := Nat.sub_pos_of_lt hα
      have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
      have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
      calc ‖Complex.holomorphicTaylorCoeff f 0 α‖
          ≤ C * (1 + r) ^ d * r⁻¹ ^ (∑ j, α j) := hcauchy
        _ = C * ((1 + r) * r⁻¹) ^ d * r⁻¹ ^ k := by
            rw [hsplit, pow_add, mul_pow]; ring
        _ ≤ C * (2 : ℝ) ^ d * r⁻¹ ^ 1 := by
            have h1r : (1 + r) * r⁻¹ ≤ 2 := by
              rw [add_mul, one_mul, mul_inv_cancel₀ hr_pos.ne']; linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h1r d) hC.le)
              (pow_le_pow_of_le_one hr_inv_pos.le hr_inv_le hk_pos)
              (by positivity) (by positivity)
        _ = C * (2 : ℝ) ^ d * r⁻¹ := by rw [pow_one]
    have htend : Tendsto (fun r : ℝ ↦ C * (2 : ℝ) ^ d * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C * (2 : ℝ) ^ d)
    have hle0 : ‖Complex.holomorphicTaylorCoeff f 0 α‖ ≤ 0 :=
      ge_of_tendsto htend ((eventually_ge_atTop (1 : ℝ)).mono hnorm_le)
    exact norm_le_zero_iff.mp hle0
  let S : Finset (Fin n → ℕ) :=
    (Finset.univ.image (fun e : Fin n → Fin (d + 1) ↦ fun j ↦ (e j : ℕ))).filter
      (fun α ↦ ∑ j, α j ≤ d)
  have hmem_S (α : Fin n → ℕ) : α ∈ S ↔ ∑ j, α j ≤ d := by
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun hle ↦ ⟨?_, hle⟩⟩
    refine ⟨fun j ↦ ⟨α j, Nat.lt_succ_of_le ?_⟩, rfl⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hle
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
      (Complex.holomorphicTaylorCoeff f 0 α)
  refine ⟨P, MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_, fun z ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_monomial_le (Finsupp.equivFunOnFinite.symm α) _).trans ?_
    have hsum_eq : (Finsupp.equivFunOnFinite.symm α).sum (fun _ ↦ id) = ∑ j, α j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
    rw [hsum_eq]; exact (hmem_S α).mp hα
  · let R : Fin n → ℝ := fun _ ↦ ‖z‖ + 1
    have hR (j : Fin n) : 0 < R j := by dsimp [R]; positivity
    have hz_ball : z ∈ (univ : Set (Fin n)).pi (fun j ↦ ball (0 : ℂ) (R j)) := fun j _ ↦ by
      rw [mem_ball_zero_iff]; exact (norm_le_pi_norm z j).trans_lt (by dsimp [R]; linarith)
    have hhas := Complex.hasSum_holomorphicTaylorCoeff (U := univ) (c := 0)
      isOpen_univ hf.differentiableOn hR (subset_univ _) hz_ball
    have hsum_S : HasSum (fun α : Fin n → ℕ ↦
        (∏ j, (z j - (0 : Fin n → ℂ) j) ^ α j) • Complex.holomorphicTaylorCoeff f 0 α)
        (∑ α ∈ S, (∏ j, z j ^ α j) * Complex.holomorphicTaylorCoeff f 0 α) := by
      have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
        (f := fun α : Fin n → ℕ ↦
          (∏ j, (z j - (0 : Fin n → ℂ) j) ^ α j) • Complex.holomorphicTaylorCoeff f 0 α)
        (s := S) (fun α hαS ↦ by
          simp [hvanish α (not_le.mp (mt (hmem_S α).mpr hαS))])
      simpa [smul_eq_mul] using hfin
    rw [hhas.unique hsum_S, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), mul_comm]; rfl

/-- **Global holomorphic logarithm on `Fin n → ℂ`**: every nowhere-vanishing entire map
`u : (Fin n → ℂ) → ℂ` admits an entire map `g : (Fin n → ℂ) → ℂ` with `Complex.exp (g z) = u z`
for all `z`. -/
theorem exists_holomorphic_log_of_ne_zero {n : ℕ} {u : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) (hne : ∀ z, u z ≠ 0) :
    ∃ g : (Fin n → ℂ) → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = u z := by
  let F : (Fin n → ℂ) → ℝ → ℂ := fun z t ↦ fderiv ℂ u (t • z) z / u (t • z)
  have hF_joint : Continuous (fun p : (Fin n → ℂ) × ℝ ↦ F p.1 p.2) := by
    have hu_cd : ContDiff ℂ (1 : ℕ∞) u :=
      (hu.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).contDiff
    have hfderiv_cont : Continuous (fderiv ℂ u) := hu_cd.continuous_fderiv one_ne_zero
    have hsmul_cont : Continuous (fun p : (Fin n → ℂ) × ℝ ↦ p.2 • p.1) :=
      continuous_snd.smul continuous_fst
    have hnum_cont : Continuous (fun p : (Fin n → ℂ) × ℝ ↦ fderiv ℂ u (p.2 • p.1) p.1) :=
      (hfderiv_cont.comp hsmul_cont).clm_apply continuous_fst
    exact hnum_cont.div (hu.continuous.comp hsmul_cont) fun _ ↦ hne _
  let g : (Fin n → ℂ) → ℂ := fun z ↦ Complex.log (u 0) + ∫ t in (0 : ℝ)..1, F z t
  have hg_cont : Continuous g :=
    continuous_const.add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_joint 0 1)
  have hexp_g (z : Fin n → ℂ) : Complex.exp (g z) = u z := by
    let φ : ℝ → ℂ := fun t ↦ Complex.log (u 0) + ∫ s in (0 : ℝ)..t, F z s
    have hFz_cont : Continuous (F z) := hF_joint.comp (continuous_const.prodMk continuous_id)
    have hφ_deriv (t : ℝ) : HasDerivAt φ (F z t) t := by
      simpa [φ] using (hFz_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
        (Complex.log (u 0))
    have hu_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ u (s • z)) (fderiv ℂ u (t • z) z) t := by
      have h1 := ((hu (t • z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const z)
      exact h1
    let ψ : ℝ → ℂ := fun t ↦ u (t • z) * Complex.exp (-φ t)
    have hψ_deriv (t : ℝ) : HasDerivAt ψ 0 t := by
      convert (hu_deriv t).mul (hφ_deriv t).neg.cexp using 1
      dsimp [F]; have hnz : u (t • z) ≠ 0 := hne (t • z); field_simp [hnz]; ring
    have hconst : ψ 1 = ψ 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hψ_deriv t).differentiableAt)
        (fun t ↦ (hψ_deriv t).deriv) 1 0
    have hψ0 : ψ 0 = 1 := by
      simp [ψ, φ, Complex.exp_neg, Complex.exp_log (hne 0), mul_inv_cancel₀ (hne 0)]
    have hψ1 : u z * Complex.exp (-g z) = 1 := by simpa [ψ, φ, g] using hconst.trans hψ0
    calc Complex.exp (g z)
        = (u z * Complex.exp (-g z)) * Complex.exp (g z) := by rw [hψ1, one_mul]
      _ = u z * (Complex.exp (-g z) * Complex.exp (g z)) := mul_assoc ..
      _ = u z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨g, fun z₀ ↦ ?_, hexp_g⟩
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖g z - g z₀‖ < 1 := by
    have h0 : Tendsto (fun z ↦ ‖g z - g z₀‖) (𝓝 z₀) (𝓝 ‖g z₀ - g z₀‖) :=
      (hg_cont.continuousAt.sub continuousAt_const).norm
    rw [sub_self, norm_zero] at h0
    exact h0.eventually (gt_mem_nhds zero_lt_one)
  have hev_log : (fun z ↦ g z) =ᶠ[𝓝 z₀] fun z ↦ Complex.log (u z / u z₀) + g z₀ := by
    filter_upwards [hsmall] with z hz
    have him_abs : |(g z - g z₀).im| < Real.pi :=
      (Complex.abs_im_le_norm _).trans_lt (hz.trans (by linarith [Real.pi_gt_three]))
    have hdiv : u z / u z₀ = Complex.exp (g z - g z₀) := by
      rw [Complex.exp_sub, hexp_g z, hexp_g z₀]
    rw [hdiv, Complex.log_exp (neg_lt_of_abs_lt him_abs) (le_of_abs_le him_abs.le),
      sub_add_cancel]
  have hslit : u z₀ / u z₀ ∈ Complex.slitPlane := by
    rw [div_self (hne z₀)]; exact Complex.one_mem_slitPlane
  have hlog_diff : DifferentiableAt ℂ (fun z ↦ Complex.log (u z / u z₀) + g z₀) z₀ := by
    have h1 : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ u z * (u z₀)⁻¹) z₀ :=
      (hu z₀).mul_const (u z₀)⁻¹
    have h1' : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ u z / u z₀) z₀ := by
      simpa only [div_eq_mul_inv] using h1
    have h2 : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ Complex.log (u z / u z₀)) z₀ :=
      DifferentiableAt.fun_comp' (g := Complex.log) (f := fun z : Fin n → ℂ ↦ u z / u z₀) z₀
        (Complex.differentiableAt_log hslit) h1'
    exact h2.add (differentiableAt_const (g z₀))
  exact hlog_diff.congr_of_eventuallyEq hev_log

/-- **Nowhere-zero finite-order factorization**: for `[NeZero n]`, every nowhere-vanishing entire
map `u : (Fin n → ℂ) → ℂ` of finite SCV order has the form
`u z = Complex.exp (MvPolynomial.eval z P)` for some `P : MvPolynomial (Fin n) ℂ`. -/
theorem exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder {n : ℕ} [NeZero n]
    {u : (Fin n → ℂ) → ℂ} (hu : Differentiable ℂ u) (hne : ∀ z, u z ≠ 0)
    (hu_ord : IsFiniteSCVOrder u) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, u z = Complex.exp (MvPolynomial.eval z P) := by
  obtain ⟨g, hg, hexp⟩ := exists_holomorphic_log_of_ne_zero hu hne
  obtain ⟨A, hA, C, _, hC⟩ := (isFiniteSCVOrder_iff_exists_exp_norm_bound hu).mp hu_ord
  let C₁ := max C 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge
  have hre_le (w : Fin n → ℂ) : (g w).re ≤ Real.log C₁ + ‖w‖ ^ A := by
    have hnorm : Real.exp (g w).re ≤ C₁ * Real.exp (‖w‖ ^ A) := by
      rw [← Complex.norm_exp, hexp w]
      exact (hC w).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
    have hlog := Real.log_le_log (Real.exp_pos _) hnorm
    rwa [Real.log_exp, Real.log_mul hC₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  let d : ℕ := ⌈A⌉₊
  have hAd : A ≤ (d : ℝ) := Nat.le_ceil A
  let K : ℝ := 2 * (Real.log C₁ + 1) + 3 * ‖g 0‖ + (2 : ℝ) ^ (d + 1)
  have hK_pos : 0 < K := by
    have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge
    dsimp [K]; positivity
  have hg_bound (z : Fin n → ℂ) : ‖g z‖ ≤ K * (1 + ‖z‖) ^ d := by
    let φ : ℂ → ℂ := fun ζ ↦ g (ζ • z)
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 2) :=
      (hg.comp (differentiable_id.smul_const z)).differentiableOn
    let M : ℝ := (Real.log C₁ + 1) + (2 : ℝ) ^ d * (1 + ‖z‖) ^ d
    have hM_pos : 0 < M := by
      have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge
      dsimp [M]; positivity
    have hmaps : MapsTo φ (ball 0 2) {w : ℂ | w.re ≤ M} := fun ζ hζ ↦ by
      rw [Set.mem_ofPred_eq]
      have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.mp hζ).le
      have hnorm_smul : ‖ζ • z‖ ≤ 2 + 2 * ‖z‖ := by
        rw [norm_smul]
        linarith [mul_le_mul_of_nonneg_right hζ2 (norm_nonneg z)]
      have hrpow : ‖ζ • z‖ ^ A ≤ (2 : ℝ) ^ d * (1 + ‖z‖) ^ d := by
        calc ‖ζ • z‖ ^ A
            ≤ (2 + 2 * ‖z‖) ^ A := Real.rpow_le_rpow (norm_nonneg _) hnorm_smul hA.le
          _ ≤ (2 + 2 * ‖z‖) ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) hAd
          _ = (2 * (1 + ‖z‖)) ^ d := by rw [Real.rpow_natCast]; ring_nf
          _ = (2 : ℝ) ^ d * (1 + ‖z‖) ^ d := mul_pow _ _ _
      have hre := hre_le (ζ • z); dsimp [φ, M]; linarith
    have hbc := Complex.borelCaratheodory hM_pos hφ_diff hmaps two_pos
      (by simp : (1 : ℂ) ∈ ball 0 2)
    have hφ1 : φ 1 = g z := by simp [φ]
    have hφ0 : φ 0 = g 0 := by simp [φ]
    rw [hφ1, hφ0, norm_one] at hbc
    have h1z_pow : (1 : ℝ) ≤ (1 + ‖z‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg z])
    have hc_nonneg : 0 ≤ 2 * (Real.log C₁ + 1) + 3 * ‖g 0‖ := by
      have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge
      positivity
    calc ‖g z‖
        ≤ 2 * M * 1 / (2 - 1) + ‖g 0‖ * (2 + 1) / (2 - 1) := hbc
      _ = (2 * (Real.log C₁ + 1) + 3 * ‖g 0‖) * 1 + (2 : ℝ) ^ (d + 1) * (1 + ‖z‖) ^ d := by
          dsimp [M]; rw [pow_succ]; ring
      _ ≤ (2 * (Real.log C₁ + 1) + 3 * ‖g 0‖) * (1 + ‖z‖) ^ d +
            (2 : ℝ) ^ (d + 1) * (1 + ‖z‖) ^ d :=
          add_le_add (mul_le_mul_of_nonneg_left h1z_pow hc_nonneg) le_rfl
      _ = K * (1 + ‖z‖) ^ d := by dsimp [K]; ring
  obtain ⟨P, _, hP⟩ := exists_mvPolynomial_of_norm_le_pow hg ⟨K, hK_pos, hg_bound⟩
  exact ⟨P, fun z ↦ by rw [← hexp z, hP z]⟩

private lemma cos_sin_from_exp_log {f g w : ℂ}
    (huv : (f + Complex.I * g) * (f - Complex.I * g) = 1)
    (hexp : Complex.exp w = f + Complex.I * g) :
    f = Complex.cos (-Complex.I * w) ∧ g = Complex.sin (-Complex.I * w) := by
  have hw1 : (-Complex.I * w) * Complex.I = w := by
    calc (-Complex.I * w) * Complex.I = -(Complex.I ^ 2) * w := by ring
      _ = w := by rw [Complex.I_sq]; ring
  have hw2 : -(-Complex.I * w) * Complex.I = -w := by
    calc -(-Complex.I * w) * Complex.I = (Complex.I ^ 2) * w := by ring
      _ = -w := by rw [Complex.I_sq]; ring
  have hneg : Complex.exp (-w) = f - Complex.I * g := by
    rw [Complex.exp_neg, hexp]
    exact (eq_inv_of_mul_eq_one_right huv).symm
  constructor
  · rw [Complex.cos, hw1, hw2, hexp, hneg]; ring
  · rw [Complex.sin]
    have h1 : Complex.exp (-(-Complex.I * w) * Complex.I) = f - Complex.I * g := by
      rw [hw2, hneg]
    have h2 : Complex.exp ((-Complex.I * w) * Complex.I) = f + Complex.I * g := by
      rw [hw1, hexp]
    rw [h1, h2]
    have hg_eq : ((f - Complex.I * g) - (f + Complex.I * g)) * Complex.I / 2 = g := by
      calc ((f - Complex.I * g) - (f + Complex.I * g)) * Complex.I / 2
          = -(Complex.I ^ 2) * g := by ring
        _ = g := by rw [Complex.I_sq]; ring
    exact hg_eq.symm

/-- **Entire Circular Equation Factorization (Saleeby)**: two entire maps `f, g : (Fin n → ℂ) → ℂ`
satisfy `f z ^ 2 + g z ^ 2 = 1` for all `z` if and only if there exists an entire map
`h : (Fin n → ℂ) → ℂ` with `f z = Complex.cos (h z)` and `g z = Complex.sin (h z)` for all `z`. -/
theorem exists_entire_cos_sin_of_sq_add_sq_eq_one {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    (∀ z, f z ^ 2 + g z ^ 2 = 1) ↔
      ∃ h : (Fin n → ℂ) → ℂ, Differentiable ℂ h ∧
        (∀ z, f z = Complex.cos (h z)) ∧ (∀ z, g z = Complex.sin (h z)) := by
  refine ⟨fun hsq ↦ ?_, fun ⟨h, _, hfh, hgh⟩ z ↦ by
    rw [hfh z, hgh z]; exact Complex.cos_sq_add_sin_sq (h z)⟩
  have huv (z : Fin n → ℂ) : (f z + Complex.I * g z) * (f z - Complex.I * g z) = 1 := by
    calc (f z + Complex.I * g z) * (f z - Complex.I * g z)
        = f z ^ 2 - Complex.I ^ 2 * g z ^ 2 := by ring
      _ = f z ^ 2 + g z ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := hsq z
  obtain ⟨w, hw, hexp⟩ := exists_holomorphic_log_of_ne_zero
    (fun z ↦ (hf z).add ((hg z).const_mul Complex.I))
    (fun z ↦ left_ne_zero_of_mul_eq_one (huv z))
  exact ⟨fun z ↦ -Complex.I * w z, hw.const_mul (-Complex.I),
    fun z ↦ (cos_sin_from_exp_log (huv z) (hexp z)).1,
    fun z ↦ (cos_sin_from_exp_log (huv z) (hexp z)).2⟩

/-- **Rational Circular Parameterization**: for `f, g : ℂ` with `f ≠ -1`, `f ^ 2 + g ^ 2 = 1`
holds if and only if there exists `β : ℂ` with `1 + β ^ 2 ≠ 0`,
`f = (1 - β ^ 2) / (1 + β ^ 2)`, and `g = 2 * β / (1 + β ^ 2)`. -/
theorem sq_add_sq_eq_one_iff_exists_rat_param {f g : ℂ} (hf : f ≠ -1) :
    f ^ 2 + g ^ 2 = 1 ↔
      ∃ β : ℂ, 1 + β ^ 2 ≠ 0 ∧ f = (1 - β ^ 2) / (1 + β ^ 2) ∧
        g = 2 * β / (1 + β ^ 2) := by
  constructor
  · intro hsq
    have h1f : 1 + f ≠ 0 := fun h0 ↦ hf (by linear_combination h0)
    have hg2 : g ^ 2 = 1 - f ^ 2 := by linear_combination hsq
    have hden : 1 + (g / (1 + f)) ^ 2 = 2 / (1 + f) := by
      field_simp [h1f]; rw [hg2]; ring
    have hnum : 1 - (g / (1 + f)) ^ 2 = 2 * f / (1 + f) := by
      field_simp [h1f]; rw [hg2]; ring
    refine ⟨g / (1 + f), ?_, ?_, ?_⟩
    · rw [hden]; exact div_ne_zero two_ne_zero h1f
    · rw [hnum, hden]; field_simp [h1f]
    · rw [hden]; field_simp [h1f]
  · rintro ⟨β, hβ, rfl, rfl⟩
    field_simp [hβ]
    ring

/-- **Finite-Order Circular Factorization**: for `[NeZero n]`, if `f, g : (Fin n → ℂ) → ℂ` are
entire of finite SCV order and satisfy `f z ^ 2 + g z ^ 2 = 1` for all `z`, then there exists a
multivariate polynomial `P : MvPolynomial (Fin n) ℂ` such that `f z = Complex.cos (eval z P)` and
`g z = Complex.sin (eval z P)` for all `z`. -/
theorem exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one {n : ℕ} [NeZero n]
    {f g : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf_ord : IsFiniteSCVOrder f) (hg_ord : IsFiniteSCVOrder g)
    (hsq : ∀ z, f z ^ 2 + g z ^ 2 = 1) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      (∀ z, f z = Complex.cos (MvPolynomial.eval z P)) ∧
      (∀ z, g z = Complex.sin (MvPolynomial.eval z P)) := by
  have huv (z : Fin n → ℂ) : (f z + Complex.I * g z) * (f z - Complex.I * g z) = 1 := by
    calc (f z + Complex.I * g z) * (f z - Complex.I * g z)
        = f z ^ 2 - Complex.I ^ 2 * g z ^ 2 := by ring
      _ = f z ^ 2 + g z ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := hsq z
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder
    (fun z ↦ (hf z).add ((hg z).const_mul Complex.I))
    (fun z ↦ left_ne_zero_of_mul_eq_one (huv z))
    (hf_ord.add hf (hg.const_mul Complex.I) (hg_ord.const_mul hg Complex.I))
  refine ⟨MvPolynomial.C (-Complex.I) * Q, fun z ↦ ?_, fun z ↦ ?_⟩
  · simpa using (cos_sin_from_exp_log (huv z) (hQ z).symm).1
  · simpa using (cos_sin_from_exp_log (huv z) (hQ z).symm).2

/-- If an entire function `f` of the form `z ↦ c₁ * cos (eval z P) + c₂ * sin (eval z P) + c₃` is
transcendental (`IsTranscendentalEntire f`), then `P` cannot be a constant polynomial. -/
theorem not_exists_eq_C_of_isTranscendentalEntire_cos_sin {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {P : MvPolynomial (Fin n) ℂ} {c₁ c₂ c₃ : ℂ} (htr : IsTranscendentalEntire f)
    (hf : ∀ z, f z = c₁ * Complex.cos (MvPolynomial.eval z P) +
      c₂ * Complex.sin (MvPolynomial.eval z P) + c₃) :
    ¬ ∃ w : ℂ, P = MvPolynomial.C w := by
  rintro ⟨w, rfl⟩
  refine htr.2 ⟨MvPolynomial.C (c₁ * Complex.cos w + c₂ * Complex.sin w + c₃), fun z ↦ ?_⟩
  simp [hf z]

/-- **Finite-Order Constant-Product Factorization**: for `[NeZero n]`, if `u : (Fin n → ℂ) → ℂ` is
entire of finite SCV order and `u z * v z = K` for all `z` with `K ≠ 0` and `s ^ 2 = K`, then
there exists `P : MvPolynomial (Fin n) ℂ` such that `u z = s * Complex.exp (eval z P)` and
`v z = s * Complex.exp (-eval z P)` for all `z`. -/
theorem exists_mvPolynomial_of_mul_eq_const {n : ℕ} [NeZero n] {u v : (Fin n → ℂ) → ℂ}
    {K s : ℂ} (hu : Differentiable ℂ u) (hu_ord : IsFiniteSCVOrder u)
    (hK : K ≠ 0) (hs : s ^ 2 = K) (huv : ∀ z, u z * v z = K) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      (∀ z, u z = s * Complex.exp (MvPolynomial.eval z P)) ∧
      (∀ z, v z = s * Complex.exp (-MvPolynomial.eval z P)) := by
  have hs_ne : s ≠ 0 := fun hs0 ↦ hK (by rw [← hs, hs0, zero_pow two_ne_zero])
  obtain ⟨P, hP⟩ := exists_mvPolynomial_exp_of_ne_zero_of_isFiniteSCVOrder
    (hu.const_mul s⁻¹)
    (fun z ↦ mul_ne_zero (inv_ne_zero hs_ne) fun huz0 ↦ hK (by rw [← huv z, huz0, zero_mul]))
    (hu_ord.const_mul hu s⁻¹)
  have huz (z : Fin n → ℂ) : u z = s * Complex.exp (MvPolynomial.eval z P) := by
    calc u z = s * (s⁻¹ * u z) := by rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
      _ = s * Complex.exp (MvPolynomial.eval z P) := by rw [← hP z]
  refine ⟨P, huz, fun z ↦ ?_⟩
  have hvz := huv z
  rw [huz z, ← hs] at hvz
  have hexp_ne : Complex.exp (MvPolynomial.eval z P) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero hs_ne hexp_ne)
  rw [hvz, Complex.exp_neg]
  field_simp [hs_ne, hexp_ne]

end Papers.arxiv_2404_11102
