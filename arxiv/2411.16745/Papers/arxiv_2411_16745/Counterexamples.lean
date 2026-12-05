module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Gasnikov, M. S. Alkousa, A. V.
   Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh, "On quasi-convex smooth
   optimization problems by a comparison oracle", arXiv:2411.16745,
   https://arxiv.org/abs/2411.16745. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16745.ComparisonAdaNGD

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Source-Errata Counterexamples and Non-Vacuity Witnesses

This module proves compiling counterexamples under standard Lean axioms for the five localized
source discrepancies in A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn, F. S. Stonyakin,
I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth optimization problems by a comparison
oracle*, `arXiv:2411.16745` (`mainFullpaper.tex`), together with a
2D non-vacuity witness showing that all hypotheses of repaired Theorem 4.4 (`comparisonAdaNGD_rate`
and `exists_gamma_comparisonAdaNGD_rate`) are jointly inhabited on a non-degenerate objective whose
initial iterate is not yet `ε`-optimal.

## Main declarations

- `not_exists_global_grad_lower_bound` and `counterexample_def_strictlyQuasiconvex_global_bound`:
  disproves the global gradient lower bound `∃ γ > 0, ∀ y, γ ≤ ‖∇ f(y)‖` in Definition 2.1
  (`def:quasiconvex`, lines 130–133).
- `counterexample_nesterov_lemma`: disproves literal Lemma 2.2 (lines 148–157) for a smooth
  quasiconvex function at a non-minimal stationary point.
- `counterexample_gde_tournament_sqrt2`: disproves the literal `√2 Δ` tournament guarantee in
  Step 3 of Algorithm 2 (`alg:comparison-GDE`, line 206) for `n = 3`.
- `gdeBinarySearchStepPaper` and `counterexample_gde_binarySearch_swapped_branch`: disproves the
  literal swapped binary-search branch direction in Step 4 of Algorithm 2 (line 210).
- `not_exists_global_diameter_bound`: disproves the global bounded-domain condition
  `∀ x ∈ ℝ^n, ‖x - x_*‖ ≤ D` in Algorithms 3–4 and Lemma 4.3 (lines 245, 262, 341).
- `counterexample_comparisonAdaNGD_hardcoded_gamma`: disproves Lemma 4.3 and Theorem 4.4 when
  `γ := ε` is hardcoded in Algorithm 3 (lines 246, 340–367), on a smooth strictly quasiconvex
  quadratic whose iterates all remain inside `closedBall x_* D`.
- `nonvacuity_comparisonAdaNGD_fin_two`: concrete 2D non-vacuity instantiation of
  `comparisonAdaNGD_rate` and `exists_gamma_comparisonAdaNGD_rate` on `EuclideanSpace ℝ (Fin 2)`
  starting from `(1, 1)` (where `v_f(x₁, x_*) = √2 > ε = 1`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_16745

/-! ### Quadratic model helpers -/

section QuadraticHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_half_mul_norm_sq (c : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) (innerSL ℝ (c • x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hden : 0 < |c / 2| + 1 := by positivity
  refine Metric.eventually_nhds_iff.2 ⟨ε / (|c / 2| + 1), div_pos hε hden, fun h hh ↦ ?_⟩
  have hrem : (c / 2) * ‖x + h‖ ^ 2 - (c / 2) * ‖x‖ ^ 2 - (innerSL ℝ (c • x)) h =
      (c / 2) * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, innerSL_apply_apply, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg h)]
  have hh_lt : ‖h‖ < ε / (|c / 2| + 1) := by simpa [dist_zero_right] using hh
  have hmul : |c / 2| * ‖h‖ ≤ ε := by
    have h1 : |c / 2| * ‖h‖ ≤ (|c / 2| + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    have h2 : (|c / 2| + 1) * ‖h‖ < ε := (lt_div_iff₀' hden).1 hh_lt
    linarith
  calc |c / 2| * ‖h‖ ^ 2 = (|c / 2| * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

private lemma hasLipschitzGrad_half_mul_norm_sq {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) (fun y : E ↦ L • y) := by
  refine ⟨hL, hasFDerivAt_half_mul_norm_sq L, fun x y ↦ ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]

private lemma isStrictlyQuasiconvex_half_mul_norm_sq {L : ℝ} (hL : 0 < L) :
    IsStrictlyQuasiconvex (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) (fun y : E ↦ L • y) 0 := by
  refine isStrictlyQuasiconvex_iff.2 ⟨?_, ?_, ?_⟩
  · refine quasiconvexOn_of_inner_grad_nonpos (hasFDerivAt_half_mul_norm_sq L) fun x y hle ↦ ?_
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
    have hnorm : ‖y‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    rw [inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hprod : ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith
  · intro y _
    change (L / 2) * ‖(0 : E)‖ ^ 2 ≤ (L / 2) * ‖y‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · intro y hy h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hy
    have hy0 : y = 0 := (smul_eq_zero.1 h0).resolve_left hL.ne'
    rw [hy0] at hy
    simp at hy

omit [InnerProductSpace ℝ E] in
private lemma unique_min_half_mul_norm_sq {L : ℝ} (hL : 0 < L) (y : E)
    (hy : (L / 2) * ‖y‖ ^ 2 ≤ (L / 2) * ‖(0 : E)‖ ^ 2) : y = 0 := by
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hy
  have hsq : ‖y‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
  exact norm_eq_zero.1 hnorm

end QuadraticHelpers

/-! ### Erratum 1: Definition 2.1 global uniform gradient lower bound -/

section Erratum1

/-- Every differentiable function attaining a global minimum at `xStar` has vanishing gradient
`g xStar = 0`, and therefore cannot satisfy a global uniform positive gradient lower bound
`∃ γ > 0, ∀ y, γ ≤ ‖g y‖` (disproving Definition `def:quasiconvex`, lines 130–133). -/
theorem not_exists_global_grad_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hmin : IsMinOn f Set.univ xStar) :
    g xStar = 0 ∧ ¬ ∃ γ > 0, ∀ y : E, γ ≤ ‖g y‖ := by
  have hloc : IsLocalMin f xStar := hmin.isLocalMin Filter.univ_mem
  have hzero_fderiv : innerSL ℝ (g xStar) = 0 := hloc.hasFDerivAt_eq_zero hf
  have hinner : ⟪g xStar, g xStar⟫ = 0 := by
    have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L (g xStar)) hzero_fderiv
    simpa [innerSL_apply_apply] using h
  have hgx : g xStar = 0 := inner_self_eq_zero.1 hinner
  refine ⟨hgx, ?_⟩
  rintro ⟨γ, hγ, hbound⟩
  have h := hbound xStar
  rw [hgx, norm_zero] at h
  linarith

/-- Concrete 2D counterexample to the global uniform gradient lower bound in Definition 2.1
(`def:quasiconvex`, lines 130–133): `f(x) = (1 / 2) * ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` is
`1`-smooth and strictly quasiconvex with unique global minimizer `0`, yet has no global positive
gradient lower bound. -/
theorem counterexample_def_strictlyQuasiconvex_global_bound :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsStrictlyQuasiconvex f g xStar ∧
      (∀ y, f y ≤ f xStar → y = xStar) ∧
      ¬ ∃ γ > 0, ∀ y, γ ≤ ‖g y‖ := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ (1 : ℝ) • x, 0,
    hasLipschitzGrad_half_mul_norm_sq zero_le_one,
    isStrictlyQuasiconvex_half_mul_norm_sq zero_lt_one,
    unique_min_half_mul_norm_sq zero_lt_one,
    (not_exists_global_grad_lower_bound
      (hasFDerivAt_half_mul_norm_sq 1 0)
      (isStrictlyQuasiconvex_iff.1 (isStrictlyQuasiconvex_half_mul_norm_sq zero_lt_one)).2.1).2⟩

end Erratum1

/-! ### Erratum 2: Lemma 2.2 (Nesterov's Lemma) at a non-minimal stationary point -/

section Erratum2

private def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private def hermiteStepDeriv (t : ℝ) : ℝ :=
  let s := min (max t 0) 1
  6 * s * (1 - s)

private lemma hermiteStep_monotone : Monotone hermiteStep := by
  intro a b hab
  simp only [hermiteStep]
  split_ifs with ha0 hb0 hb1 ha1 hb0' hb1' ha1' hb0''
  all_goals try linarith
  · have h : 3 * b ^ 2 - 2 * b ^ 3 = b ^ 2 * (3 - 2 * b) := by ring
    nlinarith
  · have h : 3 * b ^ 2 - 2 * b ^ 3 - (3 * a ^ 2 - 2 * a ^ 3) =
        (b - a) * (3 * (b + a) - 2 * (b ^ 2 + b * a + a ^ 2)) := by ring
    have hfac : 0 ≤ 3 * (b + a) - 2 * (b ^ 2 + b * a + a ^ 2) := by nlinarith
    nlinarith
  · have h : 1 - (3 * a ^ 2 - 2 * a ^ 3) = (1 - a) ^ 2 * (1 + 2 * a) := by ring
    nlinarith

private lemma hasDerivAt_hermiteStep (t : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hval : hermiteStepDeriv t = 0 := by
      simp [hermiteStepDeriv, max_eq_right ht0.le]
    rw [hval]
    have hev : hermiteStep =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      simp [hermiteStep, hs.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : hermiteStepDeriv 0 = 0 := by simp [hermiteStepDeriv]
    rw [hval, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    refine Metric.eventually_nhds_iff.2 ⟨min 1 (ε / 3), lt_min zero_lt_one (by positivity), ?_⟩
    intro h hh
    have hlt : ‖h‖ < min 1 (ε / 3) := by simpa [dist_zero_right] using hh
    have hh1 : |h| < 1 := by simpa [Real.norm_eq_abs] using lt_of_lt_of_le hlt (min_le_left _ _)
    have hhε : |h| < ε / 3 := by
      simpa [Real.norm_eq_abs] using lt_of_lt_of_le hlt (min_le_right _ _)
    have h0 : hermiteStep 0 = 0 := by simp [hermiteStep]
    rw [zero_add, h0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hbound : |hermiteStep h| ≤ 3 * |h| ^ 2 := by
      simp only [hermiteStep]
      split_ifs with h1 h2
      · rw [abs_zero]; positivity
      · have hpos : 0 ≤ 3 * h ^ 2 - 2 * h ^ 3 := by nlinarith
        rw [abs_of_nonneg hpos, sq_abs]
        nlinarith
      · exfalso; linarith [(abs_lt.1 hh1).2]
    calc |hermiteStep h| ≤ 3 * |h| ^ 2 := hbound
      _ = (3 * |h|) * |h| := by ring
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hval : hermiteStepDeriv t = 6 * t * (1 - t) := by
        simp [hermiteStepDeriv, max_eq_left ht0.le, min_eq_left ht1.le]
      rw [hval]
      have hev : hermiteStep =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [hermiteStep, not_le.2 hs.1, hs.2.le]
      have hpoly : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).sub
          ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)) using 1
        ring
      exact hpoly.congr_of_eventuallyEq hev
    · have hval : hermiteStepDeriv 1 = 0 := by simp [hermiteStepDeriv]
      rw [hval, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      refine Metric.eventually_nhds_iff.2 ⟨min 1 (ε / 3), lt_min zero_lt_one (by positivity), ?_⟩
      intro h hh
      have hlt : ‖h‖ < min 1 (ε / 3) := by simpa [dist_zero_right] using hh
      have hh1 : |h| < 1 := by simpa [Real.norm_eq_abs] using lt_of_lt_of_le hlt (min_le_left _ _)
      have hhε : |h| < ε / 3 := by
        simpa [Real.norm_eq_abs] using lt_of_lt_of_le hlt (min_le_right _ _)
      have h1 : hermiteStep 1 = 1 := by simp [hermiteStep]; norm_num
      rw [h1, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      have hbound : |hermiteStep (1 + h) - 1| ≤ 3 * |h| ^ 2 := by
        simp only [hermiteStep]
        split_ifs with ha hb
        · exfalso; linarith [(abs_lt.1 hh1).1]
        · have hdiff : 3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1 = -(3 * h ^ 2 + 2 * h ^ 3) := by ring
          rw [hdiff, abs_neg]
          have hnonneg : 0 ≤ 3 * h ^ 2 + 2 * h ^ 3 := by nlinarith [(abs_lt.1 hh1).1]
          rw [abs_of_nonneg hnonneg, sq_abs]
          nlinarith
        · simp [sq_nonneg]
      calc |hermiteStep (1 + h) - 1| ≤ 3 * |h| ^ 2 := hbound
        _ = (3 * |h|) * |h| := by ring
        _ ≤ ε * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
    · have hval : hermiteStepDeriv t = 0 := by
        have hmax : max t 0 = t := max_eq_left (by linarith)
        have hmin : min t 1 = 1 := min_eq_right ht1.le
        simp [hermiteStepDeriv, hmax, hmin]
      rw [hval]
      have hev : hermiteStep =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        have hs' : 1 < s := hs
        have h1 : ¬ s ≤ 0 := by linarith
        have h2 : ¬ s ≤ 1 := by linarith
        simp [hermiteStep, h1, h2]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

private lemma hermiteStepDeriv_lipschitz (a b : ℝ) :
    |hermiteStepDeriv a - hermiteStepDeriv b| ≤ 6 * |a - b| := by
  set sa : ℝ := min (max a 0) 1
  set sb : ℝ := min (max b 0) 1
  have hsa0 : 0 ≤ sa := le_min (le_max_right a 0) zero_le_one
  have hsa1 : sa ≤ 1 := min_le_right _ _
  have hsb0 : 0 ≤ sb := le_min (le_max_right b 0) zero_le_one
  have hsb1 : sb ≤ 1 := min_le_right _ _
  have hfactor : hermiteStepDeriv a - hermiteStepDeriv b = 6 * (sa - sb) * (1 - (sa + sb)) := by
    simp only [hermiteStepDeriv, sa, sb]
    ring
  have habs_mid : |1 - (sa + sb)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hclamp : |sa - sb| ≤ |a - b| := by
    have h1 : |max a 0 - max b 0| ≤ |a - b| := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb, abs_le]
      all_goals constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    have h2 : |sa - sb| ≤ |max a 0 - max b 0| := by
      set u : ℝ := max a 0
      set v : ℝ := max b 0
      change |min u 1 - min v 1| ≤ |u - v|
      rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv <;>
        simp only [min_eq_left, min_eq_right, hu, hv, abs_le]
      all_goals constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    exact h2.trans h1
  rw [hfactor, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc 6 * |sa - sb| * |1 - (sa + sb)|
      ≤ 6 * |sa - sb| * 1 := mul_le_mul_of_nonneg_left habs_mid (by positivity)
    _ = 6 * |sa - sb| := mul_one _
    _ ≤ 6 * |a - b| := mul_le_mul_of_nonneg_left hclamp (by norm_num)

/-- Counterexample to literal Lemma 2.2 (Nesterov's Lemma, lines 148–157): on
`EuclideanSpace ℝ (Fin 2)`, the `6`-smooth quasiconvex function `f(x) = hermiteStep(x₀)` attains
its global minimum `0` at `xStar = 0`, yet at the stationary point `y = e₀` (where `g y = 0` and
`v_f(y, x_*) = 0`), we have `ω(v_f(y, x_*)) = 0 < 1 = f(y) - f(x_*)`. -/
theorem counterexample_nesterov_lemma :
    ∃ (L : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar y : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧
      TauCeti.HasLipschitzGrad L f g ∧
      QuasiconvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      nesterovModulus f xStar (nesterovV g y xStar) < f y - f xStar := by
  let i0 : Fin 2 := 0
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i0 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hermiteStep (x.ofLp i0)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ hermiteStepDeriv (x.ofLp i0) • e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i0) (innerSL ℝ e0) x := by
    intro x
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i0) = fun z ↦ (innerSL ℝ e0) z := by
      ext z
      simp [e0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (g x)) x := by
    intro x
    have hcomp := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_hermiteStep (x.ofLp i0)) (hcoord x)
    have hsmul : hermiteStepDeriv (x.ofLp i0) • innerSL ℝ e0 = innerSL ℝ (g x) := by
      ext v
      simp [g, innerSL_apply_apply]
    simpa [f, Function.comp_def, hsmul] using hcomp
  have hf_lip : TauCeti.HasLipschitzGrad 6 f g := by
    refine ⟨by norm_num, hf_fderiv, fun x y ↦ ?_⟩
    dsimp only [g]
    rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    have h1 := hermiteStepDeriv_lipschitz (x.ofLp i0) (y.ofLp i0)
    have h2 : |x.ofLp i0 - y.ofLp i0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i0
    linarith
  have hf_qc : QuasiconvexOn ℝ Set.univ f := by
    refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : (a • x + b • y).ofLp i0 ≤ max (x.ofLp i0) (y.ofLp i0) := by
      change a * x.ofLp i0 + b * y.ofLp i0 ≤ _
      calc a * x.ofLp i0 + b * y.ofLp i0
          ≤ a * max (x.ofLp i0) (y.ofLp i0) + b * max (x.ofLp i0) (y.ofLp i0) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max (x.ofLp i0) (y.ofLp i0) := by ring
        _ = max (x.ofLp i0) (y.ofLp i0) := by rw [hab, one_mul]
    calc f (a • x + b • y)
        ≤ hermiteStep (max (x.ofLp i0) (y.ofLp i0)) := hermiteStep_monotone hcomb
      _ = max (f x) (f y) := by
          rcases le_total (x.ofLp i0) (y.ofLp i0) with h | h
          · rw [max_eq_right h, max_eq_right (hermiteStep_monotone h)]
          · rw [max_eq_left h, max_eq_left (hermiteStep_monotone h)]
  have hmin : IsMinOn f Set.univ 0 := by
    intro x _
    change hermiteStep 0 ≤ hermiteStep (x.ofLp i0)
    simp only [hermiteStep, le_refl, ↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · nlinarith
    · exact zero_le_one
  refine ⟨6, f, g, 0, e0, by norm_num, hf_lip, hf_qc, hmin, ?_⟩
  have hcoord_e0 : e0.ofLp i0 = 1 := by simp [e0, EuclideanSpace.single]
  have hge0 : g e0 = 0 := by
    dsimp only [g]
    rw [hcoord_e0]
    simp [hermiteStepDeriv]
  have hfe0 : f e0 = 1 := by
    dsimp only [f]
    rw [hcoord_e0]
    simp [hermiteStep]
    norm_num
  have hf0 : f 0 = 0 := by simp [f, hermiteStep]
  rw [nesterovV_of_grad_eq_zero hge0, nesterovModulus_zero, hfe0, hf0]
  norm_num

end Erratum2

/-! ### Erratum 3: Algorithm 2 tournament slack and swapped binary-search branch -/

section Erratum3

/-- Counterexample to the literal `√2 Δ` tournament guarantee in Step 3 of Algorithm 2
(`alg:comparison-GDE`, line 206): for `n = 3`, `L = 1`, `Δ = 1`, and the `1`-smooth quadratic
`f(x) = -(1 / 2) ‖x‖² + ⟪(10, 9, 8), x⟫` at `x = 0` with `stdComparisonOracle f`, all coordinate
signs are `+1`, the sequential tournament selects `i* = 2` (with `g₂ = 8`), and
`g₂ < g₀ - √2 Δ`. -/
theorem counterexample_gde_tournament_sqrt2 :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (O : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (x : EuclideanSpace ℝ (Fin 3)),
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsComparisonOracle f O ∧
      (∀ i : Fin 3, gdeSign O 1 1 x i = 1) ∧
      gdeSign O 1 1 x (gdeApproxMaxIdx (by omega) O 1 1 x) *
          (g x).ofLp (gdeApproxMaxIdx (by omega) O 1 1 x) <
        gdeSign O 1 1 x ⟨0, by omega⟩ * (g x).ofLp ⟨0, by omega⟩ - Real.sqrt 2 * 1 := by
  let b : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i.1 = 0 then (10 : ℝ) else if i.1 = 1 then 9 else 8
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ((-1 : ℝ) / 2) * ‖x‖ ^ 2 + ⟪b, x⟫
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ (-1 : ℝ) • x + b
  let O := stdComparisonOracle f
  have hf_lip : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := hasFDerivAt_half_mul_norm_sq (-1 : ℝ) x
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪b, y⟫) (innerSL ℝ b) x :=
        (innerSL ℝ b).hasFDerivAt
      have hlin : innerSL ℝ ((-1 : ℝ) • x) + innerSL ℝ b = innerSL ℝ (g x) := by
        ext v
        simp [g, innerSL_apply_apply]
      rw [← hlin]
      exact h1.add h2
    · dsimp only [g]
      have hsub : ((-1 : ℝ) • x + b) - ((-1 : ℝ) • y + b) = -(x - y) := by
        simp only [neg_smul, one_smul]
        abel
      rw [hsub, norm_neg, one_mul]
  have hf0 : f 0 = 0 := by simp [f]
  have hdp_val : ∀ v : EuclideanSpace ℝ (Fin 3),
      f (0 + (2 * 1 / 1 : ℝ) • v) - f 0 = 2 * ⟪b, v⟫ - 2 * ‖v‖ ^ 2 := by
    intro v
    simp only [f, hf0, zero_add, sub_zero, show (2 * 1 / 1 : ℝ) = 2 by norm_num,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), inner_smul_right]
    ring
  have hsign : ∀ i : Fin 3, gdeSign O 1 1 0 i = 1 := by
    intro i
    rw [gdeSign_def, directionalPreference_def]
    apply stdComparisonOracle_of_le
    have hdiff := hdp_val (EuclideanSpace.single i (1 : ℝ))
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hinner : ⟪b, EuclideanSpace.single i (1 : ℝ)⟫ = b.ofLp i := by
      simp [EuclideanSpace.inner_single_right]
    have hb_ge : (8 : ℝ) ≤ b.ofLp i := by
      fin_cases i <;> simp [b] <;> norm_num
    rw [hnorm, hinner] at hdiff
    linarith
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpair_neg : ∀ (i j : Fin 3), i ≠ j → b.ofLp i - b.ofLp j = 1 →
      directionalPreference O 1 1 0
        ((1 / Real.sqrt 2) •
          (gdeSign O 1 1 0 i • EuclideanSpace.single i (1 : ℝ) -
            gdeSign O 1 1 0 j • EuclideanSpace.single j (1 : ℝ))) = -1 := by
    intro i j hij hbij
    set v : EuclideanSpace ℝ (Fin 3) :=
      (1 / Real.sqrt 2) •
        (gdeSign O 1 1 0 i • EuclideanSpace.single i (1 : ℝ) -
          gdeSign O 1 1 0 j • EuclideanSpace.single j (1 : ℝ))
    rw [directionalPreference_def]
    apply stdComparisonOracle_of_lt
    have hdiff := hdp_val v
    have horth : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
      rw [EuclideanSpace.inner_single_right]
      simp [EuclideanSpace.single, hij.symm]
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      dsimp [v]
      rw [hsign i, hsign j, one_smul, one_smul, norm_smul, mul_pow,
        norm_sub_sq_real, horth]
      have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      rw [hni, hnj, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hv_inner : ⟪b, v⟫ = 1 / Real.sqrt 2 := by
      dsimp [v]
      have hbi : ⟪b, EuclideanSpace.single i (1 : ℝ)⟫ = b.ofLp i := by
        simp [EuclideanSpace.inner_single_right]
      have hbj : ⟪b, EuclideanSpace.single j (1 : ℝ)⟫ = b.ofLp j := by
        simp [EuclideanSpace.inner_single_right]
      rw [hsign i, hsign j, one_smul, one_smul, inner_smul_right, inner_sub_right, hbi, hbj, hbij,
        mul_one]
    have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.2 (by norm_num))).2 hsqrt2_gt
    rw [hv_norm_sq, hv_inner] at hdiff
    linarith
  have hstep1 : gdeTournamentStep O 1 1 0 ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [gdeTournamentStep_def]
    have hneg := hpair_neg ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by simp [b]; norm_num)
    rw [hneg]
    norm_num
  have hstep2 : gdeTournamentStep O 1 1 0 ⟨1, by omega⟩ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    rw [gdeTournamentStep_def]
    have hneg := hpair_neg ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by simp [b]; norm_num)
    rw [hneg]
    norm_num
  have hiStar : gdeApproxMaxIdx (by omega) O 1 1 0 = ⟨2, by omega⟩ := by
    rw [gdeApproxMaxIdx_three, hstep1, hstep2]
  refine ⟨f, g, O, 0, hf_lip, isComparisonOracle_stdComparisonOracle f, hsign, ?_⟩
  rw [hiStar, hsign ⟨2, by omega⟩, hsign ⟨0, by omega⟩]
  have hg2 : (g 0).ofLp ⟨2, by omega⟩ = 8 := by simp [g, b]
  have hg0 : (g 0).ofLp ⟨0, by omega⟩ = 10 := by simp [g, b]
  rw [hg2, hg0]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Literal binary search step from Algorithm 2 (`alg:comparison-GDE`, line 210), with the
swapped branch update (`(m, lu.2)` when `DP = 1`, `(lu.1, m)` otherwise). -/
def gdeBinarySearchStepPaper {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (lu : ℝ × ℝ) : ℝ × ℝ :=
  let m : ℝ := (lu.1 + lu.2) / 2
  let v : EuclideanSpace ℝ (Fin n) :=
    (1 / Real.sqrt (1 + m ^ 2)) •
      (m • (sStar • EuclideanSpace.single iStar 1) - (sI • EuclideanSpace.single i 1))
  if directionalPreference O L Δ x v = 1 then (m, lu.2) else (lu.1, m)

/-- Defining formula for `gdeBinarySearchStepPaper`. -/
theorem gdeBinarySearchStepPaper_def {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (sStar sI : ℝ) (iStar i : Fin n)
    (lu : ℝ × ℝ) :
    gdeBinarySearchStepPaper O L Δ x sStar sI iStar i lu =
      let m : ℝ := (lu.1 + lu.2) / 2
      let v : EuclideanSpace ℝ (Fin n) :=
        (1 / Real.sqrt (1 + m ^ 2)) •
          (m • (sStar • EuclideanSpace.single iStar 1) - (sI • EuclideanSpace.single i 1))
      if directionalPreference O L Δ x v = 1 then (m, lu.2) else (lu.1, m) := by rfl

/-- Counterexample to the literal swapped binary-search branch direction in Step 4 of Algorithm 2
(`alg:comparison-GDE`, lines 210–213): on `f(x) = (1 / 2) ‖x‖²` in `ℝ²` at `x = (100, 0)` with
`δ = 1 / 2` and `γ = 100`, the literal swapped update drives the interval into `[1 / 2, 1]`,
yielding `α₁ g_{i*} ≥ 50 > √2 Δ = g₁ + √2 Δ`. -/
theorem counterexample_gde_binarySearch_swapped_branch :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (O : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsStrictlyQuasiconvex f g 0 ∧
      IsComparisonOracle f O ∧
      (100 : ℝ) ≤ ‖g x‖ ∧
      let Δ := gdeDelta 2 (1 / 2) 100
      let iStar := gdeApproxMaxIdx (by omega) O 1 Δ x
      let i : Fin 2 := ⟨1, by omega⟩
      i ≠ iStar ∧
      let lu := (gdeBinarySearchStepPaper O 1 Δ x
        (gdeSign O 1 Δ x iStar) (gdeSign O 1 Δ x i) iStar i)^[gdeBinarySteps 2 (1 / 2)] (0, 1)
      let α := (lu.1 + lu.2) / 2
      gdeSign O 1 Δ x i * (g x).ofLp i + Real.sqrt 2 * Δ <
        α * (gdeSign O 1 Δ x iStar * (g x).ofLp iStar) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 : ℝ) • x
  let O := stdComparisonOracle f
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let x : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)
  set Δ : ℝ := gdeDelta 2 (1 / 2) 100
  have hΔ_pos : 0 < Δ := gdeDelta_pos (by omega) (by norm_num) (by norm_num)
  have hΔ_le : Δ ≤ 10 := by
    dsimp [Δ]
    rw [gdeDelta_def]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (1 / 2 : ℝ) * 100 / (4 * (2 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 50 / 8 := by
      calc (1 / 2 : ℝ) * 100 / (4 * (2 : ℝ) ^ ((3 : ℝ) / 2))
          = 50 / (4 * (2 : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ 50 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hx0 : x.ofLp i0 = 100 := by simp [x, EuclideanSpace.single]
  have hx1 : x.ofLp i1 = 0 := by simp [x, i0, i1, EuclideanSpace.single]
  have hinner0 : ⟪x, EuclideanSpace.single i0 (1 : ℝ)⟫ = 100 := by
    simp [EuclideanSpace.inner_single_right, hx0]
  have hinner1 : ⟪x, EuclideanSpace.single i1 (1 : ℝ)⟫ = 0 := by
    simp [EuclideanSpace.inner_single_right, hx1]
  have hgx_norm : ‖g x‖ = 100 := by
    simp [g, x, norm_smul, EuclideanSpace.single, PiLp.norm_single]
  have hf_diff : ∀ v : EuclideanSpace ℝ (Fin 2),
      f (x + (2 * Δ / 1 : ℝ) • v) - f x = 2 * Δ * ⟪x, v⟫ + 2 * Δ ^ 2 * ‖v‖ ^ 2 := by
    intro v
    simp only [f, div_one, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Δ), inner_smul_right]
    ring
  have hdp_of_inner_nonneg : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪x, v⟫ → directionalPreference O 1 Δ x v = 1 := by
    intro v hv
    rw [directionalPreference_def]
    apply stdComparisonOracle_of_le
    have h := hf_diff v
    nlinarith [sq_nonneg (Δ * ‖v‖)]
  have hsign0 : gdeSign O 1 Δ x i0 = 1 := by
    rw [gdeSign_def]
    apply hdp_of_inner_nonneg
    rw [hinner0]
    norm_num
  have hsign1 : gdeSign O 1 Δ x i1 = 1 := by
    rw [gdeSign_def]
    apply hdp_of_inner_nonneg
    rw [hinner1]
  have hiStar : gdeApproxMaxIdx (by omega) O 1 Δ x = i0 := by
    rw [gdeApproxMaxIdx_two, gdeTournamentStep_def]
    have hdp : directionalPreference O 1 Δ x
        ((1 / Real.sqrt 2) •
          (gdeSign O 1 Δ x i0 • EuclideanSpace.single i0 (1 : ℝ) -
            gdeSign O 1 Δ x i1 • EuclideanSpace.single i1 (1 : ℝ))) = 1 := by
      apply hdp_of_inner_nonneg
      rw [hsign0, hsign1, one_smul, one_smul, inner_smul_right, inner_sub_right, hinner0, hinner1,
        sub_zero]
      positivity
    change (if directionalPreference O 1 Δ x
        ((1 / Real.sqrt 2) •
          (gdeSign O 1 Δ x i0 • EuclideanSpace.single i0 (1 : ℝ) -
            gdeSign O 1 Δ x i1 • EuclideanSpace.single i1 (1 : ℝ))) = 1
      then i0 else i1) = i0
    simp only [hdp, ↓reduceIte]
  have hstep_inv : ∀ t : ℕ, 1 ≤ t →
      let lu := (gdeBinarySearchStepPaper O 1 Δ x 1 1 i0 i1)^[t] (0, 1)
      (1 / 2 : ℝ) ≤ lu.1 ∧ lu.1 ≤ lu.2 ∧ lu.2 = 1 := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · dsimp only
        rw [Function.iterate_one, gdeBinarySearchStepPaper_def]
        have hdp : directionalPreference O 1 Δ x
            ((1 / Real.sqrt (1 + ((0 + 1) / 2 : ℝ) ^ 2)) •
              (((0 + 1) / 2 : ℝ) • ((1 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) -
                (1 : ℝ) • EuclideanSpace.single i1 (1 : ℝ))) = 1 := by
          apply hdp_of_inner_nonneg
          rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hinner0, hinner1, mul_zero, sub_zero]
          positivity
        dsimp only
        simp only [hdp, ↓reduceIte]
        norm_num
      · obtain ⟨hl, hlu, hu⟩ := ih (by omega)
        set lu := (gdeBinarySearchStepPaper O 1 Δ x 1 1 i0 i1)^[k + 1] (0, 1)
        have hiter : (gdeBinarySearchStepPaper O 1 Δ x 1 1 i0 i1)^[k + 2] (0, 1) =
            gdeBinarySearchStepPaper O 1 Δ x 1 1 i0 i1 lu :=
          Function.iterate_succ_apply' _ _ _
        dsimp only
        rw [hiter, gdeBinarySearchStepPaper_def]
        have hm_pos : 0 ≤ (lu.1 + lu.2) / 2 := by linarith
        have hdp : directionalPreference O 1 Δ x
            ((1 / Real.sqrt (1 + ((lu.1 + lu.2) / 2) ^ 2)) •
              (((lu.1 + lu.2) / 2) • ((1 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) -
                (1 : ℝ) • EuclideanSpace.single i1 (1 : ℝ))) = 1 := by
          apply hdp_of_inner_nonneg
          rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
            inner_smul_right, hinner0, hinner1, mul_zero, sub_zero]
          positivity
        dsimp only
        simp only [hdp, ↓reduceIte]
        refine ⟨by linarith, by linarith, hu⟩
  have hsteps_ge1 : 1 ≤ gdeBinarySteps 2 (1 / 2) := by
    rw [gdeBinarySteps_def]
    have hlog_nonneg : 0 ≤ Real.logb 2 (4 * (2 : ℝ) ^ ((3 : ℝ) / 2) / (1 / 2)) := by
      apply Real.logb_nonneg (by norm_num)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by norm_num)
      linarith
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  refine ⟨f, g, O, x, hasLipschitzGrad_half_mul_norm_sq zero_le_one,
    isStrictlyQuasiconvex_half_mul_norm_sq zero_lt_one,
    isComparisonOracle_stdComparisonOracle f, by linarith, ?_⟩
  dsimp only
  change i1 ≠ gdeApproxMaxIdx (by omega) O 1 Δ x ∧ _
  rw [hiStar, hsign0, hsign1]
  refine ⟨by decide, ?_⟩
  obtain ⟨hl, hlu, _⟩ := hstep_inv (gdeBinarySteps 2 (1 / 2)) hsteps_ge1
  have hg0 : (g x).ofLp i0 = 100 := by
    change (1 : ℝ) * x.ofLp i0 = 100
    rw [one_mul, hx0]
  have hg1 : (g x).ofLp i1 = 0 := by
    change (1 : ℝ) * x.ofLp i1 = 0
    rw [one_mul, hx1]
  rw [hg0, hg1]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

end Erratum3

/-! ### Erratum 4: Global bounded-domain assumption `∀ x ∈ ℝ^n, ‖x - x_*‖ ≤ D` -/

section Erratum4

/-- For every `n ≥ 1`, point `xStar : EuclideanSpace ℝ (Fin n)`, and `D : ℝ`, the global diameter
assumption `∀ x, ‖x - xStar‖ ≤ D` (Algorithms 3–4 and Lemma 4.3, lines 245, 262, 341) is
unsatisfiable. -/
theorem not_exists_global_diameter_bound {n : ℕ} (hn : 1 ≤ n)
    (xStar : EuclideanSpace ℝ (Fin n)) (D : ℝ) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xStar‖ ≤ D := by
  intro hall
  let r : ℝ := max D 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right D 0]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have h := hall (xStar + r • e0)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, he0, mul_one] at h
  dsimp [r] at h
  linarith [le_max_left D 0]

end Erratum4

/-! ### Erratum 5: Hardcoding `γ := ε` in Algorithm 3 / Lemma 4.3 / Theorem 4.4 -/

section Erratum5

private lemma sqrt_bounds_counterexample :
    (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 / 1000 : ℝ) ∧
    (244 / 100 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < (245 / 100 : ℝ) ∧
    (282 / 100 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (283 / 100 : ℝ) ∧
    (316 / 100 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < (317 / 100 : ℝ) ∧
    (3464 / 1000 : ℝ) < Real.sqrt 12 := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a ^ 2 < b → a < Real.sqrt b := fun ha hab ↦ by
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hab
  have hgt : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a < b ^ 2 → Real.sqrt a < b := fun ha hb hab ↦ by
    rw [← Real.sqrt_sq hb]
    exact Real.sqrt_lt_sqrt ha hab
  refine ⟨hlt (by norm_num) (by norm_num), hgt (by norm_num) (by norm_num) (by norm_num),
    hlt (by norm_num) (by norm_num), hgt (by norm_num) (by norm_num) (by norm_num),
    hlt (by norm_num) (by norm_num), hgt (by norm_num) (by norm_num) (by norm_num),
    hlt (by norm_num) (by norm_num), hgt (by norm_num) (by norm_num) (by norm_num),
    hlt (by norm_num) (by norm_num)⟩

/-- Counterexample to Algorithm 3 (`Comparison-AdaNGD`), Lemma 4.3, and Theorem 4.4 when `γ := ε`
is hardcoded (lines 246, 340–367): on `EuclideanSpace ℝ (Fin 1)` with `L = 1 / 9280000`,
`f(x) = (L / 2) ‖x‖²`, `D = 2000`, `ε = 1`, `xStar = 0`, `x₁ = (-580) • e₀`, and
`O = stdComparisonOracle f`, `f` is `L`-smooth and strictly quasiconvex with unique global
minimizer `0`, `δ = ε / (2 D) ≤ 1`, every iterate `x_k` stays inside `closedBall 0 D`, yet every
iterate satisfies `v_f(x_k, 0) ≥ 2 > ε`, so `min_{k < N} v_f(x_k, 0) > ε`. -/
theorem counterexample_comparisonAdaNGD_hardcoded_gamma :
    ∃ (L D ε : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (O : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin 1)),
      0 < L ∧ 0 < D ∧ 0 < ε ∧ comparisonAdaNGDDelta D ε ≤ 1 ∧
      TauCeti.HasLipschitzGrad L f g ∧
      IsStrictlyQuasiconvex f g xStar ∧
      (∀ y, f y ≤ f xStar → y = xStar) ∧
      IsComparisonOracle f O ∧
      (∀ k : ℕ, ‖comparisonAdaNGD le_rfl O L D ε ε x₁ k - xStar‖ ≤ D) ∧
      ∀ k : ℕ, ε < nesterovV g (comparisonAdaNGD le_rfl O L D ε ε x₁ k) xStar := by
  let L : ℝ := 1 / 9280000
  let D : ℝ := 2000
  let ε : ℝ := 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (L / 2) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ L • x
  let O := stdComparisonOracle f
  let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single i0 (1 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 1) := (-580 : ℝ) • e0
  have hL : 0 < L := by norm_num [L]
  have hD : 0 < D := by norm_num [D]
  have hε : 0 < ε := by norm_num [ε]
  have hO : IsComparisonOracle f O := isComparisonOracle_stdComparisonOracle f
  have hstep_size : 2 * gdeDelta 1 (comparisonAdaNGDDelta D ε) ε / L = 1160 := by
    rw [gdeDelta_def, comparisonAdaNGDDelta_def]
    norm_num [L, D, ε]
  have he0_coord : e0.ofLp i0 = 1 := by simp [e0, EuclideanSpace.single]
  have hnorm_fin1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x.ofLp i0| := by
    intro x
    have hsq : ‖x‖ ^ 2 = |x.ofLp i0| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs]
      rfl
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (abs_nonneg _)] at h1
  have hsign_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      gdeSign O L (gdeDelta 1 (comparisonAdaNGDDelta D ε) ε) x i0 =
        if (-580 : ℝ) ≤ x.ofLp i0 then 1 else -1 := by
    intro x
    rw [gdeSign_def, directionalPreference_def, hstep_size]
    have hdiff : f (x + (1160 : ℝ) • e0) - f x = 1160 * L * (x.ofLp i0 + 580) := by
      simp only [f, hnorm_fin1, sq_abs]
      have hcoord : (x + (1160 : ℝ) • e0).ofLp i0 = x.ofLp i0 + 1160 := by
        change x.ofLp i0 + 1160 * e0.ofLp i0 = x.ofLp i0 + 1160
        rw [he0_coord, mul_one]
      rw [hcoord]
      ring
    split_ifs with hx
    · apply stdComparisonOracle_of_le
      have hmul : 0 ≤ 1160 * L * (x.ofLp i0 + 580) := by nlinarith
      linarith
    · apply stdComparisonOracle_of_lt
      have hmul : 1160 * L * (x.ofLp i0 + 580) < 0 := by nlinarith
      linarith
  set seq : ℕ → EuclideanSpace ℝ (Fin 1) := comparisonAdaNGD le_rfl O L D ε ε x₁
  let c : ℕ → ℝ := fun k ↦ (seq k).ofLp i0
  have hc0 : c 0 = -580 := by
    simp [c, seq, x₁, he0_coord]
  have hc_succ : ∀ k : ℕ,
      c (k + 1) = c k - adaptiveStep D k * (if (-580 : ℝ) ≤ c k then 1 else -1) := by
    intro k
    have h1 : seq (k + 1) = seq k - adaptiveStep D k •
        comparisonGDE le_rfl O L (comparisonAdaNGDDelta D ε) ε (seq k) :=
      comparisonAdaNGD_succ le_rfl O L D ε ε x₁ k
    rw [show c (k + 1) = (seq (k + 1)).ofLp i0 from rfl, h1,
      comparisonGDE_fin_one le_rfl hO, hsign_eq (seq k)]
    change (seq k).ofLp i0 -
      adaptiveStep D k * ((if (-580 : ℝ) ≤ c k then (1 : ℝ) else -1) * e0.ofLp i0) = _
    rw [he0_coord, mul_one]
  obtain ⟨hs2l, hs2u, hs6l, hs6u, hs8l, hs8u, hs10l, hs10u, hs12l⟩ := sqrt_bounds_counterexample
  have hh0_l : 1413 < adaptiveStep D 0 := by
    rw [adaptiveStep_def]
    simp only [D, Nat.cast_zero, zero_add, mul_one]
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  have hh0_u : adaptiveStep D 0 < 1415 := by
    rw [adaptiveStep_def]
    simp only [D, Nat.cast_zero, zero_add, mul_one]
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  have hh1_eq : adaptiveStep D 1 = 1000 := by
    rw [adaptiveStep_def]
    have h4 : (2 * ((1 : ℕ) + 1 : ℝ)) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num [D]
  have hh2_l : 816 < adaptiveStep D 2 := by
    rw [adaptiveStep_def]
    have h6 : (2 * ((2 : ℕ) + 1 : ℝ)) = 6 := by norm_num
    rw [h6, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh2_u : adaptiveStep D 2 < 820 := by
    rw [adaptiveStep_def]
    have h6 : (2 * ((2 : ℕ) + 1 : ℝ)) = 6 := by norm_num
    rw [h6, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh3_l : 706 < adaptiveStep D 3 := by
    rw [adaptiveStep_def]
    have h8 : (2 * ((3 : ℕ) + 1 : ℝ)) = 8 := by norm_num
    rw [h8, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh3_u : adaptiveStep D 3 < 710 := by
    rw [adaptiveStep_def]
    have h8 : (2 * ((3 : ℕ) + 1 : ℝ)) = 8 := by norm_num
    rw [h8, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh4_l : 630 < adaptiveStep D 4 := by
    rw [adaptiveStep_def]
    have h10 : (2 * ((4 : ℕ) + 1 : ℝ)) = 10 := by norm_num
    rw [h10, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh4_u : adaptiveStep D 4 < 634 := by
    rw [adaptiveStep_def]
    have h10 : (2 * ((4 : ℕ) + 1 : ℝ)) = 10 := by norm_num
    rw [h10, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hh5_u : adaptiveStep D 5 < 578 := by
    rw [adaptiveStep_def]
    have h12 : (2 * ((5 : ℕ) + 1 : ℝ)) = 12 := by norm_num
    rw [h12, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    dsimp [D]; linarith
  have hc1_eq : c 1 = -580 - adaptiveStep D 0 := by
    rw [hc_succ 0, hc0]; simp
  have hc1_lt : c 1 < -580 := by linarith
  have hc2_eq : c 2 = c 1 + 1000 := by
    rw [hc_succ 1, hh1_eq]
    simp [not_le.2 hc1_lt]
  have hc2_lt : c 2 < -580 := by linarith
  have hc3_eq : c 3 = c 2 + adaptiveStep D 2 := by
    rw [hc_succ 2]
    simp [not_le.2 hc2_lt]
  have hc3_ge : (-580 : ℝ) ≤ c 3 := by linarith
  have hc4_eq : c 4 = c 3 - adaptiveStep D 3 := by
    rw [hc_succ 3]
    simp [hc3_ge]
  have hc4_lt : c 4 < -580 := by linarith
  have hc5_eq : c 5 = c 4 + adaptiveStep D 4 := by
    rw [hc_succ 4]
    simp [not_le.2 hc4_lt]
  have htail : ∀ m : ℕ, -1158 ≤ c (m + 5) ∧ c (m + 5) ≤ -2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add]
      constructor <;> linarith
    | succ m ih =>
      have hstep_le : adaptiveStep D (m + 5) ≤ 578 :=
        (adaptiveStep_antitone hD.le (by omega : 5 ≤ m + 5)).trans hh5_u.le
      have hstep_pos : 0 < adaptiveStep D (m + 5) := adaptiveStep_pos hD (m + 5)
      rw [show m + 1 + 5 = (m + 5) + 1 by omega, hc_succ (m + 5)]
      by_cases hge : (-580 : ℝ) ≤ c (m + 5)
      · simp only [hge, ↓reduceIte, mul_one]
        constructor <;> linarith [ih.1, ih.2]
      · simp only [hge, ↓reduceIte]
        have hlt : c (m + 5) < -580 := not_le.1 hge
        constructor <;> linarith [ih.1, ih.2]
  have hc_bounds : ∀ k : ℕ, -2000 ≤ c k ∧ c k ≤ -2 := by
    intro k
    match k with
    | 0 => rw [hc0]; norm_num
    | 1 => constructor <;> linarith
    | 2 => constructor <;> linarith
    | 3 => constructor <;> linarith
    | 4 => constructor <;> linarith
    | m + 5 =>
      have h := htail m
      constructor <;> linarith
  refine ⟨L, D, ε, f, g, O, x₁, 0, hL, hD, hε, by rw [comparisonAdaNGDDelta_def]; norm_num [D, ε],
    hasLipschitzGrad_half_mul_norm_sq hL.le, isStrictlyQuasiconvex_half_mul_norm_sq hL,
    unique_min_half_mul_norm_sq hL, hO, ?_, ?_⟩
  · intro k
    change ‖seq k - 0‖ ≤ D
    rw [sub_zero, hnorm_fin1]
    have hk := hc_bounds k
    dsimp [c] at hk
    rw [abs_of_neg (by linarith)]
    dsimp [D]
    linarith
  · intro k
    have hk := hc_bounds k
    have hne : seq k ≠ 0 := by
      intro h0
      have hc0' : c k = 0 := by simp [c, h0]
      linarith
    have hnorm_pos : 0 < ‖seq k‖ := norm_pos_iff.2 hne
    have hv_eq : nesterovV g (seq k) 0 = ‖seq k‖ := by
      rw [nesterovV_def, sub_zero]
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, smul_smul, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      field_simp [hL.ne', hnorm_pos.ne']
    rw [hv_eq, hnorm_fin1]
    dsimp [c] at hk
    rw [abs_of_neg (by linarith)]
    dsimp [ε]
    linarith

end Erratum5

/-! ### 2D Joint Non-Vacuity Instantiation of Theorem 4.4 -/

section NonVacuity

/-- Joint non-vacuity instantiation of repaired Theorem 4.4 (`comparisonAdaNGD_rate` and
`exists_gamma_comparisonAdaNGD_rate`) on the non-degenerate 2D strictly quasiconvex objective
`f(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` with `L = 1`, `D = 2`, `ε = 1`, `γ = 1 / 2`,
starting from `x₁ = (1, 1)` (where `v_f(x₁, 0) = √2 > ε`), proving that all iterates remain inside
`Metric.closedBall 0 D` and satisfy both the convergence and query-complexity bounds. -/
theorem nonvacuity_comparisonAdaNGD_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 : ℝ) • x
    let O := stdComparisonOracle f
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
    TauCeti.HasLipschitzGrad 1 f g ∧
    IsStrictlyQuasiconvex f g 0 ∧
    (∀ y, f y ≤ f 0 → y = 0) ∧
    IsComparisonOracle f O ∧
    (1 : ℝ) < nesterovV g x₁ 0 ∧
    (∀ k : ℕ, ‖comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k - 0‖ ≤ 2) ∧
    (Finset.range (comparisonAdaNGDNumIters 2 1)).inf'
        (Finset.nonempty_range_iff.2
          (comparisonAdaNGDNumIters_pos (by norm_num) (by norm_num)).ne')
        (fun k ↦ nesterovV g (comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k) 0) ≤ 1 ∧
    (∃ k < comparisonAdaNGDNumIters 2 1,
      IsApproxSolution g 0 1 (comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k) ∧
        f (comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k) - f 0 ≤ nesterovModulus f 0 1) ∧
    (comparisonAdaNGDQueries 2 2 1 : ℝ) ≤
      132 * ((2 : ℝ) * 2 ^ 2 / 1 ^ 2) * (Real.logb 2 (2 * (2 : ℝ) * 2 / 1) + 1) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 : ℝ) • x
  let O := stdComparisonOracle f
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  have hf : TauCeti.HasLipschitzGrad 1 f g := hasLipschitzGrad_half_mul_norm_sq zero_le_one
  have hsq : IsStrictlyQuasiconvex f g 0 := isStrictlyQuasiconvex_half_mul_norm_sq zero_lt_one
  have huniq : ∀ y, f y ≤ f 0 → y = 0 := unique_min_half_mul_norm_sq zero_lt_one
  have hO : IsComparisonOracle f O := isComparisonOracle_stdComparisonOracle f
  have hx1_sq : ‖x₁‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [x₁]
  have hx1_norm : ‖x₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg x₁), hx1_sq]
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt32 : Real.sqrt 2 < 3 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hv_eq : ∀ x : EuclideanSpace ℝ (Fin 2), nesterovV g x 0 = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx, g]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [nesterovV_def, sub_zero]
      dsimp only [g]
      rw [one_smul, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      field_simp [hpos.ne']
  have hδ_eq : comparisonAdaNGDDelta 2 1 = 1 / 4 := by
    rw [comparisonAdaNGDDelta_def]
    norm_num
  have hbound_all : ∀ k : ℕ, ‖comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k‖ ≤ 2 := by
    intro k
    induction k with
    | zero =>
      rw [comparisonAdaNGD_zero, hx1_norm]
      linarith
    | succ k ih =>
      set xk := comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k
      set hk := adaptiveStep 2 k
      set gk := comparisonGDE (by omega) O 1 (comparisonAdaNGDDelta 2 1) (1 / 2) xk
      have hgk_unit : ‖gk‖ = 1 := norm_comparisonGDE_eq_one (by omega) hO _ _ _ _
      have hhk_pos : 0 < hk := adaptiveStep_pos (by norm_num) k
      have hhk_le : hk ≤ Real.sqrt 2 := by
        have h0 : hk ≤ adaptiveStep 2 0 := adaptiveStep_antitone (by norm_num) (Nat.zero_le k)
        have hval : adaptiveStep 2 0 = Real.sqrt 2 := by
          rw [adaptiveStep_def]
          simp only [Nat.cast_zero, zero_add, mul_one]
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
          field_simp [hpos2.ne']
          linarith
        linarith
      rw [comparisonAdaNGD_succ]
      change ‖xk - hk • gk‖ ≤ 2
      by_cases hsmall : ‖xk‖ < 1 / 2
      · calc ‖xk - hk • gk‖
            ≤ ‖xk‖ + ‖hk • gk‖ := norm_sub_le _ _
          _ = ‖xk‖ + hk := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos, hgk_unit, mul_one]
          _ ≤ 2 := by linarith
      · push Not at hsmall
        have hgxk : (1 / 2 : ℝ) ≤ ‖g xk‖ := by simpa [g] using hsmall
        have herr : ‖gk - ‖g xk‖⁻¹ • g xk‖ ≤ 1 / 4 := by
          rw [← hδ_eq]
          exact comparisonGDE_error_le (by omega) hf zero_lt_one hO
            (comparisonAdaNGDDelta_pos (by norm_num) (by norm_num)) (by norm_num) hgxk
        have hunit_xk : ‖g xk‖⁻¹ • g xk = ‖xk‖⁻¹ • xk := by simp [g]
        rw [hunit_xk] at herr
        have hinner_ge : (3 / 4 : ℝ) * ‖xk‖ ≤ ⟪gk, xk⟫ := by
          have hdiff_le : ⟪‖xk‖⁻¹ • xk - gk, xk⟫ ≤ (1 / 4 : ℝ) * ‖xk‖ := by
            calc ⟪‖xk‖⁻¹ • xk - gk, xk⟫
                ≤ ‖‖xk‖⁻¹ • xk - gk‖ * ‖xk‖ := real_inner_le_norm _ _
              _ = ‖gk - ‖xk‖⁻¹ • xk‖ * ‖xk‖ := by rw [norm_sub_rev]
              _ ≤ (1 / 4 : ℝ) * ‖xk‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg xk)
          have hnorm_pos : 0 < ‖xk‖ := by linarith
          have hself : ⟪‖xk‖⁻¹ • xk, xk⟫ = ‖xk‖ := by
            rw [inner_smul_left, real_inner_self_eq_norm_sq]
            simp only [RCLike.conj_to_real]
            field_simp [hnorm_pos.ne']
          have hsplit : ⟪‖xk‖⁻¹ • xk - gk, xk⟫ = ‖xk‖ - ⟪gk, xk⟫ := by
            rw [inner_sub_left, hself]
          linarith
        have hsq_le : ‖xk - hk • gk‖ ^ 2 ≤ 2 ^ 2 := by
          have hexp : ‖xk - hk • gk‖ ^ 2 = ‖xk‖ ^ 2 - 2 * hk * ⟪gk, xk⟫ + hk ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos, hgk_unit,
              mul_one, inner_smul_right, real_inner_comm xk gk]
            ring
          have hquad : ‖xk‖ ^ 2 - 2 * hk * ⟪gk, xk⟫ + hk ^ 2 ≤
              (hk - (3 / 4 : ℝ) * ‖xk‖) ^ 2 + (7 / 16 : ℝ) * ‖xk‖ ^ 2 := by
            nlinarith
          have hmid : |hk - (3 / 4 : ℝ) * ‖xk‖| ≤ 3 / 2 := by
            rw [abs_le]
            constructor <;> linarith [norm_nonneg xk]
          have hmid_sq : (hk - (3 / 4 : ℝ) * ‖xk‖) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg (hk - (3 / 4 : ℝ) * ‖xk‖)]
          have hxk_sq : ‖xk‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg xk]
          linarith
        nlinarith [norm_nonneg (xk - hk • gk)]
  have hrate := comparisonAdaNGD_rate (n := 2) (by omega) hf zero_lt_one hsq hO
    (by norm_num : (0 : ℝ) < 2) zero_lt_one (by rw [hδ_eq]; norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) x₁ (fun k _ ↦ by rw [sub_zero]; exact hbound_all k)
    (fun k _ hv ↦ by
      rw [hv_eq] at hv
      have hge : (1 / 2 : ℝ) ≤ ‖comparisonAdaNGD (by omega) O 1 2 1 (1 / 2) x₁ k‖ := by linarith
      simpa [g] using hge)
  refine ⟨hf, hsq, huniq, hO, by rw [hv_eq, hx1_norm]; exact hsqrt2_gt1,
    fun k ↦ by rw [sub_zero]; exact hbound_all k, hrate.1, hrate.2.1, hrate.2.2⟩

end NonVacuity

end Papers.arxiv_2411_16745
