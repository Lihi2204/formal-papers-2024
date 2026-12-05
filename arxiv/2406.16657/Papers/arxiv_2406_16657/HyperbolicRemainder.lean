module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.HyperbolicUpper
public import PaperLib.Analysis.Spectral.WeylRiesz.LipschitzTube

import Papers.arxiv_2406_16657.EuclideanWeyl

/-!
# Quantitative Remainder Estimate for the Hyperbolic Laplacian (Section 4)

Formalization of the Section 4 quantitative remainder results for the hyperbolic operator
`H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` on bounded Lipschitz domains `Ω ⊆ ℝⁿ⁺¹`
(`arXiv:2406.16657v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_16657.rieszSum_hyperbolic_remainder_lower`: lower quantitative remainder
  bound `λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω - rieszSum d.kappa λ ≤ C λ^((n+1)/2 + 2/3)`.
* `Papers.arxiv_2406_16657.rieszSum_hyperbolic_remainder_upper`: upper quantitative remainder
  bound `rieszSum d.kappa λ - λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω ≤ C λ^((n+1)/2 + 2/3)`.
* `Papers.arxiv_2406_16657.rieszSum_hyperbolic_remainder`: two-sided remainder estimate
  `rieszSum d.kappa λ - λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω = O(λ^((n+1)/2 + 2/3))`
  as `λ → ∞`.
* `Papers.arxiv_2406_16657.unitBall_hyperbolic_remainder_witness`: unconditional non-vacuity
  witness on the open unit ball `Metric.ball 0 1 ⊆ ℝⁿ⁺¹`.

## Source correspondence

Corresponds to Section 4 (`\section{Asymptotic Formula}`, lines 533–607) of
`main.tex` (`arXiv:2406.16657v2`):
* Section 4 (`Lemma 4.2`, repaired): `rieszSum_hyperbolic_remainder_lower`.
* Section 4 (`Lemma 4.3`): `rieszSum_hyperbolic_remainder_upper`.
* Section 4 (`Theorem 4.4`): `rieszSum_hyperbolic_remainder`.

## Source notes

In `Lemma 4.2` (`main.tex:534–536, 575, 577`), the displayed symbol integrand literally writes
`(λ - ξ₁² - e^{2y₁}|ξ̃|²)_+` instead of `(1 - ξ₁² - e^{2y₁}|ξ̃|²)_+` after factoring out
`λ^{1+d/2}`. `rieszSum_hyperbolic_remainder_lower` proves the intended `1`-integrand bound; the
literal `λ`-integrand version is witnessed in
`Papers.arxiv_2406_16657.lemma4_2_literal_counterexample`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2406_16657

private abbrev ℝE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev normSqTilde {n : ℕ} (ξ : ℝE n) : ℝ := ∑ j : Fin n, (ξ j.succ) ^ 2

/-! ### Moment Bounds for Dilated Coherent Windows -/

section WindowMomentBounds

private lemma two_le_exp_add_exp_neg (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
  rw [Real.exp_neg]
  have h1 : 2 * Real.exp t ≤ Real.exp t ^ 2 + 1 := by linarith
  nlinarith [mul_inv_cancel₀ hexp_pos.ne', inv_pos.mpr hexp_pos]

private lemma one_le_windowMomentC3 {n : ℕ} (g : CoherentWindow (n + 1)) :
    1 ≤ windowMomentC3 g := by
  have hneg_eq : ∫ z : ℝE n, Real.exp (-(2 * z 0)) * g z ^ 2 = windowMomentC3 g := by
    rw [windowMomentC3_def, ← integral_neg_eq_self
      (fun z : ℝE n ↦ Real.exp (2 * z 0) * g z ^ 2) volume]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [PiLp.neg_apply, mul_neg, g.even]
  have hcont_pos : Continuous fun z : ℝE n ↦ Real.exp (2 * z 0) * g z ^ 2 := by fun_prop
  have hcont_neg : Continuous fun z : ℝE n ↦ Real.exp (-(2 * z 0)) * g z ^ 2 := by fun_prop
  have hcont_avg : Continuous fun z : ℝE n ↦
      ((Real.exp (2 * z 0) + Real.exp (-(2 * z 0))) / 2) * g z ^ 2 := by fun_prop
  have hs : HasCompactSupport fun z : ℝE n ↦ g z ^ 2 :=
    g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hint_pos : Integrable (fun z : ℝE n ↦ Real.exp (2 * z 0) * g z ^ 2) volume :=
    hcont_pos.integrable_of_hasCompactSupport hs.mul_left
  have hint_neg : Integrable (fun z : ℝE n ↦ Real.exp (-(2 * z 0)) * g z ^ 2) volume :=
    hcont_neg.integrable_of_hasCompactSupport hs.mul_left
  have hint_avg : Integrable (fun z : ℝE n ↦
      ((Real.exp (2 * z 0) + Real.exp (-(2 * z 0))) / 2) * g z ^ 2) volume :=
    hcont_avg.integrable_of_hasCompactSupport hs.mul_left
  have havg : windowMomentC3 g =
      ∫ z : ℝE n, ((Real.exp (2 * z 0) + Real.exp (-(2 * z 0))) / 2) * g z ^ 2 := by
    have heq : (fun z : ℝE n ↦ ((Real.exp (2 * z 0) + Real.exp (-(2 * z 0))) / 2) * g z ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * (Real.exp (2 * z 0) * g z ^ 2 + Real.exp (-(2 * z 0)) * g z ^ 2) :=
      funext fun _ ↦ by ring
    rw [heq, integral_const_mul, integral_add hint_pos hint_neg, hneg_eq, ← windowMomentC3_def]
    ring
  rw [havg, ← g.l2_norm_sq]
  refine integral_mono g.integrable_sq hint_avg fun z ↦ ?_
  have h1 : 1 ≤ (Real.exp (2 * z 0) + Real.exp (-(2 * z 0))) / 2 := by
    linarith [two_le_exp_add_exp_neg (2 * z 0)]
  exact le_mul_of_one_le_left (sq_nonneg _) h1

private lemma exp_sub_one_le_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) :
    Real.exp t - 1 ≤ Real.exp 2 * |t| := by
  have ht_mem : t ∈ Icc (-2 : ℝ) 2 := abs_le.mp ht
  have h0_mem : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hlip := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiableAt_exp)
    (fun x hx ↦ by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr hx.2) h0_mem ht_mem
  rw [Real.exp_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  exact (le_abs_self _).trans hlip

private lemma windowMomentC3_dilate_sub_one_le {n : ℕ} {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    windowMomentC3 (g.dilate hε) - 1 ≤ (2 * Real.exp 2) * ε := by
  rw [windowMomentC3_dilate_eq g hε, ← g.l2_norm_sq]
  have hcont : Continuous fun w : ℝE n ↦ Real.exp (2 * ε * w 0) * g w ^ 2 := by fun_prop
  have hint : Integrable (fun w : ℝE n ↦ Real.exp (2 * ε * w 0) * g w ^ 2) volume :=
    hcont.integrable_of_hasCompactSupport
      ((g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)).mul_left)
  rw [← integral_sub hint g.integrable_sq]
  have hle : ∫ w : ℝE n, (Real.exp (2 * ε * w 0) * g w ^ 2 - g w ^ 2) ≤
      ∫ w : ℝE n, (2 * Real.exp 2 * ε) * g w ^ 2 := by
    refine integral_mono (hint.sub g.integrable_sq) (g.integrable_sq.const_mul _) fun w ↦ ?_
    by_cases hw : w ∈ tsupport g
    · have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg hw
      have hw0 : |w 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw_lt.le
      have ht_abs : |2 * ε * w 0| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε]
        nlinarith [abs_nonneg (w 0)]
      have hexp := exp_sub_one_le_of_abs_le_two ht_abs
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε] at hexp
      have hmul : Real.exp 2 * (2 * ε * |w 0|) ≤ Real.exp 2 * (2 * ε * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw0 (by positivity))
          (Real.exp_nonneg _)
      have h1 : Real.exp (2 * ε * w 0) - 1 ≤ 2 * Real.exp 2 * ε := by linarith
      calc Real.exp (2 * ε * w 0) * g w ^ 2 - g w ^ 2
          = (Real.exp (2 * ε * w 0) - 1) * g w ^ 2 := by ring
        _ ≤ (2 * Real.exp 2 * ε) * g w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hw]
  refine hle.trans_eq ?_
  rw [integral_const_mul, g.l2_norm_sq, mul_one]

private lemma one_sub_inv_windowMomentC3_le {n : ℕ} {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ 1 - (windowMomentC3 (g.dilate hε))⁻¹ ∧
      1 - (windowMomentC3 (g.dilate hε))⁻¹ ≤ (2 * Real.exp 2) * ε := by
  have hc1 : 1 ≤ windowMomentC3 (g.dilate hε) := one_le_windowMomentC3 (g.dilate hε)
  have hc_pos : 0 < windowMomentC3 (g.dilate hε) := lt_of_lt_of_le zero_lt_one hc1
  have hinv_le : (windowMomentC3 (g.dilate hε))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  refine ⟨sub_nonneg.mpr hinv_le, ?_⟩
  have hdiv : 1 - (windowMomentC3 (g.dilate hε))⁻¹ =
      (windowMomentC3 (g.dilate hε) - 1) / windowMomentC3 (g.dilate hε) := by
    field_simp [hc_pos.ne']
  rw [hdiv]
  exact (div_le_self (sub_nonneg.mpr hc1) hc1).trans
    (windowMomentC3_dilate_sub_one_le hg hε hε1)

private lemma windowMomentC1_dilate {n : ℕ} (g : CoherentWindow (n + 1))
    {ε : ℝ} (hε : 0 < ε) :
    windowMomentC1 (g.dilate hε) = ε⁻¹ ^ 2 * windowMomentC1 g := by
  rw [windowMomentC1_def, windowMomentC1_def]
  exact integral_norm_partialCoord_dilate_sq g hε 0

private lemma tsupport_partialCoord_subset {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) :
    tsupport (partialCoord f j) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have h1 : partialCoord f j =ᶠ[𝓝 x] 0 := by
    filter_upwards [h0.eventuallyEq_nhds] with y hy
    simp [partialCoord_def, hy.fderiv_eq]
  exact notMem_tsupport_iff_eventuallyEq.mpr h1 hx

private lemma partialCoord_dilate_local {n : ℕ} (g : CoherentWindow (n + 1))
    {ε : ℝ} (hε : 0 < ε) (j : Fin (n + 1)) (z : ℝE n) :
    partialCoord (g.dilate hε) j z =
      ε ^ (-((n + 1 : ℕ) : ℝ) / 2) * ε⁻¹ * partialCoord g j (ε⁻¹ • z) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_at : HasFDerivAt g (fderiv ℝ g (ε⁻¹ • z)) (ε⁻¹ • z) :=
    (hg1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hsmul_at : HasFDerivAt (fun w : ℝE n ↦ ε⁻¹ • w)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝE n)) z := (hasFDerivAt_id z).const_smul ε⁻¹
  have hcomp : HasFDerivAt (fun w : ℝE n ↦ ε ^ (-((n + 1 : ℕ) : ℝ) / 2) * g (ε⁻¹ • w))
      (ε ^ (-((n + 1 : ℕ) : ℝ) / 2) • ((fderiv ℝ g (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝE n)))) z :=
    (hg_at.comp z hsmul_at).const_mul _
  change fderiv ℝ (fun w ↦ ε ^ (-((n + 1 : ℕ) : ℝ) / 2) * g (ε⁻¹ • w)) z
    (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv, partialCoord_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.map_smul]
  ring

private lemma windowMomentC2_dilate_le {n : ℕ} {g : CoherentWindow (n + 1)}
    (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    windowMomentC2 (g.dilate hε) ≤
      ε⁻¹ ^ 2 * (Real.exp 2 * ∑ j : Fin n, ∫ w : ℝE n, (partialCoord g j.succ w) ^ 2) := by
  rw [windowMomentC2_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hscale : (fun z : ℝE n ↦ Real.exp (2 * z 0) *
      (partialCoord (g.dilate hε) j.succ z) ^ 2) = fun z ↦
      (ε ^ (-((n + 1 : ℕ) : ℝ)) * ε⁻¹ ^ 2) *
        (Real.exp (2 * ε * (ε⁻¹ • z) 0) * (partialCoord g j.succ (ε⁻¹ • z)) ^ 2) := by
    ext z
    rw [partialCoord_dilate_local g hε j.succ z, mul_pow, mul_pow,
      ← Real.rpow_natCast (ε ^ (-((n + 1 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
    have hexp1 : (-((n + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp2 : 2 * ε * (ε⁻¹ • z) 0 = 2 * z 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hε.ne']
    rw [hexp1, hexp2]; ring
  rw [hscale, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w : ℝE n ↦ Real.exp (2 * ε * w 0) * (partialCoord g j.succ w) ^ 2) hε.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have hfac : (ε ^ (-((n + 1 : ℕ) : ℝ)) * ε⁻¹ ^ 2) * ε ^ (n + 1) = ε⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast ε (n + 1), mul_right_comm, ← Real.rpow_add hε,
      neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← mul_assoc _ (ε ^ (n + 1)), hfac]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc : Continuous fun w : ℝE n ↦ (partialCoord g j.succ w) ^ 2 :=
    (contDiff_partialCoord (m := 0) hg1 j.succ).continuous.pow 2
  have hs := (hasCompactSupport_partialCoord g.compactSupport j.succ).comp_left
    (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hint1 : Integrable (fun w : ℝE n ↦ (partialCoord g j.succ w) ^ 2) volume :=
    hc.integrable_of_hasCompactSupport hs
  have hint2 : Integrable (fun w : ℝE n ↦ Real.exp (2 * ε * w 0) *
      (partialCoord g j.succ w) ^ 2) volume :=
    ((by fun_prop : Continuous fun w : ℝE n ↦ Real.exp (2 * ε * w 0)).mul
      hc).integrable_of_hasCompactSupport hs.mul_left
  rw [← integral_const_mul]
  refine integral_mono hint2 (hint1.const_mul (Real.exp 2)) fun w ↦ ?_
  by_cases hw : w ∈ tsupport (partialCoord g j.succ)
  · have hw_lt : ‖w‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hg (tsupport_partialCoord_subset g j.succ hw)
    have hw0 : w 0 ≤ 1 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw_lt.le)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [hw0, hε.le, hε1]
  · simp [image_eq_zero_of_notMem_tsupport hw]

end WindowMomentBounds

/-! ### Phase-Space Cutoff and Rescaling Helpers -/

section Helpers

private lemma ne_univ_of_isBounded_hyp {n : ℕ}
    {Ω : Set (ℝE n)} (hΩ_bdd : IsBounded Ω) : Ω ≠ Set.univ := by
  rintro rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : ℝE n)
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : ℝE n)
  have hlt := hR (Set.mem_univ (((max R 0 + 1) / ‖v‖) • v))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at hlt
  linarith [le_max_left R 0]

private lemma exists_freqBall_of_hyperbolicSymbol_le {n : ℕ}
    {S : Set (ℝE n)} (hS_bdd : IsBounded S) {c_lo B_top : ℝ} (hc_lo : 0 < c_lo)
    (hB_top : 0 ≤ B_top) :
    ∃ R_ξ > (0 : ℝ), ∀ (ξ y : ℝE n), y ∈ S → ξ ∉ Metric.closedBall (0 : ℝE n) R_ξ →
      B_top < (ξ 0) ^ 2 + c_lo * Real.exp (2 * y 0) * normSqTilde ξ := by
  obtain ⟨ρ, hρ⟩ := hS_bdd.subset_closedBall (0 : ℝE n)
  let R_y : ℝ := max ρ 0
  let m : ℝ := min 1 (c_lo * Real.exp (-2 * R_y))
  have hm_pos : 0 < m := lt_min zero_lt_one (mul_pos hc_lo (Real.exp_pos _))
  refine ⟨Real.sqrt (B_top / m) + 1, by positivity, fun ξ y hy hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  have hy_norm : ‖y‖ ≤ R_y :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hρ hy : ‖y‖ ≤ ρ).trans
      (le_max_left ρ 0)
  have hy0 : -R_y ≤ y 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
    hy_norm)).1
  have hsq_gt : B_top / m < ‖ξ‖ ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hB_top hm_pos.le)]
    exact pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
  have hm_gt : B_top < m * ‖ξ‖ ^ 2 := by rw [mul_comm]; exact (div_lt_iff₀ hm_pos).mp hsq_gt
  have hquad_lo : m * ‖ξ‖ ^ 2 ≤ (ξ 0) ^ 2 + c_lo * Real.exp (2 * y 0) * normSqTilde ξ := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, mul_add]
    have h1 : m * (ξ 0) ^ 2 ≤ (ξ 0) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (min_le_left 1 _) (sq_nonneg (ξ 0))
    have h2 : m * normSqTilde ξ ≤ c_lo * Real.exp (2 * y 0) * normSqTilde ξ :=
      mul_le_mul_of_nonneg_right ((min_le_right 1 _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc_lo.le))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact add_le_add h1 h2
  linarith

private lemma integrable_max_hyperbolic_on_prod {n : ℕ} {S : Set (ℝE n)}
    (hS_bdd : IsBounded S) {c₃ C₀ : ℝ} (hc₃ : 0 < c₃) :
    Integrable (fun p : ℝE n × ℝE n ↦
        max (1 - (p.1 0) ^ 2 - c₃ * Real.exp (2 * p.2 0) * normSqTilde p.1 + C₀) 0)
      ((freqMeasure (n + 1)).prod (volume.restrict S)) :=
  integrable_max_hyperbolicPhaseSymbol (n := n) hS_bdd (C₀ := C₀) hc₃

private lemma rescale_hyperbolic_max_integral {n : ℕ} {S : Set (ℝE n)}
    (hS_bdd : IsBounded S) {c M lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) :
    (∫ p in Set.univ ×ˢ S,
      max (lam - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + M) 0
      ∂liouvilleMeasure (n + 1)) =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        ∫ p : ℝE n × ℝE n,
          max (1 - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M) 0
          ∂((freqMeasure (n + 1)).prod (volume.restrict S)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  have hres : (liouvilleMeasure (n + 1)).restrict (Set.univ ×ˢ S) =
      (freqMeasure (n + 1)).prod (volume.restrict S) := by
    rw [liouvilleMeasure_eq_prod]
    conv_rhs => rw [← Measure.restrict_univ (μ := freqMeasure (n + 1))]
    rw [Measure.prod_restrict]
  have hint_lam : Integrable (fun p : ℝE n × ℝE n ↦
      max (lam - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + M) 0)
      ((freqMeasure (n + 1)).prod (volume.restrict S)) :=
    (integrable_max_hyperbolic_on_prod hS_bdd (C₀ := lam - 1 + M) hc).congr
      (.of_forall fun p ↦ congrArg (max · 0) (by ring))
  have hint_res : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - (p.1 0) ^ 2 - c * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M) 0)
      ((freqMeasure (n + 1)).prod (volume.restrict S)) :=
    integrable_max_hyperbolic_on_prod hS_bdd (C₀ := lam⁻¹ * M) hc
  rw [hres, integral_prod_symm _ hint_lam]
  have hslice (y : ℝE n) :
      (∫ ξ, max (lam - (ξ 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde ξ + M) 0
        ∂freqMeasure (n + 1)) =
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) *
        ∫ η, max (1 - (η 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde η + lam⁻¹ * M) 0
          ∂freqMeasure (n + 1) := by
    rw [integral_freqMeasure_rescale hlam]
    have harg : (fun η : ℝE n ↦
        max (lam - ((Real.sqrt lam • η) 0) ^ 2 -
          c * Real.exp (2 * y 0) * normSqTilde (Real.sqrt lam • η) + M) 0) =
        fun η ↦ lam *
          max (1 - (η 0) ^ 2 - c * Real.exp (2 * y 0) * normSqTilde η + lam⁻¹ * M) 0 := by
      ext η
      dsimp only [normSqTilde]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hlam.le, ← Finset.mul_sum]
      rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]
      congr 1; field_simp [hlam.ne']
    rw [harg, integral_const_mul, ← mul_assoc]
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam]; congr 2; ring
  simp_rw [hslice, integral_const_mul]
  rw [integral_prod_symm _ hint_res]

end Helpers

/-! ### Repaired Lemma 4.2, Lemma 4.3, and Theorem 4.4 -/

section HyperbolicRemainder

/-- Quantitative Weyl lower remainder bound for the hyperbolic operator `H`: for any bounded open
Lipschitz domain `Ω ⊆ ℝⁿ⁺¹` and Dirichlet eigen-data `d` of `hyperbolicCoeff n`, there exists
`C ≥ 0` such that eventually as `λ → ∞`,
`λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω - rieszSum d.kappa λ ≤ C λ^((n+1)/2 + 2/3)`. -/
theorem rieszSum_hyperbolic_remainder_lower {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ lam : ℝ in atTop,
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω - rieszSum d.kappa lam ≤
        C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Ω
  have hΩ_ne_univ : Ωset ≠ Set.univ := ne_univ_of_isBounded_hyp hΩ_bdd
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  obtain ⟨C_lip, hC_lip0, hlip⟩ := hΩ_lip.exists_volume_sub_infDist_frontier_le hΩ_bdd
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : ℝE n)
  let R : ℝ := max R₀ 0
  have hy0_upper : ∀ y ∈ Ωset, y 0 ≤ R := fun y hy ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy : ‖y‖ ≤ R₀).trans
        (le_max_left R₀ 0)))
  obtain ⟨R_ξ, hR_ξ_pos, hR_ξ_out⟩ :=
    exists_freqBall_of_hyperbolicSymbol_le hΩ_bdd (c_lo := 1) (B_top := 1) zero_lt_one zero_le_one
  let K0 : Set (ℝE n) := Metric.closedBall (0 : ℝE n) R_ξ
  have hK0_meas : MeasurableSet K0 := Metric.isClosed_closedBall.measurableSet
  have hK0_fin : freqMeasure (n + 1) K0 ≠ ⊤ := by
    rw [freqMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ R_ξ).measure_lt_top.ne
  let μK := (freqMeasure (n + 1)).restrict K0
  have hμK_fin : IsFiniteMeasure μK := ⟨by rw [Measure.restrict_apply_univ]; exact hK0_fin.lt_top⟩
  let ν := (freqMeasure (n + 1)).prod (volume : Measure (ℝE n))
  let F : ℝE n × ℝE n → ℝ := fun p ↦ max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0
  have hF_weyl : weylIntegralHyperbolic n Ω = ∫ p in K0 ×ˢ Ωset, F p ∂ν := by
    let μΩ := (freqMeasure (n + 1)).prod (volume.restrict Ωset)
    have hμΩ_eq : μΩ = ν.restrict (Set.univ ×ˢ Ωset) := by
      dsimp only [μΩ, ν]
      conv_lhs => rw [← Measure.restrict_univ (μ := freqMeasure (n + 1))]
      rw [Measure.prod_restrict]
    have hae_Ω : ∀ᵐ p ∂μΩ, p.2 ∈ Ωset := by
      rw [hμΩ_eq]
      exact (ae_restrict_mem (MeasurableSet.univ.prod Ω.isOpen.measurableSet)).mono fun _ h ↦ h.2
    have h_ind : (K0 ×ˢ Set.univ).indicator F =ᵐ[μΩ] F := by
      filter_upwards [hae_Ω] with p hpΩ
      by_cases hp1 : p.1 ∈ K0
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hp1, Set.mem_univ _⟩)]
      · rw [Set.indicator_of_notMem fun h ↦ hp1 (Set.mem_prod.mp h).1]
        have hlt := hR_ξ_out p.1 p.2 hpΩ hp1
        have hle0 : 1 - hyperbolicPhaseSymbol n p.1 p.2 ≤ 0 := by
          rw [hyperbolicPhaseSymbol_def]; linarith
        exact (max_eq_right hle0).symm
    rw [weylIntegralHyperbolic_def]
    change ∫ p, F p ∂μΩ = _
    rw [← integral_congr_ae h_ind, integral_indicator (hK0_meas.prod MeasurableSet.univ),
      hμΩ_eq, Measure.restrict_restrict (hK0_meas.prod MeasurableSet.univ),
      show K0 ×ˢ Set.univ ∩ Set.univ ×ˢ Ωset = K0 ×ˢ Ωset by ext p; simp]
  let B0 : ℝ := Real.exp (2 * R) * R_ξ ^ 2
  let C₁ : ℝ := windowMomentC1 g
  let C₂ : ℝ := Real.exp 2 * ∑ j : Fin n, ∫ w : ℝE n, (partialCoord g j.succ w) ^ 2
  let C₃ : ℝ := 2 * Real.exp 2
  let V_K : ℝ := (freqMeasure (n + 1)).real K0
  let V_Ω : ℝ := volume.real Ωset
  let C_tot : ℝ := 2 * C_lip * V_K +
    (V_K * V_Ω) * (2 * C₃ * B0 + Real.exp (2 * R) * C₂ + C₁)
  have hC₁_nn : 0 ≤ C₁ := windowMomentC1_nonneg g
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hB0_nn : 0 ≤ B0 := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine ⟨C_tot, hC_tot_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlam : 0 < lam := by linarith
  let ε : ℝ := lam ^ (-(1 / 3 : ℝ))
  have hε : 0 < ε := Real.rpow_pos_of_pos hlam _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by norm_num)
  let gε := g.dilate hε
  let S2 : Set (ℝE n) := erodedDomain Ωset (2 * ε)
  have hS2_sub : S2 ⊆ Ωset := fun _ hx ↦ hx.1
  have hS2_meas : MeasurableSet S2 := (isOpen_erodedDomain Ω.isOpen (2 * ε)).measurableSet
  have hS2_bdd : IsBounded S2 := hΩ_bdd.subset hS2_sub
  have _ : IsFiniteMeasure (volume.restrict S2) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS2_bdd.measure_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict Ωset) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hc₃_bound : 0 ≤ windowMomentC3 gε - 1 ∧ windowMomentC3 gε - 1 ≤ C₃ * ε :=
    ⟨sub_nonneg.mpr (one_le_windowMomentC3 gε), windowMomentC3_dilate_sub_one_le hg hε hε1⟩
  have hpow_eps : lam⁻¹ * ε⁻¹ ^ 2 = ε := by
    dsimp only [ε]
    rw [← Real.rpow_neg hlam.le, neg_neg, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hlam]
    congr 1; norm_num
  have hc₁_bound : lam⁻¹ * windowMomentC1 gε = C₁ * ε := by
    rw [windowMomentC1_dilate g hε, ← mul_assoc, hpow_eps, mul_comm]
  have hc₂_bound : lam⁻¹ * windowMomentC2 gε ≤ C₂ * ε := by
    calc lam⁻¹ * windowMomentC2 gε
        ≤ lam⁻¹ * (ε⁻¹ ^ 2 * C₂) :=
          mul_le_mul_of_nonneg_left (windowMomentC2_dilate_le hg hε hε1) (inv_nonneg.mpr hlam.le)
      _ = (lam⁻¹ * ε⁻¹ ^ 2) * C₂ := by ring
      _ = C₂ * ε := by rw [hpow_eps, mul_comm]
  let δ : ℝ := (2 * C₃ * B0 + Real.exp (2 * R) * C₂ + C₁) * ε
  have hδ_nn : 0 ≤ δ := by positivity
  have hpt : ∀ p ∈ K0 ×ˢ S2,
      F p - δ ≤
        max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
          lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 := by
    rintro ⟨ξ, y⟩ ⟨hξ, hy⟩
    have hξ_norm : ‖ξ‖ ≤ R_ξ := by simpa [K0, Metric.mem_closedBall, dist_zero_right] using hξ
    have hξT_le : normSqTilde ξ ≤ R_ξ ^ 2 := by
      have h1 : normSqTilde ξ ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]; linarith [sq_nonneg (ξ 0)]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2)
    have hyR : Real.exp (2 * y 0) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.mpr (by linarith [hy0_upper y (hS2_sub hy)])
    have hB0_le : Real.exp (2 * y 0) * normSqTilde ξ ≤ B0 :=
      mul_le_mul hyR hξT_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
    have hterm1 : Real.exp (2 * y 0) * normSqTilde ξ * (windowMomentC3 gε - 1) ≤
        (2 * C₃ * B0) * ε := by
      calc Real.exp (2 * y 0) * normSqTilde ξ * (windowMomentC3 gε - 1)
          ≤ B0 * (C₃ * ε) := mul_le_mul hB0_le hc₃_bound.2 hc₃_bound.1 hB0_nn
        _ = C₃ * B0 * ε := by ring
        _ ≤ 2 * C₃ * B0 * ε := by nlinarith [hε.le, hC₃_nn, hB0_nn]
    have hterm2 : lam⁻¹ * Real.exp (2 * y 0) * windowMomentC2 gε ≤ Real.exp (2 * R) * C₂ * ε := by
      calc lam⁻¹ * Real.exp (2 * y 0) * windowMomentC2 gε
          = Real.exp (2 * y 0) * (lam⁻¹ * windowMomentC2 gε) := by ring
        _ ≤ Real.exp (2 * R) * (C₂ * ε) :=
            mul_le_mul hyR hc₂_bound (mul_nonneg (inv_nonneg.mpr hlam.le)
              (windowMomentC2_nonneg gε)) (Real.exp_nonneg _)
        _ = Real.exp (2 * R) * C₂ * ε := by ring
    have hgap : (1 - hyperbolicPhaseSymbol n ξ y) - δ ≤
        1 - (ξ 0) ^ 2 - Real.exp (2 * y 0) * normSqTilde ξ * windowMomentC3 gε -
          lam⁻¹ * Real.exp (2 * y 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε := by
      rw [hyperbolicPhaseSymbol_def]
      dsimp only [δ]
      linarith [hc₁_bound]
    dsimp only [F]
    rcases le_total (1 - hyperbolicPhaseSymbol n ξ y) 0 with hle | hge
    · rw [max_eq_right hle, zero_sub]
      exact (neg_nonpos.mpr hδ_nn).trans (le_max_right _ _)
    · rw [max_eq_left hge]
      exact hgap.trans (le_max_left _ _)
  let μS2 := (freqMeasure (n + 1)).prod (volume.restrict S2)
  let μKS2 := μK.prod (volume.restrict S2)
  have hμKS2_eq_prod : μKS2 = ν.restrict (K0 ×ˢ S2) := by
    dsimp only [μKS2, μK, ν]; rw [Measure.prod_restrict]
  have hμKS2_eq_univ : μKS2 = μS2.restrict (K0 ×ˢ Set.univ) := by
    dsimp only [μKS2, μK, μS2]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hKS2_fin : IsFiniteMeasure μKS2 := inferInstance
  have hint_F_KS2 : Integrable F μKS2 :=
    ((integrable_max_hyperbolic_on_prod hS2_bdd (C₀ := 0) zero_lt_one).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr (.of_forall fun p ↦
        congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; dsimp [normSqTilde]; ring))
  have hint_lhs : Integrable (fun p : ℝE n × ℝE n ↦ F p - δ) μKS2 :=
    hint_F_KS2.sub (integrable_const δ)
  have hint_rhs_S2 : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0)
      μS2 := by
    refine (integrable_max_hyperbolic_on_prod hS2_bdd (C₀ := 0)
      (windowMomentC3_pos gε)).mono' (by dsimp only [normSqTilde]; fun_prop) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hnn : 0 ≤ lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε +
        lam⁻¹ * windowMomentC1 gε := add_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.exp_nonneg _))
        (windowMomentC2_nonneg gε)) (mul_nonneg (inv_nonneg.mpr hlam.le) (windowMomentC1_nonneg gε))
    exact max_le_max_right 0 (by linarith)
  have hint_rhs : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0)
      μKS2 :=
    hint_rhs_S2.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hae_KS2 : ∀ᵐ p ∂μKS2, p ∈ K0 ×ˢ S2 := by
    rw [hμKS2_eq_prod]
    exact ae_restrict_mem (hK0_meas.prod hS2_meas)
  have h1_mono : ∫ p, (F p - δ) ∂μKS2 ≤
      ∫ p, max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 ∂μKS2 :=
    integral_mono_ae hint_lhs hint_rhs (hae_KS2.mono fun p hp ↦ hpt p hp)
  have h2_mono : ∫ p,
      max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 ∂μKS2 ≤
      ∫ p, max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 ∂μS2 := by
    rw [hμKS2_eq_univ]
    exact setIntegral_le_integral hint_rhs_S2 (.of_forall fun _ ↦ le_max_right _ _)
  have hKS2_real : μKS2.real Set.univ ≤ V_K * V_Ω := by
    dsimp only [μKS2, μK, V_K, V_Ω]
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hS2_sub hΩ_bdd.measure_lt_top.ne)
      measureReal_nonneg
  have hint_prod_ge : ∫ p, F p ∂μKS2 - (V_K * V_Ω) * δ ≤
      ∫ p, max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 ∂μS2 := by
    have hsub := h1_mono.trans h2_mono
    rw [integral_sub hint_F_KS2 (integrable_const δ), integral_const, smul_eq_mul] at hsub
    have hmul : μKS2.real Set.univ * δ ≤ (V_K * V_Ω) * δ :=
      mul_le_mul_of_nonneg_right hKS2_real hδ_nn
    linarith
  have hint_F_K0Ω : IntegrableOn F (K0 ×ˢ Ωset) ν := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact ((integrable_max_hyperbolic_on_prod hΩ_bdd (C₀ := 0) zero_lt_one).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr (.of_forall fun p ↦
        congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; dsimp [normSqTilde]; ring))
  have hvol_diff : volume.real Ωset - volume.real S2 ≤ 2 * C_lip * ε := by
    have hsub := hlip (2 * ε) (by positivity)
    rw [← erodedDomain_eq_infDist_frontier Ω.isOpen hΩ_ne_univ (2 * ε)] at hsub
    dsimp only [Ωset, S2] at hsub ⊢; linarith
  have hweyl_diff : weylIntegralHyperbolic n Ω - ∫ p, F p ∂μKS2 ≤ 2 * C_lip * V_K * ε := by
    rw [hF_weyl, hμKS2_eq_prod]
    have hdiff := setIntegral_sdiff (hK0_meas.prod hS2_meas) hint_F_K0Ω
      (Set.prod_mono Subset.rfl hS2_sub)
    have hsdiff_set : (K0 ×ˢ Ωset) \ (K0 ×ˢ S2) = K0 ×ˢ (Ωset \ S2) := by
      ext p; simp only [Set.mem_sdiff, Set.mem_prod]; tauto
    have hsdiff_fin : ν (K0 ×ˢ (Ωset \ S2)) < ⊤ := by
      dsimp only [ν]; rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hK0_fin.lt_top
        ((measure_mono Set.sdiff_subset).trans_lt hΩ_bdd.measure_lt_top)
    have hF_le1 : ∀ p : ℝE n × ℝE n, F p ≤ 1 := fun p ↦ by
      dsimp only [F]; rw [hyperbolicPhaseSymbol_def]
      have hnn : 0 ≤ (p.1 0) ^ 2 + Real.exp (2 * p.2 0) * normSqTilde p.1 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact max_le (by linarith) zero_le_one
    have hset_le : ∫ p in K0 ×ˢ (Ωset \ S2), F p ∂ν ≤ ν.real (K0 ×ˢ (Ωset \ S2)) := by
      have hint_sdiff : IntegrableOn F (K0 ×ˢ (Ωset \ S2)) ν :=
        hint_F_K0Ω.mono_set (hsdiff_set ▸ Set.sdiff_subset)
      have h1 := setIntegral_mono hint_sdiff (integrableOn_const hsdiff_fin.ne) hF_le1
      simpa [setIntegral_const] using h1
    have hν_real : ν.real (K0 ×ˢ (Ωset \ S2)) = V_K * (volume.real Ωset - volume.real S2) := by
      dsimp only [ν, V_K]
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, measureReal_sdiff hS2_sub hS2_meas hΩ_bdd.measure_lt_top.ne]
    rw [hsdiff_set] at hdiff
    have hmul : V_K * (volume.real Ωset - volume.real S2) ≤ V_K * (2 * C_lip * ε) :=
      mul_le_mul_of_nonneg_left hvol_diff measureReal_nonneg
    linarith
  have hcomb : weylIntegralHyperbolic n Ω -
      ∫ p, max (1 - (p.1 0) ^ 2 - Real.exp (2 * p.2 0) * normSqTilde p.1 * windowMomentC3 gε -
        lam⁻¹ * Real.exp (2 * p.2 0) * windowMomentC2 gε - lam⁻¹ * windowMomentC1 gε) 0 ∂μS2 ≤
      C_tot * ε := by
    dsimp only [C_tot, δ] at *; linarith
  have hpow_nn : 0 ≤ lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hlam.le _
  have hscaled := mul_le_mul_of_nonneg_left hcomb hpow_nn
  rw [mul_sub] at hscaled
  have hpow_mul : lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * (C_tot * ε) =
      C_tot * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    dsimp only [ε]
    rw [mul_left_comm, ← Real.rpow_add hlam]
    congr 2; ring
  have hlow := rieszSum_hyperbolic_lower_bound_eroded hΩ_bdd hg hε hlam d
  linarith

/-- Quantitative Weyl upper remainder bound for the hyperbolic operator `H`: for any bounded open
Lipschitz domain `Ω ⊆ ℝⁿ⁺¹` and Dirichlet eigen-data `d` of `hyperbolicCoeff n`, there exists
`C ≥ 0` such that eventually as `λ → ∞`,
`rieszSum d.kappa λ - λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω ≤ C λ^((n+1)/2 + 2/3)`. -/
theorem rieszSum_hyperbolic_remainder_upper {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ lam : ℝ in atTop,
      rieszSum d.kappa lam - lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω ≤
        C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Ω
  obtain ⟨g, hg⟩ := exists_unitBallCoherentWindow (n + 1)
  obtain ⟨C_lip_out, hC_lip_out0, hlip_out⟩ :=
    hΩ_lip.exists_volume_thickening_sdiff_le hΩ_bdd 1 zero_lt_one
  let S1 : Set (ℝE n) := Metric.thickening (1 : ℝ) Ωset
  have hS1_bdd : IsBounded S1 := hΩ_bdd.thickening
  obtain ⟨R₁_raw, hR₁_raw⟩ := hS1_bdd.subset_closedBall (0 : ℝE n)
  let R₁ : ℝ := max R₁_raw 0
  have hy0_S1 : ∀ y ∈ S1, y 0 ≤ R₁ := fun y hy ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁_raw hy : ‖y‖ ≤ R₁_raw).trans
        (le_max_left R₁_raw 0)))
  have hy0_Ω : ∀ x ∈ Ωset, x 0 ≤ R₁ := fun x hx ↦
    hy0_S1 x (Metric.self_subset_thickening zero_lt_one Ωset hx)
  let C₁ : ℝ := windowMomentC1 g
  let C₂ : ℝ := Real.exp 2 * ∑ j : Fin n, ∫ w : ℝE n, (partialCoord g j.succ w) ^ 2
  let C₃ : ℝ := 2 * Real.exp 2
  have hC₁_nn : 0 ≤ C₁ := windowMomentC1_nonneg g
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hC₃_nn : 0 ≤ C₃ := by positivity
  let c_lo : ℝ := (1 + C₃)⁻¹
  have hc_lo_pos : 0 < c_lo := by positivity
  let B_top : ℝ := 1 + C₁ + Real.exp (2 * R₁) * C₂
  have hB_top_nn : 0 ≤ B_top := by positivity
  obtain ⟨R_ξ1, hR_ξ1_pos, hR_ξ1_out⟩ :=
    exists_freqBall_of_hyperbolicSymbol_le hS1_bdd hc_lo_pos hB_top_nn
  let K1 : Set (ℝE n) := Metric.closedBall (0 : ℝE n) R_ξ1
  have hK1_meas : MeasurableSet K1 := Metric.isClosed_closedBall.measurableSet
  have hK1_fin : freqMeasure (n + 1) K1 ≠ ⊤ := by
    rw [freqMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ R_ξ1).measure_lt_top.ne
  let μK1 := (freqMeasure (n + 1)).restrict K1
  have hμK1_fin : IsFiniteMeasure μK1 := ⟨by rw [Measure.restrict_apply_univ]; exact hK1_fin.lt_top⟩
  let ν := (freqMeasure (n + 1)).prod (volume : Measure (ℝE n))
  let F : ℝE n × ℝE n → ℝ := fun p ↦ max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0
  let B1 : ℝ := Real.exp (2 * R₁) * R_ξ1 ^ 2
  let V_K1 : ℝ := (freqMeasure (n + 1)).real K1
  let V_S1 : ℝ := volume.real S1
  let C_up : ℝ := C_lip_out * V_K1 +
    (V_K1 * V_S1) * (C₃ * B1 + Real.exp (2 * R₁) * C₂ + C₁)
  have hB1_nn : 0 ≤ B1 := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hC_up_nn : 0 ≤ C_up := by positivity
  refine ⟨C_up, hC_up_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
  have hlam : 0 < lam := by linarith
  let ε : ℝ := lam ^ (-(1 / 3 : ℝ))
  have hε : 0 < ε := Real.rpow_pos_of_pos hlam _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by norm_num)
  let gε := g.dilate hε
  let c₃ := windowMomentC3 gε
  have hc₃_ge1 : 1 ≤ c₃ := one_le_windowMomentC3 gε
  have hc₃_pos : 0 < c₃ := lt_of_lt_of_le zero_lt_one hc₃_ge1
  have hc₃_inv_le1 : c₃⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc₃_ge1
  have hc₃_inv_pos : 0 < c₃⁻¹ := inv_pos.mpr hc₃_pos
  have hc₃_le_top : c₃ ≤ 1 + C₃ := by
    have hsub := windowMomentC3_dilate_sub_one_le hg hε hε1
    have hmul : (2 * Real.exp 2) * ε ≤ 2 * Real.exp 2 := by nlinarith [Real.exp_pos 2]
    dsimp only [c₃, C₃] at hsub ⊢; linarith
  have hc_lo_le : c_lo ≤ c₃⁻¹ := inv_anti₀ hc₃_pos hc₃_le_top
  have h1_sub_c3 : 0 ≤ 1 - c₃⁻¹ ∧ 1 - c₃⁻¹ ≤ C₃ * ε :=
    one_sub_inv_windowMomentC3_le hg hε hε1
  have hpow_eps : lam⁻¹ * ε⁻¹ ^ 2 = ε := by
    dsimp only [ε]
    rw [← Real.rpow_neg hlam.le, neg_neg, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hlam]
    congr 1; norm_num
  have hc₁_bound : lam⁻¹ * windowMomentC1 gε = C₁ * ε := by
    rw [windowMomentC1_dilate g hε, ← mul_assoc, hpow_eps, mul_comm]
  have hc₂_bound : lam⁻¹ * windowMomentC2 gε ≤ C₂ * ε := by
    calc lam⁻¹ * windowMomentC2 gε
        ≤ lam⁻¹ * (ε⁻¹ ^ 2 * C₂) :=
          mul_le_mul_of_nonneg_left (windowMomentC2_dilate_le hg hε hε1) (inv_nonneg.mpr hlam.le)
      _ = (lam⁻¹ * ε⁻¹ ^ 2) * C₂ := by ring
      _ = C₂ * ε := by rw [hpow_eps, mul_comm]
  let M : ℝ := windowMomentC1 gε + c₃⁻¹ * windowMomentC2 gε * Real.exp (2 * R₁)
  have hM_bound : lam⁻¹ * M ≤ (C₁ + Real.exp (2 * R₁) * C₂) * ε := by
    have h2 : lam⁻¹ * (c₃⁻¹ * windowMomentC2 gε * Real.exp (2 * R₁)) ≤
        Real.exp (2 * R₁) * C₂ * ε := by
      have hc2_nn : 0 ≤ lam⁻¹ * windowMomentC2 gε :=
        mul_nonneg (inv_nonneg.mpr hlam.le) (windowMomentC2_nonneg gε)
      calc lam⁻¹ * (c₃⁻¹ * windowMomentC2 gε * Real.exp (2 * R₁))
          = c₃⁻¹ * (Real.exp (2 * R₁) * (lam⁻¹ * windowMomentC2 gε)) := by ring
        _ ≤ 1 * (Real.exp (2 * R₁) * (C₂ * ε)) :=
            mul_le_mul hc₃_inv_le1 (mul_le_mul_of_nonneg_left hc₂_bound (Real.exp_nonneg _))
              (mul_nonneg (Real.exp_nonneg _) hc2_nn) zero_le_one
        _ = Real.exp (2 * R₁) * C₂ * ε := by ring
    calc lam⁻¹ * M
        = lam⁻¹ * windowMomentC1 gε + lam⁻¹ * (c₃⁻¹ * windowMomentC2 gε * Real.exp (2 * R₁)) := by
          dsimp only [M]; ring
      _ ≤ C₁ * ε + Real.exp (2 * R₁) * C₂ * ε := add_le_add hc₁_bound.le h2
      _ = (C₁ + Real.exp (2 * R₁) * C₂) * ε := by ring
  have hM_le_const : lam⁻¹ * M ≤ C₁ + Real.exp (2 * R₁) * C₂ :=
    hM_bound.trans (mul_le_of_le_one_right (by positivity) hε1)
  let Sε : Set (ℝE n) := Metric.thickening ε Ωset
  have hSε_sub_S1 : Sε ⊆ S1 := Metric.thickening_mono hε1 Ωset
  have hΩ_sub_Sε : Ωset ⊆ Sε := Metric.self_subset_thickening hε Ωset
  have hSε_meas : MeasurableSet Sε := Metric.isOpen_thickening.measurableSet
  have hSε_bdd : IsBounded Sε := hS1_bdd.subset hSε_sub_S1
  have _ : IsFiniteMeasure (volume.restrict Sε) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSε_bdd.measure_lt_top⟩
  let μSε := (freqMeasure (n + 1)).prod (volume.restrict Sε)
  let μK1Sε := μK1.prod (volume.restrict Sε)
  have hμK1Sε_eq_prod : μK1Sε = ν.restrict (K1 ×ˢ Sε) := by
    dsimp only [μK1Sε, μK1, ν]; rw [Measure.prod_restrict]
  have hμK1Sε_eq_univ : μK1Sε = μSε.restrict (K1 ×ˢ Set.univ) := by
    dsimp only [μK1Sε, μK1, μSε]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hμK1Sε_fin : IsFiniteMeasure μK1Sε := inferInstance
  let G : ℝE n × ℝE n → ℝ := fun p ↦
    max (1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + lam⁻¹ * M) 0
  have hμSε_eq : μSε = ν.restrict (Set.univ ×ˢ Sε) := by
    dsimp only [μSε, ν]
    conv_lhs => rw [← Measure.restrict_univ (μ := freqMeasure (n + 1))]
    rw [Measure.prod_restrict]
  have hG_int_Sε : Integrable G μSε :=
    integrable_max_hyperbolic_on_prod hSε_bdd (C₀ := lam⁻¹ * M) hc₃_inv_pos
  have hG_eq_K1 : ∫ p, G p ∂μSε = ∫ p, G p ∂μK1Sε := by
    have hae_Sε : ∀ᵐ p ∂μSε, p.2 ∈ Sε := by
      rw [hμSε_eq]
      exact (ae_restrict_mem (MeasurableSet.univ.prod hSε_meas)).mono fun _ h ↦ h.2
    have h_ind : (K1 ×ˢ Set.univ).indicator G =ᵐ[μSε] G := by
      filter_upwards [hae_Sε] with p hpSε
      by_cases hp1 : p.1 ∈ K1
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hp1, Set.mem_univ _⟩)]
      · rw [Set.indicator_of_notMem fun h ↦ hp1 (Set.mem_prod.mp h).1]
        have hlt := hR_ξ1_out p.1 p.2 (hSε_sub_S1 hpSε) hp1
        have hc_le : c_lo * Real.exp (2 * p.2 0) * normSqTilde p.1 ≤
            c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_lo_le (Real.exp_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hle0 : 1 - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 +
            lam⁻¹ * M ≤ 0 := by
          dsimp only [B_top] at hlt; linarith
        exact (max_eq_right hle0).symm
    rw [← integral_congr_ae h_ind, integral_indicator (hK1_meas.prod MeasurableSet.univ),
      ← hμK1Sε_eq_univ]
  let δ_up : ℝ := (C₃ * B1 + Real.exp (2 * R₁) * C₂ + C₁) * ε
  have hδ_up_nn : 0 ≤ δ_up := by positivity
  have hpt_up : ∀ p ∈ K1 ×ˢ Sε, G p ≤ F p + δ_up := by
    rintro ⟨ξ, y⟩ ⟨hξ, hy⟩
    have hξ_norm : ‖ξ‖ ≤ R_ξ1 := by simpa [K1, Metric.mem_closedBall, dist_zero_right] using hξ
    have hξT_le : normSqTilde ξ ≤ R_ξ1 ^ 2 := by
      have h1 : normSqTilde ξ ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]; linarith [sq_nonneg (ξ 0)]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2)
    have hyR1 : Real.exp (2 * y 0) ≤ Real.exp (2 * R₁) :=
      Real.exp_le_exp.mpr (by linarith [hy0_S1 y (hSε_sub_S1 hy)])
    have hB1_le : Real.exp (2 * y 0) * normSqTilde ξ ≤ B1 :=
      mul_le_mul hyR1 hξT_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
    have hterm1 : (1 - c₃⁻¹) * (Real.exp (2 * y 0) * normSqTilde ξ) ≤ C₃ * B1 * ε := by
      calc (1 - c₃⁻¹) * (Real.exp (2 * y 0) * normSqTilde ξ)
          ≤ (C₃ * ε) * B1 :=
            mul_le_mul h1_sub_c3.2 hB1_le (mul_nonneg (Real.exp_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hC₃_nn hε.le)
        _ = C₃ * B1 * ε := by ring
    have hgap : 1 - (ξ 0) ^ 2 - c₃⁻¹ * Real.exp (2 * y 0) * normSqTilde ξ + lam⁻¹ * M ≤
        (1 - hyperbolicPhaseSymbol n ξ y) + δ_up := by
      rw [hyperbolicPhaseSymbol_def]
      have hsplit : (1 - c₃⁻¹) * (Real.exp (2 * y 0) * normSqTilde ξ) =
          Real.exp (2 * y 0) * normSqTilde ξ - c₃⁻¹ * Real.exp (2 * y 0) * normSqTilde ξ := by
        ring
      dsimp only [δ_up]; linarith [hM_bound]
    dsimp only [G, F]
    have hle_max : 1 - hyperbolicPhaseSymbol n ξ y ≤ max (1 - hyperbolicPhaseSymbol n ξ y) 0 :=
      le_max_left _ _
    exact max_le (by linarith) (add_nonneg (le_max_right _ _) hδ_up_nn)
  have hint_F_K1Sε : Integrable F μK1Sε :=
    ((integrable_max_hyperbolic_on_prod hSε_bdd (C₀ := 0) zero_lt_one).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr (.of_forall fun p ↦
        congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; dsimp [normSqTilde]; ring))
  have hint_G_K1Sε : Integrable G μK1Sε :=
    hG_int_Sε.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hae_K1Sε : ∀ᵐ p ∂μK1Sε, p ∈ K1 ×ˢ Sε := by
    rw [hμK1Sε_eq_prod]; exact ae_restrict_mem (hK1_meas.prod hSε_meas)
  have hK1Sε_real : μK1Sε.real Set.univ ≤ V_K1 * V_S1 := by
    dsimp only [μK1Sε, μK1, V_K1, V_S1]
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hSε_sub_S1 hS1_bdd.measure_lt_top.ne)
      measureReal_nonneg
  have hmono_K1Sε : ∫ p, G p ∂μK1Sε ≤
      ∫ p, F p ∂μK1Sε + (V_K1 * V_S1) * (C₃ * B1 + Real.exp (2 * R₁) * C₂ + C₁) * ε := by
    have h1 := integral_mono_ae hint_G_K1Sε (hint_F_K1Sε.add (integrable_const δ_up))
      (hae_K1Sε.mono fun p hp ↦ hpt_up p hp)
    simp_rw [Pi.add_apply] at h1
    rw [integral_add hint_F_K1Sε (integrable_const δ_up), integral_const, smul_eq_mul] at h1
    have hmul : μK1Sε.real Set.univ * δ_up ≤
        (V_K1 * V_S1) * (C₃ * B1 + Real.exp (2 * R₁) * C₂ + C₁) * ε := by
      calc μK1Sε.real Set.univ * δ_up
          ≤ (V_K1 * V_S1) * δ_up := mul_le_mul_of_nonneg_right hK1Sε_real hδ_up_nn
        _ = (V_K1 * V_S1) * (C₃ * B1 + Real.exp (2 * R₁) * C₂ + C₁) * ε := by
          dsimp only [δ_up]; ring
    linarith
  have hsplit_F : ∫ p, F p ∂μK1Sε ≤ weylIntegralHyperbolic n Ω + C_lip_out * V_K1 * ε := by
    rw [hμK1Sε_eq_prod]
    have hint_F_on : IntegrableOn F (K1 ×ˢ Sε) ν := by
      rw [IntegrableOn, ← hμK1Sε_eq_prod]; exact hint_F_K1Sε
    have hdiff := setIntegral_sdiff (hK1_meas.prod Ω.isOpen.measurableSet) hint_F_on
      (Set.prod_mono Subset.rfl hΩ_sub_Sε)
    have hsdiff_set : (K1 ×ˢ Sε) \ (K1 ×ˢ Ωset) = K1 ×ˢ (Sε \ Ωset) := by
      ext p; simp only [Set.mem_sdiff, Set.mem_prod]; tauto
    have h1_le_weyl : ∫ p in K1 ×ˢ Ωset, F p ∂ν ≤ weylIntegralHyperbolic n Ω := by
      rw [weylIntegralHyperbolic_def]
      have hμΩ_eq : (freqMeasure (n + 1)).prod (volume.restrict Ωset) =
          ν.restrict (Set.univ ×ˢ Ωset) := by
        dsimp only [ν]
        conv_lhs => rw [← Measure.restrict_univ (μ := freqMeasure (n + 1))]
        rw [Measure.prod_restrict]
      have hint_F_univΩ : IntegrableOn F (Set.univ ×ˢ Ωset) ν := by
        rw [IntegrableOn, ← hμΩ_eq]
        exact (integrable_max_hyperbolic_on_prod hΩ_bdd (C₀ := 0) zero_lt_one).congr
          (.of_forall fun p ↦ congrArg (max · 0)
            (by rw [hyperbolicPhaseSymbol_def]; dsimp [normSqTilde]; ring))
      change _ ≤ ∫ p, F p ∂((freqMeasure (n + 1)).prod (volume.restrict Ωset))
      rw [hμΩ_eq]
      exact setIntegral_mono_set hint_F_univΩ (.of_forall fun _ ↦ le_max_right _ _)
        (Eventually.of_forall (Set.prod_mono (Set.subset_univ K1) Subset.rfl))
    have hsdiff_fin : ν (K1 ×ˢ (Sε \ Ωset)) < ⊤ := by
      dsimp only [ν]; rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hK1_fin.lt_top
        ((measure_mono (Set.sdiff_subset.trans hSε_sub_S1)).trans_lt hS1_bdd.measure_lt_top)
    have hF_le1 : ∀ p : ℝE n × ℝE n, F p ≤ 1 := fun p ↦ by
      dsimp only [F]; rw [hyperbolicPhaseSymbol_def]
      have hnn : 0 ≤ (p.1 0) ^ 2 + Real.exp (2 * p.2 0) * normSqTilde p.1 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact max_le (by linarith) zero_le_one
    have h2_le_collar : ∫ p in K1 ×ˢ (Sε \ Ωset), F p ∂ν ≤ C_lip_out * V_K1 * ε := by
      have hint_sdiff : IntegrableOn F (K1 ×ˢ (Sε \ Ωset)) ν :=
        hint_F_on.mono_set (hsdiff_set ▸ Set.sdiff_subset)
      have h1 := setIntegral_mono hint_sdiff (integrableOn_const hsdiff_fin.ne) hF_le1
      have hν_real : ν.real (K1 ×ˢ (Sε \ Ωset)) = V_K1 * volume.real (Sε \ Ωset) := by
        dsimp only [ν, V_K1]
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def]
      have hlip_ε := hlip_out ε ⟨hε, hε1⟩
      have hmul : V_K1 * volume.real (Sε \ Ωset) ≤ V_K1 * (C_lip_out * ε) :=
        mul_le_mul_of_nonneg_left hlip_ε measureReal_nonneg
      rw [setIntegral_const, smul_eq_mul, mul_one, hν_real] at h1
      linarith
    rw [hsdiff_set] at hdiff
    dsimp only [Ωset] at h1_le_weyl
    linarith
  have hup_raw := rieszSum_hyperbolic_le_thickening hΩ_bdd hg hε hy0_Ω d (lam := lam)
  have hup_raw' : rieszSum d.kappa lam ≤
      ∫ p in Set.univ ×ˢ Sε,
        max (lam - (p.1 0) ^ 2 - c₃⁻¹ * Real.exp (2 * p.2 0) * normSqTilde p.1 + M) 0
        ∂liouvilleMeasure (n + 1) := by
    refine hup_raw.trans_eq ?_
    refine setIntegral_congr_fun (MeasurableSet.univ.prod hSε_meas) fun p _ ↦ ?_
    congr 1; dsimp only [M, c₃, gε, normSqTilde]; ring
  have hup_res : rieszSum d.kappa lam ≤
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * ∫ p, G p ∂μK1Sε := by
    rw [← hG_eq_K1]
    exact hup_raw'.trans_eq (rescale_hyperbolic_max_integral hSε_bdd hc₃_inv_pos hlam (M := M))
  have hpow_nn : 0 ≤ lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hlam.le _
  have hpow_mul : lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * (C_up * ε) =
      C_up * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    dsimp only [ε]
    rw [mul_left_comm, ← Real.rpow_add hlam]
    congr 2; ring
  have hcomb : ∫ p, G p ∂μK1Sε ≤ weylIntegralHyperbolic n Ω + C_up * ε := by
    dsimp only [C_up]; linarith
  have hscaled := mul_le_mul_of_nonneg_left hcomb hpow_nn
  rw [mul_add, hpow_mul] at hscaled
  linarith

/-- Quantitative Weyl remainder estimate for the hyperbolic operator
`H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}`: for any bounded open Lipschitz domain `Ω ⊆ ℝⁿ⁺¹` and
Dirichlet eigen-data `d` of `hyperbolicCoeff n`,
`rieszSum d.kappa λ - λ^(1 + (n+1)/2) weylIntegralHyperbolic n Ω = O(λ^((n+1)/2 + 2/3))`
as `λ → ∞`. -/
theorem rieszSum_hyperbolic_remainder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_lip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)))
    (d : DirichletEigenData Ω (hyperbolicCoeff n)) :
    (fun lam : ℝ ↦
      rieszSum d.kappa lam -
        lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω)
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) := by
  obtain ⟨C_lo, hC_lo, hlo⟩ := rieszSum_hyperbolic_remainder_lower hΩ_bdd hΩ_lip d
  obtain ⟨C_hi, hC_hi, hhi⟩ := rieszSum_hyperbolic_remainder_upper hΩ_bdd hΩ_lip d
  refine IsBigO.of_bound (max C_lo C_hi) ?_
  filter_upwards [hlo, hhi, eventually_ge_atTop (0 : ℝ)] with lam h1 h2 hlam0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hlam0 _), abs_le]
  have h1' : -(max C_lo C_hi * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) ≤
      rieszSum d.kappa lam - lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω := by
    have hpow := Real.rpow_nonneg hlam0 (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)
    have hm : C_lo * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) ≤
        max C_lo C_hi * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    linarith
  have h2' : rieszSum d.kappa lam -
      lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω ≤
      max C_lo C_hi * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) := by
    have hpow := Real.rpow_nonneg hlam0 (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)
    have hm : C_hi * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) ≤
        max C_lo C_hi * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
    linarith
  exact ⟨h1', h2'⟩

private lemma weylIntegralHyperbolic_ball_pos (n : ℕ) :
    0 < weylIntegralHyperbolic n (Metric.ball (0 : ℝE n) 1) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  let Ωset : Set (ℝE n) := Metric.ball 0 1
  let μ := (freqMeasure (n + 1)).prod (volume.restrict Ωset)
  have hint : Integrable (fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0) μ :=
    (integrable_max_hyperbolicPhaseSymbol (n := n) (S := Ωset)
      Metric.isBounded_ball (C₀ := 0) zero_lt_one).congr (.of_forall fun p ↦
        congrArg (max · 0) (by rw [hyperbolicPhaseSymbol_def]; ring))
  rw [weylIntegralHyperbolic_def]
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ le_max_right _ _) hint).mpr ?_
  let δ : ℝ := (2 * Real.exp 1)⁻¹
  have hδ : 0 < δ := by positivity
  let U := Metric.ball (0 : ℝE n) δ ×ˢ Ωset
  have hU_sub : U ⊆ Function.support fun p : ℝE n × ℝE n ↦
      max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0 := by
    intro ⟨ξ, y⟩ ⟨hξ, hy⟩
    have hξ_norm : ‖ξ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hy_norm : ‖y‖ < 1 := by simpa [Ωset, Metric.mem_ball, dist_zero_right] using hy
    have hy0 : y 0 ≤ 1 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans
      hy_norm.le)
    have hsum_le : (ξ 0) ^ 2 + normSqTilde ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hsym_lt : hyperbolicPhaseSymbol n ξ y < 1 := by
      rw [hyperbolicPhaseSymbol_def]
      have hexp_le : Real.exp (2 * y 0) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      calc (ξ 0) ^ 2 + Real.exp (2 * y 0) * normSqTilde ξ
          ≤ (ξ 0) ^ 2 + Real.exp 2 * normSqTilde ξ := add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_right hexp_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ Real.exp 2 * ((ξ 0) ^ 2 + normSqTilde ξ) := by nlinarith [sq_nonneg (ξ 0), h1_le_exp]
        _ = Real.exp 2 * ‖ξ‖ ^ 2 := by rw [hsum_le]
        _ < Real.exp 2 * δ ^ 2 := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hξ_norm (norm_nonneg _) two_ne_zero) (Real.exp_pos 2)
        _ = 1 / 4 := by
            dsimp only [δ]
            rw [inv_pow, mul_pow, ← Real.exp_nat_mul]
            have hexp2 : Real.exp ((2 : ℕ) * 1) = Real.exp 2 := by norm_num
            rw [hexp2]; field_simp [(Real.exp_pos 2).ne']; norm_num
        _ < 1 := by norm_num
    exact ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hsym_lt))
  have hfreq_pos : 0 < (freqMeasure (n + 1)) (Metric.ball (0 : ℝE n) δ) := by
    rw [freqMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (Metric.measure_ball_pos volume 0 hδ).ne'
  have hΩ_pos : 0 < volume.restrict Ωset Ωset := by
    rw [Measure.restrict_apply_self]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
  change 0 < μ U
  rw [show μ U = freqMeasure (n + 1) (Metric.ball 0 δ) * volume.restrict Ωset Ωset from
    Measure.prod_prod _ _]
  exact ENNReal.mul_pos hfreq_pos.ne' hΩ_pos.ne'

/-- Unconditional non-degenerate joint-hypothesis witness for the hyperbolic quantitative Weyl
remainder estimate: for every `n : ℕ`, the open unit ball `Ω = Metric.ball 0 1 ⊆ ℝⁿ⁺¹` is bounded
and Lipschitz, has strictly positive hyperbolic Weyl coefficient `0 < weylIntegralHyperbolic n Ω`,
and admits Dirichlet eigen-data `d` of `hyperbolicCoeff n` satisfying
`rieszSum_hyperbolic_remainder_lower`, `rieszSum_hyperbolic_remainder_upper`, and
`rieszSum_hyperbolic_remainder`. -/
theorem unitBall_hyperbolic_remainder_witness (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin n)) ∧
      0 < weylIntegralHyperbolic n (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      ∃ d : DirichletEigenData Ω (hyperbolicCoeff n),
        (∃ C ≥ (0 : ℝ), ∀ᶠ lam : ℝ in atTop,
          lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω - rieszSum d.kappa lam ≤
            C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) ∧
        (∃ C ≥ (0 : ℝ), ∀ᶠ lam : ℝ in atTop,
          rieszSum d.kappa lam -
              lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω ≤
            C * lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) ∧
        (fun lam : ℝ ↦
          rieszSum d.kappa lam -
            lam ^ (1 + ((n + 1 : ℕ) : ℝ) / 2) * weylIntegralHyperbolic n Ω)
          =O[atTop] (fun lam : ℝ ↦ lam ^ (((n + 1 : ℕ) : ℝ) / 2 + 2 / 3)) := by
  intro Ω
  have hΩ_bdd : IsBounded (Ω : Set (ℝE n)) := Metric.isBounded_ball
  have hΩ_lip : (Ω : Set (ℝE n)).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
    change (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n))
    exact Set.isLipschitzDomain_ball (d := n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_lt_one
  have hΩ_ne : (Ω : Set (ℝE n)).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨d⟩ := exists_dirichletEigenData_hyperbolic hΩ_bdd hΩ_ne
  exact ⟨hΩ_bdd, hΩ_lip, weylIntegralHyperbolic_ball_pos n, d,
    rieszSum_hyperbolic_remainder_lower hΩ_bdd hΩ_lip d,
    rieszSum_hyperbolic_remainder_upper hΩ_bdd hΩ_lip d,
    rieszSum_hyperbolic_remainder hΩ_bdd hΩ_lip d⟩

end HyperbolicRemainder

end Papers.arxiv_2406_16657
