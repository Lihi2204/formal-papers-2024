module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_11174.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Combinatorial-to-Resistance Distance Comparison and Refined Arcsine Calculus (`arXiv:2405.11174`)

This module formalizes the combinatorial-versus-resistance distance and diameter comparison,
the derivative and fundamental-theorem-of-calculus identities for the refined heat-kernel
integrand, and the asymptotic arcsine-sum limit as vertex degrees grow without bound, from
Sections 1 and 2 of Yi C. Huang and Ze Yang, *Refined Diameter Bounds under Curvature Dimension
Conditions* (`arXiv:2405.11174v1`).

## Main declarations

- **Combinatorial vs. resistance distances and diameters**:
  `Papers.arxiv_2405_11174.combDist_le_sqrt_maxNormDeg_mul_resistanceDist`,
  `Papers.arxiv_2405_11174.combEDiam_le_ofReal_mul_resistanceEDiam`,
  `Papers.arxiv_2405_11174.combDiam_le_sqrt_maxNormDeg_mul_resistanceDiam`.
- **Refined heat-kernel integrand and arcsine bound**:
  `Papers.arxiv_2405_11174.refinedKernelIntegrand`,
  `Papers.arxiv_2405_11174.refinedArcsinBound`,
  `Papers.arxiv_2405_11174.hasDerivAt_neg_sqrt_arcsin`,
  `Papers.arxiv_2405_11174.intervalIntegral_refinedKernelIntegrand_eq`,
  `Papers.arxiv_2405_11174.intervalIntegral_refinedKernelIntegrand_le`,
  `Papers.arxiv_2405_11174.refinedArcsinBound_mono_deg`.
- **Asymptotic remarks**: `Papers.arxiv_2405_11174.refinedArcsinBound_add_lt_pi_mul_sqrt`,
  `Papers.arxiv_2405_11174.tendsto_arcsin_refined_add`,
  `Papers.arxiv_2405_11174.tendsto_refinedArcsinBound_add`.

## Source correspondence

- `main.tex` (`arXiv:2405.11174v1`):
  - Lemma 1.7 (`\label{lem 1.7}`, lines 151–156):
    `Papers.arxiv_2405_11174.combDist_le_sqrt_maxNormDeg_mul_resistanceDist`,
    `Papers.arxiv_2405_11174.combEDiam_le_ofReal_mul_resistanceEDiam`,
    `Papers.arxiv_2405_11174.combDiam_le_sqrt_maxNormDeg_mul_resistanceDiam`.
  - Remark 1.9 (lines 166–170): `Papers.arxiv_2405_11174.refinedArcsinBound_add_lt_pi_mul_sqrt`,
    `Papers.arxiv_2405_11174.tendsto_arcsin_refined_add`,
    `Papers.arxiv_2405_11174.tendsto_refinedArcsinBound_add`.
  - Proof calculations for Theorem 1.8 and Corollary 1.10 (lines 216–221, 242–243):
    `Papers.arxiv_2405_11174.refinedKernelIntegrand`,
    `Papers.arxiv_2405_11174.refinedArcsinBound`,
    `Papers.arxiv_2405_11174.hasDerivAt_neg_sqrt_arcsin`,
    `Papers.arxiv_2405_11174.intervalIntegral_refinedKernelIntegrand_eq`,
    `Papers.arxiv_2405_11174.intervalIntegral_refinedKernelIntegrand_le`,
    `Papers.arxiv_2405_11174.refinedArcsinBound_mono_deg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11174

open WeightedGraph

/-! ### Combinatorial-to-Resistance Distance Comparison -/

section CombinatorialVsResistance

private lemma hasGammaLe_combDist {V : Type*} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : ∀ x, 0 < m x) (hbdd : HasBoundedNormDeg w m) (x₀ : V) :
    HasGammaLe w m (fun z ↦ combDist hw x₀ z) (maxNormDeg w m / 2) := by
  let G := supportGraph w hw
  have hadj_sq : ∀ x y : V, w x y * (combDist hw x₀ y - combDist hw x₀ x) ^ 2 ≤ w x y := by
    intro x y
    rcases (hw.nonneg x y).eq_or_lt with hw0 | hwpos
    · rw [← hw0, zero_mul]
    · have hadj : G.Adj x y := (supportGraph_adj w hw x y).mpr hwpos
      have hdiff : (combDist hw x₀ y - combDist hw x₀ x) ^ 2 ≤ 1 := by
        simp only [combDist_def]
        rcases hadj.diff_dist_adj (u := x₀) with h | h | h
        · rw [h, sub_self, sq]; norm_num
        · rw [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_pow]
        · by_cases h0 : G.dist x₀ x = 0
          · rw [h, h0, zero_tsub, sub_self, sq]; norm_num
          · have h1 : 1 ≤ G.dist x₀ x := Nat.one_le_iff_ne_zero.mpr h0
            rw [h, Nat.cast_sub h1, Nat.cast_one]
            rw [show ((G.dist x₀ x : ℝ) - 1 - G.dist x₀ x) = -1 by ring]
            norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff hwpos.le
  have hfin : HasFiniteGamma w (fun z ↦ combDist hw x₀ z) := by
    rw [hasFiniteGamma_iff]
    intro x
    exact Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
      (hadj_sq x) (hw.summable x)
  rw [hasGammaLe_iff]
  refine ⟨hfin, fun x ↦ ?_⟩
  have hsum : ∑' y, w x y * (combDist hw x₀ y - combDist hw x₀ x) ^ 2 ≤ weightedDegree w x := by
    rw [weightedDegree_def]
    exact (hfin x).tsum_le_tsum (hadj_sq x) (hw.summable x)
  calc beGamma w m (fun z ↦ combDist hw x₀ z) x
      = (1 / 2 : ℝ) * (m x)⁻¹ * ∑' y, w x y * (combDist hw x₀ y - combDist hw x₀ x) ^ 2 :=
        beGamma_eq_tsum w m _ x
    _ ≤ (1 / 2 : ℝ) * (m x)⁻¹ * weightedDegree w x :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (inv_nonneg.mpr (hm x).le))
    _ = normDeg w m x / 2 := by rw [normDeg_def]; ring
    _ ≤ maxNormDeg w m / 2 :=
        div_le_div_of_nonneg_right (normDeg_le_maxNormDeg hbdd x) zero_le_two

/-- The combinatorial distance between any two vertices of a connected locally summable weighted
graph with bounded normalized degree is bounded above by
$\sqrt{\mathrm{Deg}_{\max} / 2}$ times their resistance distance. -/
theorem combDist_le_sqrt_maxNormDeg_mul_resistanceDist {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) {m : V → ℝ}
    (hm : ∀ x, 0 < m x) (hbdd : HasBoundedNormDeg w m) (x₀ y₀ : V) :
    combDist hw x₀ y₀ ≤ Real.sqrt (maxNormDeg w m / 2) * resistanceDist w m x₀ y₀ := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · rw [Subsingleton.elim y₀ x₀, combDist_self]
    exact mul_nonneg (Real.sqrt_nonneg _) (resistanceDist_nonneg w m x₀ x₀)
  · have hD_pos : 0 < maxNormDeg w m :=
      (normDeg_pos_of_nontrivial_connected hw hconn hm x₀).trans_le
        (normDeg_le_maxNormDeg hbdd x₀)
    have hD2_pos : 0 < maxNormDeg w m / 2 := by positivity
    let A : ℝ := Real.sqrt (maxNormDeg w m / 2)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr hD2_pos
    have hA_sq : A ^ 2 = maxNormDeg w m / 2 := Real.sq_sqrt hD2_pos.le
    have hf_gamma : HasGammaLe w m (fun z ↦ combDist hw x₀ z / A) 1 := by
      have hscaled := (hasGammaLe_combDist hw hm hbdd x₀).smul_inv A
      have hdiv : (maxNormDeg w m / 2) / A ^ 2 = 1 := by
        rw [hA_sq, div_self hD2_pos.ne']
      rwa [hdiv] at hscaled
    have habs := abs_sub_le_resistanceDist hw hconn hm hf_gamma x₀ y₀
    have hcomb_eq : |combDist hw x₀ y₀ / A - combDist hw x₀ x₀ / A| = combDist hw x₀ y₀ / A := by
      rw [combDist_self, zero_div, sub_zero,
        abs_of_nonneg (div_nonneg (combDist_nonneg hw x₀ y₀) hA_pos.le)]
    rw [hcomb_eq, div_le_iff₀ hA_pos, mul_comm] at habs
    exact habs

/-- The extended combinatorial diameter of a connected locally summable weighted graph with bounded
normalized degree is at most `ENNReal.ofReal (Real.sqrt (maxNormDeg w m / 2))` times its extended
resistance diameter. -/
theorem combEDiam_le_ofReal_mul_resistanceEDiam {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) {m : V → ℝ}
    (hm : ∀ x, 0 < m x) (hbdd : HasBoundedNormDeg w m) :
    combEDiam hw ≤ ENNReal.ofReal (Real.sqrt (maxNormDeg w m / 2)) * resistanceEDiam w m := by
  rw [combEDiam_def, iSup₂_le_iff]
  intro x y
  calc ENNReal.ofReal (combDist hw x y)
      ≤ ENNReal.ofReal (Real.sqrt (maxNormDeg w m / 2) * resistanceDist w m x y) :=
        ENNReal.ofReal_le_ofReal
          (combDist_le_sqrt_maxNormDeg_mul_resistanceDist hw hconn hm hbdd x y)
    _ = ENNReal.ofReal (Real.sqrt (maxNormDeg w m / 2)) *
          ENNReal.ofReal (resistanceDist w m x y) :=
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    _ ≤ ENNReal.ofReal (Real.sqrt (maxNormDeg w m / 2)) * resistanceEDiam w m := by
        gcongr
        rw [resistanceEDiam_def]
        exact le_iSup₂ (f := fun a b ↦ ENNReal.ofReal (resistanceDist w m a b)) x y

/-- For a connected locally summable weighted graph with finite combinatorial diameter, bounded
normalized degree, and bounded resistance distances, the combinatorial diameter is bounded above
by $\sqrt{\mathrm{Deg}_{\max} / 2}$ times the resistance diameter. -/
theorem combDiam_le_sqrt_maxNormDeg_mul_resistanceDiam {V : Type*} {w : V → V → ℝ}
    (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) {m : V → ℝ}
    (hm : ∀ x, 0 < m x) (hbdd : HasBoundedNormDeg w m)
    (hfin : (supportGraph w hw).ediam ≠ ⊤)
    (hres : BddAbove {r : ℝ | ∃ x y, r = resistanceDist w m x y}) :
    combDiam hw ≤ Real.sqrt (maxNormDeg w m / 2) * resistanceDiam w m := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := (supportGraph w hw).exists_edist_eq_ediam_of_ne_top hfin
  have hdiam_eq : combDiam hw = combDist hw u v := by
    rw [combDiam_def, combDist_def, SimpleGraph.diam, SimpleGraph.dist, huv]
  rw [hdiam_eq]
  refine (combDist_le_sqrt_maxNormDeg_mul_resistanceDist hw hconn hm hbdd u v).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [resistanceDiam_def]
  exact le_csSup hres ⟨u, v, rfl⟩

end CombinatorialVsResistance

/-! ### Heat-Kernel Integrand and Arcsine Integral Identities -/

section RefinedCalculus

/-- Integrand $\frac{\sqrt{Kn}\,e^{-Kt}}{\sqrt{Kn/(2D) + 1 - e^{-2Kt}}}$ arising from the
heat-semigroup differential inequality under $CD(K, n)$. -/
noncomputable def refinedKernelIntegrand (K n D t : ℝ) : ℝ :=
  Real.sqrt (K * n) * Real.exp (-K * t) /
    Real.sqrt (K * n / (2 * D) + 1 - Real.exp (-2 * K * t))

lemma refinedKernelIntegrand_def (K n D t : ℝ) :
    refinedKernelIntegrand K n D t =
      Real.sqrt (K * n) * Real.exp (-K * t) /
        Real.sqrt (K * n / (2 * D) + 1 - Real.exp (-2 * K * t)) := rfl

/-- Refined arcsine bound $\sqrt{n / K} \arcsin \frac{1}{\sqrt{Kn/(2D) + 1}}$. -/
noncomputable def refinedArcsinBound (K n D : ℝ) : ℝ :=
  Real.sqrt (n / K) * Real.arcsin (1 / Real.sqrt (K * n / (2 * D) + 1))

lemma refinedArcsinBound_def (K n D : ℝ) :
    refinedArcsinBound K n D =
      Real.sqrt (n / K) * Real.arcsin (1 / Real.sqrt (K * n / (2 * D) + 1)) := rfl

/-- Explicit antiderivative of `refinedKernelIntegrand K n D` on $[0, \infty)$ for
$K, n, D > 0$. -/
theorem hasDerivAt_neg_sqrt_arcsin {K n D t : ℝ} (hK : 0 < K) (hn : 0 < n) (hD : 0 < D)
    (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦
        -Real.sqrt (n / K) * Real.arcsin (Real.exp (-K * s) / Real.sqrt (K * n / (2 * D) + 1)))
      (refinedKernelIntegrand K n D t) t := by
  let A : ℝ := K * n / (2 * D) + 1
  let C : ℝ := Real.sqrt A
  have hA_gt : 1 < A := by
    have : 0 < K * n / (2 * D) := by positivity
    linarith
  have hA_pos : 0 < A := by linarith
  have hC_gt : 1 < C := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hA_gt
  have hC_pos : 0 < C := by linarith
  have hC_sq : C ^ 2 = A := Real.sq_sqrt hA_pos.le
  have hexp_le : Real.exp (-K * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-K * t) := Real.exp_pos _
  have hu_pos : 0 < Real.exp (-K * t) / C := div_pos hexp_pos hC_pos
  have hu_lt : Real.exp (-K * t) / C < 1 := by
    rw [div_lt_one hC_pos]
    linarith
  have h_lin : HasDerivAt (fun s ↦ -K * s) (-K) t := by
    simpa using (hasDerivAt_id t).const_mul (-K)
  have h_exp : HasDerivAt (fun s ↦ Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t :=
    h_lin.exp
  have h_div : HasDerivAt (fun s ↦ Real.exp (-K * s) / C) (Real.exp (-K * t) * (-K) / C) t :=
    h_exp.div_const C
  have h_arcsin :
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2))
        (Real.exp (-K * t) / C) :=
    Real.hasDerivAt_arcsin (by linarith) hu_lt.ne
  have h_comp := (h_arcsin.comp t h_div).const_mul (-Real.sqrt (n / K))
  refine h_comp.congr_deriv ?_
  have hexp2 : Real.exp (-K * t) ^ 2 = Real.exp (-2 * K * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hden_pos : 0 < A - Real.exp (-2 * K * t) := by
    have : Real.exp (-2 * K * t) ≤ 1 := by
      rw [← hexp2]
      nlinarith
    linarith
  have hsqrt_den : C * Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2) =
      Real.sqrt (A - Real.exp (-2 * K * t)) := by
    calc C * Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2)
        = Real.sqrt (C ^ 2) * Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2) := by
          rw [Real.sqrt_sq hC_pos.le]
      _ = Real.sqrt (C ^ 2 * (1 - (Real.exp (-K * t) / C) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg C) _).symm
      _ = Real.sqrt (A - Real.exp (-2 * K * t)) := by
          congr 1
          rw [div_pow, hC_sq, hexp2]
          field_simp [hA_pos.ne']
  have hsqrt_num : Real.sqrt (n / K) * K = Real.sqrt (K * n) := by
    calc Real.sqrt (n / K) * K
        = Real.sqrt (n / K) * Real.sqrt (K ^ 2) := by rw [Real.sqrt_sq hK.le]
      _ = Real.sqrt ((n / K) * K ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (K * n) := by
          congr 1
          field_simp [hK.ne']
  have hinner_ne : Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2) ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    nlinarith
  rw [refinedKernelIntegrand_def]
  change -Real.sqrt (n / K) *
      (1 / Real.sqrt (1 - (Real.exp (-K * t) / C) ^ 2) * (Real.exp (-K * t) * (-K) / C)) =
    Real.sqrt (K * n) * Real.exp (-K * t) / Real.sqrt (A - Real.exp (-2 * K * t))
  rw [← hsqrt_den, ← hsqrt_num]
  field_simp [hC_pos.ne', hinner_ne]

/-- Fundamental theorem of calculus evaluation of `∫ t in 0..T, refinedKernelIntegrand K n D t`
for `0 ≤ T` and `K, n, D > 0`. -/
theorem intervalIntegral_refinedKernelIntegrand_eq {K n D T : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hD : 0 < D) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, refinedKernelIntegrand K n D t =
      refinedArcsinBound K n D -
        Real.sqrt (n / K) * Real.arcsin (Real.exp (-K * T) / Real.sqrt (K * n / (2 * D) + 1)) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt
        (fun s ↦
          -Real.sqrt (n / K) * Real.arcsin (Real.exp (-K * s) / Real.sqrt (K * n / (2 * D) + 1)))
        (refinedKernelIntegrand K n D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact hasDerivAt_neg_sqrt_arcsin hK hn hD ht.1
  have hcont : ContinuousOn (refinedKernelIntegrand K n D) (Set.uIcc 0 T) := by
    have hnum : ContinuousOn (fun t ↦ Real.sqrt (K * n) * Real.exp (-K * t)) (Set.uIcc 0 T) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hden : ContinuousOn
        (fun t ↦ Real.sqrt (K * n / (2 * D) + 1 - Real.exp (-2 * K * t))) (Set.uIcc 0 T) :=
      (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sqrt.continuousOn
    have hne : ∀ t ∈ Set.uIcc 0 T,
        Real.sqrt (K * n / (2 * D) + 1 - Real.exp (-2 * K * t)) ≠ 0 := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      refine (Real.sqrt_pos.mpr ?_).ne'
      have hexp_le : Real.exp (-2 * K * t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
      have hfrac : 0 < K * n / (2 * D) := by positivity
      linarith
    have hfun : refinedKernelIntegrand K n D =
        (fun t ↦ Real.sqrt (K * n) * Real.exp (-K * t)) /
          (fun t ↦ Real.sqrt (K * n / (2 * D) + 1 - Real.exp (-2 * K * t))) :=
      funext fun t ↦ refinedKernelIntegrand_def K n D t
    rw [hfun]
    exact hnum.div hden hne
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint, refinedArcsinBound_def]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Uniform upper bound `∫ t in 0..T, refinedKernelIntegrand K n D t ≤ refinedArcsinBound K n D`
for all `T ≥ 0` and `K, n, D > 0`. -/
theorem intervalIntegral_refinedKernelIntegrand_le {K n D T : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hD : 0 < D) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, refinedKernelIntegrand K n D t ≤ refinedArcsinBound K n D := by
  rw [intervalIntegral_refinedKernelIntegrand_eq hK hn hD hT, sub_le_self_iff]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  rw [Real.arcsin_nonneg]
  positivity

/-- Monotonicity of `refinedArcsinBound K n D` with respect to the degree bound `D > 0` for
positive `K` and `n`. -/
theorem refinedArcsinBound_mono_deg {K n D₁ D₂ : ℝ} (hK : 0 < K) (hn : 0 < n) (hD₁ : 0 < D₁)
    (hD : D₁ ≤ D₂) :
    refinedArcsinBound K n D₁ ≤ refinedArcsinBound K n D₂ := by
  rw [refinedArcsinBound_def, refinedArcsinBound_def]
  refine mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin ?_) (Real.sqrt_nonneg _)
  have hD₂ : 0 < D₂ := hD₁.trans_le hD
  have hKn : 0 ≤ K * n := (mul_pos hK hn).le
  have hpos : 0 < Real.sqrt (K * n / (2 * D₂) + 1) := by positivity
  gcongr

end RefinedCalculus

/-! ### Asymptotic Remarks on the Arcsine Bound -/

section Remarks

private lemma arcsin_refined_lt_pi_div_two {K n D : ℝ} (hK : 0 < K) (hn : 0 < n) (hD : 0 < D) :
    Real.arcsin (1 / Real.sqrt (K * n / (2 * D) + 1)) < Real.pi / 2 := by
  rw [Real.arcsin_lt_pi_div_two]
  have hgt : 1 < Real.sqrt (K * n / (2 * D) + 1) := by
    have hfrac : 0 < K * n / (2 * D) := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (K * n / (2 * D) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact (div_lt_one (by linarith)).mpr hgt

/-- For any positive `K`, `n`, `D₁`, `D₂`, the sum of two refined arcsine bounds is strictly less
than `π * √(n / K)`. -/
theorem refinedArcsinBound_add_lt_pi_mul_sqrt {K n D₁ D₂ : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    refinedArcsinBound K n D₁ + refinedArcsinBound K n D₂ < Real.pi * Real.sqrt (n / K) := by
  rw [refinedArcsinBound_def, refinedArcsinBound_def, ← mul_add]
  have h1 := arcsin_refined_lt_pi_div_two hK hn hD₁
  have h2 := arcsin_refined_lt_pi_div_two hK hn hD₂
  have hsqrt : 0 < Real.sqrt (n / K) := Real.sqrt_pos.mpr (div_pos hn hK)
  calc Real.sqrt (n / K) *
        (Real.arcsin (1 / Real.sqrt (K * n / (2 * D₁) + 1)) +
          Real.arcsin (1 / Real.sqrt (K * n / (2 * D₂) + 1)))
      < Real.sqrt (n / K) * (Real.pi / 2 + Real.pi / 2) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hsqrt
    _ = Real.pi * Real.sqrt (n / K) := by ring

private lemma tendsto_arcsin_refined_single {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    Filter.Tendsto (fun D : ℝ ↦ Real.arcsin (1 / Real.sqrt (K * n / (2 * D) + 1)))
      Filter.atTop (nhds (Real.pi / 2)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · refine Filter.Eventually.of_forall fun D ↦ ha0.trans_le (Real.arcsin_nonneg.mpr ?_)
      positivity
    · have haIco : a ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], ha⟩
      have hsin_lt : Real.sin a < 1 :=
        (Real.lt_arcsin_iff_sin_lt' haIco).mp (by simpa [Real.arcsin_one] using ha)
      have hsin_nonneg : 0 ≤ Real.sin a :=
        Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
      have h1ms_pos : 0 < 1 - Real.sin a ^ 2 := by nlinarith
      refine (Filter.eventually_gt_atTop (max 0 (K * n / (2 * (1 - Real.sin a ^ 2))))).mono ?_
      intro D hD
      have hD_pos : 0 < D := (le_max_left _ _).trans_lt hD
      have hD_gt : K * n / (2 * (1 - Real.sin a ^ 2)) < D := (le_max_right _ _).trans_lt hD
      have hfrac_lt : K * n / (2 * D) < 1 - Real.sin a ^ 2 := by
        rw [div_lt_iff₀ (by positivity)] at hD_gt
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hfrac_pos : 0 < K * n / (2 * D) := div_pos (mul_pos hK hn) (by positivity)
      have hsq_lt : Real.sin a ^ 2 * (K * n / (2 * D) + 1) < 1 := by
        have hsin_sq_le : Real.sin a ^ 2 ≤ 1 := by nlinarith
        have hmul_le : Real.sin a ^ 2 * (K * n / (2 * D)) ≤ 1 * (K * n / (2 * D)) :=
          mul_le_mul_of_nonneg_right hsin_sq_le hfrac_pos.le
        nlinarith
      have hden_pos : 0 < K * n / (2 * D) + 1 := by linarith
      have hsin_lt_div : Real.sin a < 1 / Real.sqrt (K * n / (2 * D) + 1) := by
        have hsq_div : Real.sin a ^ 2 < (1 / Real.sqrt (K * n / (2 * D) + 1)) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le, lt_div_iff₀ hden_pos]
          exact hsq_lt
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_div
      exact (Real.lt_arcsin_iff_sin_lt' haIco).mpr hsin_lt_div
  · exact Filter.Eventually.of_forall fun D ↦ (Real.arcsin_le_pi_div_two _).trans_lt hb

/-- For positive `K` and `n`, as both vertex degrees tend to `∞`, the sum of the two arcsine
terms in the refined resistance bound converges to `π`. -/
theorem tendsto_arcsin_refined_add {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        Real.arcsin (1 / Real.sqrt (K * n / (2 * p.1) + 1)) +
          Real.arcsin (1 / Real.sqrt (K * n / (2 * p.2) + 1)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds Real.pi) := by
  have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ Real.arcsin (1 / Real.sqrt (K * n / (2 * p.1) + 1)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds (Real.pi / 2)) :=
    (tendsto_arcsin_refined_single hK hn).comp Filter.tendsto_fst
  have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ Real.arcsin (1 / Real.sqrt (K * n / (2 * p.2) + 1)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds (Real.pi / 2)) :=
    (tendsto_arcsin_refined_single hK hn).comp Filter.tendsto_snd
  simpa [add_halves] using h1.add h2

/-- For positive `K` and `n`, as both vertex degrees tend to `∞`, the sum of the two refined
arcsine bounds converges to `π * √(n / K)`. -/
theorem tendsto_refinedArcsinBound_add {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ refinedArcsinBound K n p.1 + refinedArcsinBound K n p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (Real.pi * Real.sqrt (n / K))) := by
  have hmul := (tendsto_const_nhds (x := Real.sqrt (n / K))).mul
    (tendsto_arcsin_refined_add hK hn)
  have heq :
      (fun p : ℝ × ℝ ↦
        Real.sqrt (n / K) *
          (Real.arcsin (1 / Real.sqrt (K * n / (2 * p.1) + 1)) +
            Real.arcsin (1 / Real.sqrt (K * n / (2 * p.2) + 1)))) =
      fun p : ℝ × ℝ ↦ refinedArcsinBound K n p.1 + refinedArcsinBound K n p.2 := by
    ext p
    rw [refinedArcsinBound_def, refinedArcsinBound_def, mul_add]
  rw [heq, mul_comm] at hmul
  exact hmul

end Remarks

end Papers.arxiv_2405_11174
