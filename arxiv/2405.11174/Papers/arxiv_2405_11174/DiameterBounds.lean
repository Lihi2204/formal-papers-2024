module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_11174.BakryEmerySemigroup
public import Papers.arxiv_2405_11174.CombinatorialBound
public import Papers.arxiv_2405_11174.Errata

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Resistance Distance and Diameter Bounds (`arXiv:2405.11174`)

This module completes the formalization of Yi C. Huang and Ze Yang, *Refined Diameter Bounds under
Curvature Dimension Conditions* (`arXiv:2405.11174v1`), proving the Cauchy–Schwarz inequality
between `measureLaplacian` and `beGamma`, the main resistance-distance bound,
the infinite-dimensional $CD(K, \infty)$ resistance-distance bound (Remark 1.9), the repaired
combinatorial diameter bound (`\label{coro1.10}` with `0 < K`), and concrete joint non-vacuity
witnesses on nontrivial connected graphs.

## Main declarations

- **Cauchy–Schwarz inequality**:
  `Papers.arxiv_2405_11174.measureLaplacian_sq_le_two_mul_normDeg_mul_beGamma`.
- **Main theorem**:
  `Papers.arxiv_2405_11174.resistanceDist_le_refinedArcsinBound`,
  `Papers.arxiv_2405_11174.resistanceDiam_le_refinedArcsinBound`.
- **Remark 1.9 ($CD(K, \infty)$)**:
  `Papers.arxiv_2405_11174.resistanceDist_le_of_satisfiesCDInfty`.
- **Repaired Corollary 1.10**:
  `Papers.arxiv_2405_11174.combDist_le_refined_diam`,
  `Papers.arxiv_2405_11174.combEDiam_le_refined_diam`,
  `Papers.arxiv_2405_11174.ediam_ne_top_of_satisfiesCD`,
  `Papers.arxiv_2405_11174.combDiam_le_refined_diam`.
- **Joint intended-domain witnesses**:
  `Papers.arxiv_2405_11174.fin2TopWeight_satisfiesCD_one_two`,
  `Papers.arxiv_2405_11174.fin2TopWeight_joint_witness_coro1_10`,
  `Papers.arxiv_2405_11174.fin3TopWeight`,
  `Papers.arxiv_2405_11174.fin3UnitMeasure`,
  `Papers.arxiv_2405_11174.fin3TopWeight_joint_witness_them1_8`.

## Source correspondence

- `main.tex` (`arXiv:2405.11174v1`):
  - Theorem 1.8 (`\label{them 1.8}`, `\eqref{e:main}`, lines 158–164; proof lines 192–236):
    `Papers.arxiv_2405_11174.resistanceDist_le_refinedArcsinBound` (generalizing the paper
    statement by omitting the unused `HasBoundedNormDeg` and `LocallyFinite` assumptions).
  - Remark 1.9 (lines 166–169):
    `Papers.arxiv_2405_11174.resistanceDist_le_of_satisfiesCDInfty`.
  - Corollary 1.10 (`\label{coro1.10}`, lines 175–181; proof lines 237–246):
    `Papers.arxiv_2405_11174.combEDiam_le_refined_diam` and
    `Papers.arxiv_2405_11174.combDiam_le_refined_diam` (with the missing `0 < K` hypothesis
    supplied).

## Formalization Notes

- `main.tex` (`\label{coro1.10}`, lines 175–181): omits `0 < K`.
  With `0 < K` restored, the diameter bound holds without requiring an extra finiteness hypothesis,
  as `(supportGraph w hw).ediam ≠ ⊤` follows automatically from Theorem 1.8 and Lemma 1.7.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2405_11174

open WeightedGraph

/-! ### Cauchy–Schwarz Inequality Between $\Delta f$ and $\Gamma f$ -/

section CauchySchwarz

variable {V : Type*}

/-- Pointwise Cauchy–Schwarz inequality relating the graph Laplacian and Bakry–Émery gradient:
$(\Delta f(x))^2 \le 2\,\mathrm{Deg}(x)\,\Gamma f(x)$ whenever $f$ has finite $\Gamma$-energy at
$x$ and $0 < m(x)$. -/
theorem measureLaplacian_sq_le_two_mul_normDeg_mul_beGamma {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : ∀ x, 0 < m x) {f : V → ℝ} (hf : HasFiniteGamma w f) (x : V) :
    (measureLaplacian w m f x) ^ 2 ≤ 2 * normDeg w m x * beGamma w m f x := by
  have hmx : 0 < m x := hm x
  have hsum_diff : Summable (fun y ↦ w x y * (f y - f x)) := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
      (((hf x).add (hw.summable x)).mul_left (1 / 2))
    rw [abs_mul, abs_of_nonneg (hw.nonneg x y)]
    have hcs : |f y - f x| ≤ (1 / 2 : ℝ) * ((f y - f x) ^ 2 + 1) := by
      rw [← sq_abs (f y - f x)]
      nlinarith [sq_nonneg (|f y - f x| - 1)]
    calc w x y * |f y - f x|
        ≤ w x y * ((1 / 2 : ℝ) * ((f y - f x) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hcs (hw.nonneg x y)
      _ = (1 / 2 : ℝ) * (w x y * (f y - f x) ^ 2 + w x y) := by ring
  rcases (weightedDegree_nonneg hw x).eq_or_lt with hdeg0 | hdeg_pos
  · have hwy0 : ∀ y : V, w x y = 0 := fun y ↦ by
      have hle := (hw.summable x).le_tsum y fun z _ ↦ hw.nonneg x z
      rw [← weightedDegree_def, ← hdeg0] at hle
      exact le_antisymm hle (hw.nonneg x y)
    have hΔ0 : measureLaplacian w m f x = 0 := by
      rw [measureLaplacian_def]
      simp [hwy0]
    have hD0 : normDeg w m x = 0 := by
      rw [normDeg_def, ← hdeg0, zero_div]
    rw [hΔ0, hD0]
    norm_num
  · let A : ℝ := ∑' y, w x y * (f y - f x)
    let D : ℝ := weightedDegree w x
    let t : ℝ := A / D
    have hDpos : 0 < D := hdeg_pos
    have hquad_nn : 0 ≤ ∑' y, w x y * (f y - f x - t) ^ 2 :=
      tsum_nonneg fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _)
    have h_lin_sum : Summable (fun y ↦ 2 * t * (w x y * (f y - f x))) := hsum_diff.mul_left _
    have h_const_sum : Summable (fun y ↦ t ^ 2 * w x y) := (hw.summable x).mul_left _
    have hexpand : ∑' y, w x y * (f y - f x - t) ^ 2 =
        (∑' y, w x y * (f y - f x) ^ 2) - 2 * t * A + t ^ 2 * D := by
      have h1 : (fun y ↦ w x y * (f y - f x - t) ^ 2) =
          fun y ↦ (w x y * (f y - f x) ^ 2 - 2 * t * (w x y * (f y - f x))) + t ^ 2 * w x y :=
        funext fun y ↦ by ring
      rw [h1, ((hf x).sub h_lin_sum).tsum_add h_const_sum, (hf x).tsum_sub h_lin_sum,
        tsum_mul_left, tsum_mul_left]
      dsimp only [A, D]
      rw [weightedDegree_def]
    have hquad_simp : (∑' y, w x y * (f y - f x) ^ 2) - A ^ 2 / D =
        ∑' y, w x y * (f y - f x - t) ^ 2 := by
      rw [hexpand]
      dsimp only [t]
      field_simp [hDpos.ne']
      ring
    have hA_le : A ^ 2 ≤ D * ∑' y, w x y * (f y - f x) ^ 2 := by
      rw [← div_le_iff₀' hDpos]
      linarith [hquad_nn, hquad_simp]
    have hmx_ne : m x ≠ 0 := hmx.ne'
    have hΔeq : (measureLaplacian w m f x) ^ 2 = A ^ 2 / (m x) ^ 2 := by
      rw [measureLaplacian_def]
      dsimp only [A]
      field_simp [hmx_ne]
    have hrhs_eq : 2 * normDeg w m x * beGamma w m f x =
        (D * ∑' y, w x y * (f y - f x) ^ 2) / (m x) ^ 2 := by
      rw [normDeg_def, beGamma_eq_tsum]
      dsimp only [D]
      field_simp [hmx_ne]
    rw [hΔeq, hrhs_eq]
    exact div_le_div_of_nonneg_right hA_le (sq_nonneg (m x))

end CauchySchwarz

/-! ### Resistance Distance Bound (`\label{them 1.8}` and Remark 1.9) -/

section ResistanceBounds

variable {V : Type*}

private lemma hasDerivAt_heatSemigroup_finsupp {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (φ : V →₀ ℝ) (z : V) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ heatSemigroup hw hm s φ z)
      (measureLaplacian w m (heatSemigroup hw hm τ φ) z) τ := by
  classical
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let uφ : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) φ
  let ez : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single z 1)
  let ψz : H := (m z)⁻¹ • ez
  have hψz_inner : ∀ g : H, ⟪ψz, g⟫_ℝ = g z := fun g ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      SimpleGraph.inner_weightedL2_finsupp_eq_sum, Finsupp.support_single z one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, sqrtMeasure_sq hm z]
    have hmz : m z ≠ 0 := (hm.pos z).ne'
    field_simp [hmz]
  have hda := (hasDerivAt_const τ ψz).inner ℝ (hasDerivAt_heatL2Semigroup_realOperator hw hm hτ uφ)
  have hev : (fun s ↦ ⟪ψz, S.realOperator s uφ⟫_ℝ) =ᶠ[𝓝 τ]
      fun s ↦ heatSemigroup hw hm s φ z := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < τ)] with s hs
    have hs_pos : 0 < s := hs
    rw [hψz_inner, ← heatSemigroup_eq_heatL2Semigroup hw hm hs_pos.le uφ z]
    exact congrArg (fun g ↦ heatSemigroup hw hm s g z)
      (funext fun y ↦ SimpleGraph.finsuppToWeightedL2_apply _ _ φ y)
  have hder_eq :
      ⟪ψz, -(L ⟨S.realOperator τ uφ,
          heatL2Semigroup_realOperator_mem_domain hw hm hτ uφ⟩)⟫_ℝ +
        ⟪(0 : H), S.realOperator τ uφ⟫_ℝ =
      measureLaplacian w m (heatSemigroup hw hm τ φ) z := by
    rw [inner_zero_left, add_zero, inner_neg_right, hψz_inner, friedrichsNegLaplacian_apply hw hm
      ⟨S.realOperator τ uφ, heatL2Semigroup_realOperator_mem_domain hw hm hτ uφ⟩ z]
    have hPτ : (S.realOperator τ uφ : V → ℝ) = heatSemigroup hw hm τ φ := funext fun y ↦ by
      rw [← heatSemigroup_eq_heatL2Semigroup hw hm hτ.le uφ y]
      exact congrArg (fun g ↦ heatSemigroup hw hm τ g y)
        (funext fun y' ↦ SimpleGraph.finsuppToWeightedL2_apply _ _ φ y')
    rw [hPτ, neg_neg]
  have hda' := (hda.congr_of_eventuallyEq hev.symm).congr_deriv hder_eq
  exact hda'

private lemma continuousOn_laplacian_heatSemigroup_finsupp {w : V → V → ℝ}
    (hw : IsGraphWeight w) {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (φ : V →₀ ℝ) (z : V)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun τ ↦ measureLaplacian w m (heatSemigroup hw hm τ φ) z) (Set.Icc t₀ T) := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let uφ : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) φ
  let w₀ : H := L ⟨S.realOperator t₀ uφ, heatL2Semigroup_realOperator_mem_domain hw hm ht₀ uφ⟩
  have hcont_S : ContinuousOn (fun τ ↦ -(S.realOperator (τ - t₀) w₀ z)) (Set.Icc t₀ T) := by
    have h1 : Continuous (fun τ : ℝ ↦ S.realOperator (τ - t₀) w₀) :=
      (S.continuous_realOperator_apply w₀).comp (continuous_id.sub continuous_const)
    exact ((continuous_weightedL2_eval hm z).comp h1).neg.continuousOn
  refine hcont_S.congr fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := ht₀.trans_le hτ.1
  have hshift := heatL2Semigroup_friedrichsNegLaplacian_shift hw hm ht₀ hτ.1 uφ
  have hΔ_eq := friedrichsNegLaplacian_apply hw hm
    ⟨S.realOperator τ uφ, heatL2Semigroup_realOperator_mem_domain hw hm hτ_pos uφ⟩ z
  have hPτ : (S.realOperator τ uφ : V → ℝ) = heatSemigroup hw hm τ φ := funext fun y ↦ by
    rw [← heatSemigroup_eq_heatL2Semigroup hw hm hτ_pos.le uφ y]
    exact congrArg (fun g ↦ heatSemigroup hw hm τ g y)
      (funext fun y' ↦ SimpleGraph.finsuppToWeightedL2_apply _ _ φ y')
  have hL_eval : (L ⟨S.realOperator τ uφ,
      heatL2Semigroup_realOperator_mem_domain hw hm hτ_pos uφ⟩) z = S.realOperator (τ - t₀) w₀ z :=
    congrArg (fun v : H ↦ v z) hshift
  rw [hPτ] at hΔ_eq
  linarith

private lemma abs_heatSemigroup_sub_heatSemigroup_le_integral {w : V → V → ℝ}
    (hw : IsGraphWeight w) {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (φ : V →₀ ℝ) (z : V)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    |heatSemigroup hw hm T φ z - heatSemigroup hw hm t₀ φ z| ≤
      ∫ τ in t₀..T, |measureLaplacian w m (heatSemigroup hw hm τ φ) z| := by
  have hderiv : ∀ τ ∈ Set.Icc t₀ T,
      HasDerivAt (fun s ↦ heatSemigroup hw hm s φ z)
        (measureLaplacian w m (heatSemigroup hw hm τ φ) z) τ := fun τ hτ ↦
    hasDerivAt_heatSemigroup_finsupp hw hm φ z (ht₀.trans_le hτ.1)
  have hcont := continuousOn_laplacian_heatSemigroup_finsupp hw hm φ z ht₀ (T := T)
  have hint : IntervalIntegrable (fun τ ↦ measureLaplacian w m (heatSemigroup hw hm τ φ) z)
      volume t₀ T :=
    (hcont.mono (Set.uIcc_of_le hT ▸ Set.Subset.rfl)).intervalIntegrable
  have hderiv' : ∀ τ ∈ Set.uIcc t₀ T,
      HasDerivAt (fun s ↦ heatSemigroup hw hm s φ z)
        (measureLaplacian w m (heatSemigroup hw hm τ φ) z) τ := by
    rw [Set.uIcc_of_le hT]
    exact hderiv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint
  rw [← hftc, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm
      (f := fun τ ↦ measureLaplacian w m (heatSemigroup hw hm τ φ) z) hT

private lemma continuousOn_heatSemigroup_beGamma_finsupp {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (φ : V →₀ ℝ) (z : V) {t₀ T : ℝ}
    (ht₀ : 0 ≤ t₀) :
    ContinuousOn (fun τ ↦ heatSemigroup hw hm τ (beGamma w m φ) z) (Set.Icc t₀ T) := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  have hmem_L2 : Summable (fun y ↦ (sqrtMeasure m y) ^ 2 * (beGamma w m φ y) ^ 2) := by
    let uφ : H := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) φ
    have huφ_dom : uφ ∈ (friedrichsNegLaplacian hw hm).domain :=
      finsupp_mem_friedrichsNegLaplacian_domain hw hm φ
    have hsumm_b := summable_measure_mul_beGammaBilin_sq hw hm ⟨uφ, huφ_dom⟩ ⟨uφ, huφ_dom⟩
    refine hsumm_b.congr fun y ↦ ?_
    change (sqrtMeasure m y) ^ 2 * (beGammaBilin w m (uφ : H) (uφ : H) y) ^ 2 = _
    have huφ_apply : (uφ : V → ℝ) = (φ : V → ℝ) :=
      funext fun y' ↦ SimpleGraph.finsuppToWeightedL2_apply _ _ φ y'
    rw [huφ_apply, ← beGamma_def]
  let gL2 : H := SimpleGraph.weightedL2OfFun (sqrtMeasure m) (sqrtMeasure_pos hm)
    (beGamma w m φ) hmem_L2
  have h1 : ContinuousOn (fun τ ↦ S.realOperator τ gL2 z) (Set.Icc t₀ T) :=
    ((continuous_weightedL2_eval hm z).comp (S.continuous_realOperator_apply gL2)).continuousOn
  refine h1.congr fun τ hτ ↦ ?_
  have hτ_nn : 0 ≤ τ := ht₀.trans hτ.1
  have h_eq := heatSemigroup_eq_heatL2Semigroup hw hm hτ_nn gL2 z
  dsimp only [S]
  rw [← h_eq]
  exact (congrArg (fun g' ↦ heatSemigroup hw hm τ g' z)
    (funext fun y ↦ SimpleGraph.weightedL2OfFun_apply _ _ _ _ y)).symm

private lemma abs_heatSemigroup_sub_le_integral_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m)
    {g : V → ℝ} {M : ℝ} (hg : ∀ y, |g y| ≤ M) (hgΓ : HasGammaLe w m g 1)
    {K α : ℝ} (hα : 0 ≤ α) (z : V) (hz_deg : 0 < normDeg w m z)
    (hsem : ∀ (k : ℕ → V →₀ ℝ), ∀ (Ck CΓk : ℝ),
      (∀ n' y, |k n' y| ≤ Ck) → (∀ n' y, |beGamma w m (k n') y| ≤ CΓk) →
      ∀ n' (τ : ℝ), 0 ≤ τ →
        beGamma w m (heatSemigroup hw hm τ (k n')) z ≤
          Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (k n')) z -
            2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) *
              (measureLaplacian w m (heatSemigroup hw hm τ (k n')) z) ^ 2)
    {T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc 0 T))
    (hψ_eq : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (Real.exp (-2 * K * τ) /
        (1 / (2 * normDeg w m z) +
          2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))) ≤ ψ τ) :
    |heatSemigroup hw hm T g z - g z| ≤ ∫ τ in (0 : ℝ)..T, ψ τ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg z)
  obtain ⟨η, hη01, _, hη_lim, hη_gam⟩ := hcomp
  let φ : ℕ → V →₀ ℝ := fun k ↦ finsuppMulFun (η k) g
  have hφ_bdd : ∀ k y, |φ k y| ≤ M := fun k y ↦ by
    simp only [φ, finsuppMulFun_apply, abs_mul, abs_of_nonneg (hη01 k y).1]
    calc η k y * |g y| ≤ 1 * M := mul_le_mul (hη01 k y).2 (hg y) (abs_nonneg _) zero_le_one
      _ = M := one_mul _
  have hφ_pt : ∀ y, Tendsto (fun k ↦ (φ k : V → ℝ) y) atTop (nhds (g y)) := fun y ↦ by
    simpa [φ] using (hη_lim y).mul_const (g y)
  have hΓφ_bdd : ∀ k y, |beGamma w m (φ k) y| ≤ 2 * 1 + 2 * M ^ 2 := fun k y ↦ by
    rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le _)]
    have hpt_le : ∀ u, w y u * ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2 ≤
        2 * (w y u * (g u - g y) ^ 2) + 2 * M ^ 2 * (w y u * (η k u - η k y) ^ 2) := fun u ↦ by
      have hid : (φ k : V → ℝ) u - (φ k : V → ℝ) y =
          η k u * (g u - g y) + (η k u - η k y) * g y := by
        simp only [φ, finsuppMulFun_apply]; ring
      have hsq : ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2 ≤
          2 * (g u - g y) ^ 2 + 2 * M ^ 2 * (η k u - η k y) ^ 2 := by
        have h1 : (η k u * (g u - g y)) ^ 2 ≤ (g u - g y) ^ 2 := by
          have hsq1 : (η k u) ^ 2 ≤ 1 := by
            have h0 := (hη01 k u).1; have hle := (hη01 k u).2; nlinarith
          calc (η k u * (g u - g y)) ^ 2 = (η k u) ^ 2 * (g u - g y) ^ 2 := by ring
            _ ≤ 1 * (g u - g y) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
            _ = (g u - g y) ^ 2 := one_mul _
        have h2 : ((η k u - η k y) * g y) ^ 2 ≤ M ^ 2 * (η k u - η k y) ^ 2 := by
          have hgy : (g y) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (g y)]
            exact sq_le_sq' (by linarith [abs_nonneg (g y), hg y]) (hg y)
          calc ((η k u - η k y) * g y) ^ 2 = (g y) ^ 2 * (η k u - η k y) ^ 2 := by ring
            _ ≤ M ^ 2 * (η k u - η k y) ^ 2 := mul_le_mul_of_nonneg_right hgy (sq_nonneg _)
        rw [hid]
        nlinarith [sq_nonneg (η k u * (g u - g y) - (η k u - η k y) * g y)]
      calc w y u * ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2
          ≤ w y u * (2 * (g u - g y) ^ 2 + 2 * M ^ 2 * (η k u - η k y) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hw.nonneg y u)
        _ = 2 * (w y u * (g u - g y) ^ 2) + 2 * M ^ 2 * (w y u * (η k u - η k y) ^ 2) := by ring
    have hs1 := hgΓ.1 y
    have hs2 := HasFiniteGamma.of_bdd hw (C := 1) (fun u ↦ by
      rw [abs_of_nonneg (hη01 k u).1]; exact (hη01 k u).2) y
    have hs_φ := HasFiniteGamma.of_bdd hw (hφ_bdd k) y
    have hsum_le : ∑' u, w y u * ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2 ≤
        2 * ∑' u, w y u * (g u - g y) ^ 2 + 2 * M ^ 2 * ∑' u, w y u * (η k u - η k y) ^ 2 := by
      have h1 := hs_φ.tsum_le_tsum hpt_le ((hs1.mul_left 2).add (hs2.mul_left (2 * M ^ 2)))
      rwa [(hs1.mul_left 2).tsum_add (hs2.mul_left (2 * M ^ 2)), tsum_mul_left,
        tsum_mul_left] at h1
    have hgam_le :
        beGamma w m (φ k) y ≤ 2 * beGamma w m g y + 2 * M ^ 2 * beGamma w m (η k) y := by
      rw [beGamma_eq_tsum, beGamma_eq_tsum, beGamma_eq_tsum]
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (inv_nonneg.mpr (hm.pos y).le))
      linarith
    have hη_le1 : beGamma w m (η k) y ≤ 1 := by
      have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (hη_gam k y).trans (div_le_one_of_le₀ hden (by positivity))
    calc beGamma w m (φ k) y ≤ 2 * beGamma w m g y + 2 * M ^ 2 * beGamma w m (η k) y := hgam_le
      _ ≤ 2 * 1 + 2 * M ^ 2 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hgΓ.2 y) zero_le_two)
            (mul_le_mul_of_nonneg_left hη_le1 (by positivity))
      _ = 2 * 1 + 2 * M ^ 2 := by ring
  let BΓ : ℝ := 2 * 1 + 2 * M ^ 2
  have hBΓ_pos : 0 < BΓ := by positivity
  have hden_pos : ∀ τ : ℝ, 0 ≤ τ →
      0 < 1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) := by
    intro τ hτ
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s) :=
      intervalIntegral.integral_nonneg hτ fun s _ ↦ (Real.exp_pos _).le
    have h1 : 0 < 1 / (2 * normDeg w m z) := by positivity
    have h2 : 0 ≤ 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) :=
      mul_nonneg (mul_nonneg zero_le_two hα) hint_nn
    linarith
  have h_sub_le_int : ∀ {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀_le : t₀ ≤ T),
      |heatSemigroup hw hm T g z - heatSemigroup hw hm t₀ g z| ≤ ∫ τ in t₀..T, ψ τ := by
    intro t₀ ht₀ ht₀_le
    have hPt_tend : ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun k ↦ heatSemigroup hw hm t (φ k) z) atTop
          (nhds (heatSemigroup hw hm t g z)) := fun t ht ↦ by
      simp_rw [heatSemigroup_def]
      refine tendsto_tsum_of_dominated ((summable_heatKernel hw hm ht z).mul_right M)
        (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
      · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht z y)]
        exact mul_le_mul_of_nonneg_left (hφ_bdd k y) (heatKernel_nonneg hw hm ht z y)
      · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht z y)]
        exact mul_le_mul_of_nonneg_left (hg y) (heatKernel_nonneg hw hm ht z y)
      · exact (hφ_pt y).const_mul _
    have hPt_sub_tend : Tendsto
        (fun k ↦ |heatSemigroup hw hm T (φ k) z - heatSemigroup hw hm t₀ (φ k) z|) atTop
        (nhds |heatSemigroup hw hm T g z - heatSemigroup hw hm t₀ g z|) :=
      ((hPt_tend T hT.le).sub (hPt_tend t₀ ht₀.le)).abs
    let boundFun : ℕ → ℝ → ℝ := fun k τ ↦
      Real.sqrt (Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (φ k)) z /
        (1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))))
    have h_cs_sem : ∀ k (τ : ℝ), 0 ≤ τ →
        |measureLaplacian w m (heatSemigroup hw hm τ (φ k)) z| ≤ boundFun k τ := fun k τ hτ ↦ by
      have hΔ_sq := measureLaplacian_sq_le_two_mul_normDeg_mul_beGamma hw hm.pos
        (HasFiniteGamma.of_bdd hw (fun y ↦ abs_heatSemigroup_le hw hm hτ hM (hφ_bdd k) y)) z
      have hcd := hsem φ M BΓ hφ_bdd hΓφ_bdd k τ hτ
      have hdiv : (1 / (2 * normDeg w m z)) *
            (measureLaplacian w m (heatSemigroup hw hm τ (φ k)) z) ^ 2 ≤
          beGamma w m (heatSemigroup hw hm τ (φ k)) z := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith
      have hcomb : (1 / (2 * normDeg w m z) +
            2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))) *
            (measureLaplacian w m (heatSemigroup hw hm τ (φ k)) z) ^ 2 ≤
          Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (φ k)) z := by
        linarith
      have hsq : (measureLaplacian w m (heatSemigroup hw hm τ (φ k)) z) ^ 2 ≤
          Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (φ k)) z /
            (1 / (2 * normDeg w m z) +
              2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))) :=
        (le_div_iff₀' (hden_pos τ hτ)).mpr hcomb
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have h_boundFun_cont : ∀ k, ContinuousOn (boundFun k) (Set.Icc t₀ T) := fun k ↦ by
      have hnum : ContinuousOn
          (fun τ ↦ Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (φ k)) z)
          (Set.Icc t₀ T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (continuousOn_heatSemigroup_beGamma_finsupp hw hm (φ k) z ht₀.le)
      have hint_cont : ContinuousOn (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))
          (Set.Icc t₀ T) := by
        have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * K * s)) volume 0 T :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
        have hcont := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
        rw [Set.uIcc_of_le hT.le] at hcont
        exact hcont.mono (Set.Icc_subset_Icc_left ht₀.le)
      have hden : ContinuousOn (fun τ ↦
          1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))
          (Set.Icc t₀ T) :=
        continuousOn_const.add (hint_cont.const_mul (2 * α))
      have hne : ∀ τ ∈ Set.Icc t₀ T,
          1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) ≠ 0 :=
        fun τ hτ ↦ (hden_pos τ (ht₀.le.trans hτ.1)).ne'
      exact (hnum.div hden hne).sqrt
    have h_int_k : ∀ k, |heatSemigroup hw hm T (φ k) z - heatSemigroup hw hm t₀ (φ k) z| ≤
        ∫ τ in t₀..T, boundFun k τ := fun k ↦ by
      refine (abs_heatSemigroup_sub_heatSemigroup_le_integral hw hm (φ k) z ht₀ ht₀_le).trans ?_
      have hcont_k : ContinuousOn (fun τ ↦ |measureLaplacian w m (heatSemigroup hw hm τ (φ k)) z|)
          (Set.Icc t₀ T) :=
        (continuousOn_laplacian_heatSemigroup_finsupp hw hm (φ k) z ht₀).abs
      refine intervalIntegral.integral_mono_on ht₀_le
        ((hcont_k.mono (Set.uIcc_of_le ht₀_le ▸ Set.Subset.rfl)).intervalIntegrable)
        (((h_boundFun_cont k).mono (Set.uIcc_of_le ht₀_le ▸ Set.Subset.rfl)).intervalIntegrable) ?_
      intro τ hτ
      exact h_cs_sem k τ (ht₀.le.trans hτ.1)
    let domFun : ℝ → ℝ := fun τ ↦
      Real.sqrt (Real.exp (-2 * K * τ) * BΓ /
        (1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))))
    have hdom_cont : ContinuousOn domFun (Set.Icc t₀ T) := by
      have hnum : ContinuousOn (fun τ : ℝ ↦ Real.exp (-2 * K * τ) * BΓ) (Set.Icc t₀ T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const BΓ).continuousOn
      have hint_cont : ContinuousOn (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))
          (Set.Icc t₀ T) := by
        have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * K * s)) volume 0 T :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
        have hcont := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
        rw [Set.uIcc_of_le hT.le] at hcont
        exact hcont.mono (Set.Icc_subset_Icc_left ht₀.le)
      have hden : ContinuousOn (fun τ ↦
          1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))
          (Set.Icc t₀ T) :=
        continuousOn_const.add (hint_cont.const_mul (2 * α))
      have hne : ∀ τ ∈ Set.Icc t₀ T,
          1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) ≠ 0 :=
        fun τ hτ ↦ (hden_pos τ (ht₀.le.trans hτ.1)).ne'
      exact (hnum.div hden hne).sqrt
    have h_dom_int : IntegrableOn domFun (Set.Ioc t₀ T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le).mp
        ((hdom_cont.mono (Set.uIcc_of_le ht₀_le ▸ Set.Subset.rfl)).intervalIntegrable)
    have h_boundFun_le_dom : ∀ k, ∀ τ ∈ Set.Icc t₀ T, boundFun k τ ≤ domFun τ := fun k τ hτ ↦ by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (hden_pos τ (ht₀.le.trans hτ.1)).le)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (le_abs_self _).trans
        (abs_heatSemigroup_le hw hm (ht₀.le.trans hτ.1) hBΓ_pos.le (hΓφ_bdd k) z)
    have h_boundFun_tend_ub : ∀ τ ∈ Set.Icc t₀ T,
        Filter.Tendsto (fun k ↦ boundFun k τ) atTop
          (nhds (Real.sqrt (Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m g) z /
            (1 / (2 * normDeg w m z) +
              2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))))) := fun τ hτ ↦ by
      have hτ_nn : 0 ≤ τ := ht₀.le.trans hτ.1
      have hΓφ_pt : ∀ y, Tendsto (fun k ↦ beGamma w m (φ k) y) atTop (nhds (beGamma w m g y)) :=
          fun y ↦ by
        simp_rw [beGamma_eq_tsum]
        refine tendsto_const_nhds.mul ?_
        have hdom_sum : Summable (fun u ↦ 2 * (w y u * (g u - g y) ^ 2) + 2 * M ^ 2 * w y u) :=
          ((hgΓ.1 y).mul_left 2).add ((hw.summable y).mul_left (2 * M ^ 2))
        refine tendsto_tsum_of_dominated hdom_sum (fun k u ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_)
        · rw [abs_of_nonneg (mul_nonneg (hw.nonneg y u) (sq_nonneg _))]
          have hid : (φ k : V → ℝ) u - (φ k : V → ℝ) y =
              η k u * (g u - g y) + (η k u - η k y) * g y := by
            simp only [φ, finsuppMulFun_apply]; ring
          have hsq : ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2 ≤
              2 * (g u - g y) ^ 2 + 2 * M ^ 2 := by
            have h1 : (η k u * (g u - g y)) ^ 2 ≤ (g u - g y) ^ 2 := by
              have hsq1 : (η k u) ^ 2 ≤ 1 := by
                have h0 := (hη01 k u).1; have hle := (hη01 k u).2; nlinarith
              calc (η k u * (g u - g y)) ^ 2 = (η k u) ^ 2 * (g u - g y) ^ 2 := by ring
                _ ≤ 1 * (g u - g y) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
                _ = (g u - g y) ^ 2 := one_mul _
            have h2 : ((η k u - η k y) * g y) ^ 2 ≤ M ^ 2 := by
              have hsq_η : (η k u - η k y) ^ 2 ≤ 1 := by
                have hz0 := (hη01 k u).1; have hz1 := (hη01 k u).2
                have hy0 := (hη01 k y).1; have hy1 := (hη01 k y).2
                nlinarith
              have hgy : (g y) ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs (g y)]
                exact sq_le_sq' (by linarith [abs_nonneg (g y), hg y]) (hg y)
              calc ((η k u - η k y) * g y) ^ 2 = (g y) ^ 2 * (η k u - η k y) ^ 2 := by ring
                _ ≤ M ^ 2 * 1 := mul_le_mul hgy hsq_η (sq_nonneg _) (sq_nonneg M)
                _ = M ^ 2 := mul_one _
            rw [hid]
            nlinarith [sq_nonneg (η k u * (g u - g y) - (η k u - η k y) * g y)]
          calc w y u * ((φ k : V → ℝ) u - (φ k : V → ℝ) y) ^ 2
              ≤ w y u * (2 * (g u - g y) ^ 2 + 2 * M ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (hw.nonneg y u)
            _ = 2 * (w y u * (g u - g y) ^ 2) + 2 * M ^ 2 * w y u := by ring
        · rw [abs_of_nonneg (mul_nonneg (hw.nonneg y u) (sq_nonneg _))]
          have h0 : 0 ≤ 2 * M ^ 2 * w y u := mul_nonneg (by positivity) (hw.nonneg y u)
          linarith [mul_nonneg (hw.nonneg y u) (sq_nonneg (g u - g y))]
        · exact ((hφ_pt u).sub (hφ_pt y)).pow 2 |>.const_mul (w y u)
      have hPtΓ_tend : Tendsto (fun k ↦ heatSemigroup hw hm τ (beGamma w m (φ k)) z) atTop
          (nhds (heatSemigroup hw hm τ (beGamma w m g) z)) := by
        simp_rw [heatSemigroup_def]
        refine tendsto_tsum_of_dominated ((summable_heatKernel hw hm hτ_nn z).mul_right BΓ)
          (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
        · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm hτ_nn z y)]
          exact mul_le_mul_of_nonneg_left (hΓφ_bdd k y) (heatKernel_nonneg hw hm hτ_nn z y)
        · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm hτ_nn z y)]
          refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg hw hm hτ_nn z y)
          rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le g)]
          exact (hgΓ.2 y).trans (by dsimp only [BΓ]; nlinarith [sq_nonneg M])
        · exact (hΓφ_pt y).const_mul _
      exact ((hPtΓ_tend.const_mul _).div_const _).sqrt
    let limFun : ℝ → ℝ := fun τ ↦
      Real.sqrt (Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m g) z /
        (1 / (2 * normDeg w m z) + 2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s))))
    have h_boundFun_aesm : ∀ k,
        AEStronglyMeasurable (boundFun k) (volume.restrict (Set.Ioc t₀ T)) := fun k ↦
      ((h_boundFun_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_int_tend : Tendsto (fun k ↦ ∫ τ in t₀..T, boundFun k τ) atTop
        (nhds (∫ τ in t₀..T, limFun τ)) := by
      simp_rw [intervalIntegral.integral_of_le ht₀_le]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence domFun h_boundFun_aesm
        h_dom_int ?_ ?_
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact h_boundFun_le_dom k τ (Set.Ioc_subset_Icc_self hτ)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact h_boundFun_tend_ub τ (Set.Ioc_subset_Icc_self hτ)
    have h_limFun_aesm : AEStronglyMeasurable limFun (volume.restrict (Set.Ioc t₀ T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop h_boundFun_aesm
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            exact h_boundFun_tend_ub τ (Set.Ioc_subset_Icc_self hτ))
    have h_limFun_int : IntervalIntegrable limFun volume t₀ T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le]
      refine h_dom_int.mono' h_limFun_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_nn : 0 ≤ τ := ht₀.le.trans (Set.Ioc_subset_Icc_self hτ).1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (hden_pos τ hτ_nn).le)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hPt_g : heatSemigroup hw hm τ (beGamma w m g) z ≤ 1 := by
        have h1 := abs_heatSemigroup_le hw hm hτ_nn zero_le_one (fun y ↦ by
          rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le g)]
          exact hgΓ.2 y) z
        exact (le_abs_self _).trans h1
      exact hPt_g.trans (by dsimp only [BΓ]; linarith [sq_nonneg M])
    have h_lim_le_psi' : ∀ τ ∈ Set.Icc t₀ T, limFun τ ≤ ψ τ := fun τ hτ ↦ by
      have hτ_nn : 0 ≤ τ := ht₀.le.trans hτ.1
      have hτ_le : τ ≤ T := hτ.2
      have hPt_g : heatSemigroup hw hm τ (beGamma w m g) z ≤ 1 := by
        have h1 := abs_heatSemigroup_le hw hm hτ_nn zero_le_one (fun y ↦ by
          rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le g)]
          exact hgΓ.2 y) z
        exact (le_abs_self _).trans h1
      have h1 : limFun τ ≤
          Real.sqrt (Real.exp (-2 * K * τ) /
            (1 / (2 * normDeg w m z) +
              2 * α * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (hden_pos τ hτ_nn).le)
        calc Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m g) z
            ≤ Real.exp (-2 * K * τ) * 1 := mul_le_mul_of_nonneg_left hPt_g (Real.exp_pos _).le
          _ = Real.exp (-2 * K * τ) := mul_one _
      exact h1.trans (hψ_eq τ ⟨hτ_nn, hτ_le⟩)
    have h_lim_le : |heatSemigroup hw hm T g z - heatSemigroup hw hm t₀ g z| ≤
        ∫ τ in t₀..T, limFun τ :=
      le_of_tendsto_of_tendsto hPt_sub_tend h_int_tend (Eventually.of_forall h_int_k)
    have h_psi_int : IntervalIntegrable ψ volume t₀ T :=
      ((hψ_cont.mono (Set.Icc_subset_Icc_left ht₀.le)).mono
        (Set.uIcc_of_le ht₀_le ▸ Set.Subset.rfl)).intervalIntegrable
    exact h_lim_le.trans (intervalIntegral.integral_mono_on ht₀_le h_limFun_int h_psi_int
      h_lim_le_psi')
  have h_psi_int_0T : ∀ {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀_le : t₀ ≤ T),
      ∫ τ in t₀..T, ψ τ ≤ ∫ τ in (0 : ℝ)..T, ψ τ := fun {t₀} ht₀ ht₀_le ↦ by
    have h_split : (∫ τ in (0 : ℝ)..t₀, ψ τ) + (∫ τ in t₀..T, ψ τ) = ∫ τ in (0 : ℝ)..T, ψ τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hψ_cont.mono (Set.uIcc_of_le ht₀.le ▸ Set.Icc_subset_Icc_right ht₀_le))
          |>.intervalIntegrable)
        ((hψ_cont.mono (Set.uIcc_of_le ht₀_le ▸ Set.Icc_subset_Icc_left ht₀.le)).intervalIntegrable)
    have h0_nn : 0 ≤ ∫ τ in (0 : ℝ)..t₀, ψ τ := by
      refine intervalIntegral.integral_nonneg ht₀.le fun τ hτ ↦ ?_
      exact (Real.sqrt_nonneg _).trans (hψ_eq τ ⟨hτ.1, hτ.2.trans ht₀_le⟩)
    linarith
  have htend0 := tendsto_heatSemigroup_of_bdd hw hm hg z
  have hlim : Tendsto (fun t₀ : ℝ ↦ |heatSemigroup hw hm T g z - heatSemigroup hw hm t₀ g z|)
      (nhdsWithin 0 (Set.Ici 0)) (nhds |heatSemigroup hw hm T g z - g z|) :=
    (tendsto_const_nhds.sub htend0).abs
  have hev_le : ∀ᶠ t₀ in nhdsWithin (0 : ℝ) (Set.Ici 0),
      |heatSemigroup hw hm T g z - heatSemigroup hw hm t₀ g z| ≤ ∫ τ in (0 : ℝ)..T, ψ τ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t₀ ht₀_nn ht₀_lt
    rcases eq_or_lt_of_le ht₀_nn with rfl | ht₀_pos
    · rw [heatSemigroup_zero_time]
      have h1 : ∀ δ ∈ Set.Ioo (0 : ℝ) (T / 2),
          |heatSemigroup hw hm T g z - heatSemigroup hw hm δ g z| ≤ ∫ τ in (0 : ℝ)..T, ψ τ :=
        fun δ hδ ↦ (h_sub_le_int hδ.1 (hδ.2.le.trans (half_le_self hT.le))).trans
          (h_psi_int_0T hδ.1 (hδ.2.le.trans (half_le_self hT.le)))
      have hnh : nhdsWithin (0 : ℝ) (Set.Ioo 0 (T / 2)) ≤ nhdsWithin 0 (Set.Ici 0) :=
        nhdsWithin_mono _ fun _ h ↦ h.1.le
      have h_nebot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (T / 2))).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.mp ?_
        rw [closure_Ioo (half_pos hT).ne]
        exact ⟨le_rfl, (half_pos hT).le⟩
      exact le_of_tendsto (hlim.mono_left hnh) (Eventually.mono self_mem_nhdsWithin h1)
    · exact (h_sub_le_int ht₀_pos ht₀_lt.le).trans (h_psi_int_0T ht₀_pos ht₀_lt.le)
  exact le_of_tendsto hlim hev_le

private lemma tendsto_heatSemigroup_sub_zero {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K : ℝ} (hK : 0 < K)
    (hCDInfty : SatisfiesCDInfty w m K) {g : V → ℝ} {M : ℝ} (hg : ∀ y, |g y| ≤ M)
    (hgΓ : HasGammaLe w m g 1) (x₀ y₀ : V) :
    Tendsto (fun T : ℝ ↦ |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀|)
      atTop (nhds 0) := by
  have hle : ∀ T : ℝ, 0 ≤ T →
      |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| ≤
        Real.exp (-K * T) * resistanceDist w m x₀ y₀ := fun T hT ↦ by
    have hexp_pos : 0 < Real.exp (-K * T) := Real.exp_pos _
    have hΓT : HasGammaLe w m (heatSemigroup hw hm T g) (Real.exp (-2 * K * T)) := by
      refine ⟨HasFiniteGamma.of_bdd hw (fun y ↦
        abs_heatSemigroup_le hw hm hT ((abs_nonneg _).trans (hg y)) hg y), fun z ↦ ?_⟩
      have hcd := semigroup_cdInfty_of_bdd hw hm hcomp hCDInfty hT hg hgΓ z
      have hPt_le : heatSemigroup hw hm T (beGamma w m g) z ≤ 1 := by
        have h1 := abs_heatSemigroup_le hw hm hT zero_le_one (fun y ↦ by
          rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos y).le g)]
          exact hgΓ.2 y) z
        exact (le_abs_self _).trans h1
      calc beGamma w m (heatSemigroup hw hm T g) z
          ≤ Real.exp (-2 * K * T) * heatSemigroup hw hm T (beGamma w m g) z := hcd
        _ ≤ Real.exp (-2 * K * T) * 1 := mul_le_mul_of_nonneg_left hPt_le (Real.exp_pos _).le
        _ = Real.exp (-2 * K * T) := mul_one _
    have hΓ_scaled : HasGammaLe w m (fun z ↦ heatSemigroup hw hm T g z / Real.exp (-K * T)) 1 := by
      have hsc := hΓT.smul_inv (Real.exp (-K * T))
      have hexp2 : Real.exp (-2 * K * T) / Real.exp (-K * T) ^ 2 = 1 := by
        have hsq : Real.exp (-K * T) ^ 2 = Real.exp (-2 * K * T) := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rw [hsq, div_self (Real.exp_pos _).ne']
      rwa [hexp2] at hsc
    have hdist := abs_sub_le_resistanceDist hw hconn hm.pos hΓ_scaled x₀ y₀
    have habs_eq : |heatSemigroup hw hm T g y₀ / Real.exp (-K * T) -
          heatSemigroup hw hm T g x₀ / Real.exp (-K * T)| =
        |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| / Real.exp (-K * T) := by
      rw [← sub_div, abs_div, abs_of_pos hexp_pos, abs_sub_comm]
    rw [habs_eq, div_le_iff₀ hexp_pos, mul_comm] at hdist
    exact hdist
  have hzero : Tendsto (fun T : ℝ ↦ Real.exp (-K * T) * resistanceDist w m x₀ y₀)
      atTop (nhds 0) := by
    have hneg : Tendsto (fun T : ℝ ↦ -K * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-K * T)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.mul_const (resistanceDist w m x₀ y₀)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono hle) hzero

/-- Refined explicit resistance distance bound under $CD(K, n)$ with $K > 0$ and $0 < n < \infty$ on
a connected complete locally summable weighted graph with non-degenerate vertex measure (without
requiring `HasBoundedNormDeg` or combinatorial `SimpleGraph.LocallyFinite`). -/
theorem resistanceDist_le_refinedArcsinBound {V : Type*} {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (x₀ y₀ : V) :
    resistanceDist w m x₀ y₀ ≤
      refinedArcsinBound K n (normDeg w m x₀) + refinedArcsinBound K n (normDeg w m y₀) := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · rw [Subsingleton.elim y₀ x₀, resistanceDist_self]
    refine add_nonneg ?_ ?_ <;>
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.arcsin_nonneg.mpr (by positivity))
  · have hx_pos : 0 < normDeg w m x₀ := normDeg_pos_of_nontrivial_connected hw hconn hm.pos x₀
    have hy_pos : 0 < normDeg w m y₀ := normDeg_pos_of_nontrivial_connected hw hconn hm.pos y₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : resistanceDist w m x₀ y₀ - ε < resistanceDist w m x₀ y₀ := by linarith
    obtain ⟨_, ⟨f, hfΓ, rfl⟩, hflt⟩ :=
      exists_lt_of_lt_csSup (nonempty_resistanceDistSet w m x₀ y₀) hlt
    let M : ℝ := max |f x₀| |f y₀|
    let g : V → ℝ := fun z ↦ max (-M) (min M (f z))
    have hg : ∀ y, |g y| ≤ M := fun y ↦ abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (f x₀), le_max_left |f x₀| |f y₀|])
        (min_le_left _ _)⟩
    have hgΓ : HasGammaLe w m g 1 := hfΓ.truncate hw (fun z ↦ (hm.pos z).le) M
    have hgx₀ : g x₀ = f x₀ := by
      have h1 : |f x₀| ≤ M := le_max_left _ _
      have h2 := abs_le.mp h1
      dsimp only [g]
      rw [min_eq_right h2.2, max_eq_right h2.1]
    have hgy₀ : g y₀ = f y₀ := by
      have h1 : |f y₀| ≤ M := le_max_right _ _
      have h2 := abs_le.mp h1
      dsimp only [g]
      rw [min_eq_right h2.2, max_eq_right h2.1]
    have h_step_z : ∀ (z : V), 0 < normDeg w m z → ∀ {T : ℝ}, 0 < T →
        |heatSemigroup hw hm T g z - g z| ≤ refinedArcsinBound K n (normDeg w m z) := by
      intro z hz_pos T hT
      have hcont_ref : ContinuousOn (refinedKernelIntegrand K n (normDeg w m z)) (Set.Icc 0 T) := by
        have hnum : ContinuousOn (fun τ ↦ Real.sqrt (K * n) * Real.exp (-K * τ)) (Set.Icc 0 T) :=
          (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
        have hden : ContinuousOn
            (fun τ ↦ Real.sqrt (K * n / (2 * normDeg w m z) + 1 - Real.exp (-2 * K * τ)))
            (Set.Icc 0 T) :=
          (continuous_const.sub
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sqrt.continuousOn
        have hne : ∀ τ ∈ Set.Icc 0 T,
            Real.sqrt (K * n / (2 * normDeg w m z) + 1 - Real.exp (-2 * K * τ)) ≠ 0 := by
          intro τ hτ
          refine (Real.sqrt_pos.mpr ?_).ne'
          have hexp_le : Real.exp (-2 * K * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
          have hpos : 0 < K * n / (2 * normDeg w m z) := by positivity
          linarith
        have hfun : refinedKernelIntegrand K n (normDeg w m z) =
            (fun τ ↦ Real.sqrt (K * n) * Real.exp (-K * τ)) /
              (fun τ ↦ Real.sqrt (K * n / (2 * normDeg w m z) + 1 - Real.exp (-2 * K * τ))) :=
          funext fun τ ↦ refinedKernelIntegrand_def K n (normDeg w m z) τ
        rw [hfun]
        exact hnum.div hden hne
      have hψ_le : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          Real.sqrt (Real.exp (-2 * K * τ) /
            (1 / (2 * normDeg w m z) +
              2 * (1 / n) * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))) ≤
          refinedKernelIntegrand K n (normDeg w m z) τ := fun τ hτ ↦ by
        have h_int_eq : ∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s) =
            (1 - Real.exp (-2 * K * τ)) / (2 * K) := by
          have hderiv : ∀ s ∈ Set.uIcc 0 τ,
              HasDerivAt (fun s' ↦ -(2 * K)⁻¹ * Real.exp (-2 * K * s'))
                (Real.exp (-2 * K * s)) s := fun s _ ↦ by
            have h1 : HasDerivAt (fun s' : ℝ ↦ -2 * K * s') (-2 * K) s := by
              simpa using (hasDerivAt_id s).const_mul (-2 * K)
            convert (h1.exp.const_mul (-(2 * K)⁻¹)) using 1
            field_simp [hK.ne']
          have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)
          rw [hint]
          simp only [mul_zero, Real.exp_zero]
          field_simp [hK.ne']
          ring
        rw [h_int_eq, refinedKernelIntegrand_def]
        have hKn_pos : 0 < K * n := mul_pos hK hn
        have hexp2 : Real.exp (-2 * K * τ) = Real.exp (-K * τ) ^ 2 := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        have h_simp : Real.exp (-2 * K * τ) /
            (1 / (2 * normDeg w m z) +
              2 * (1 / n) * ((1 - Real.exp (-2 * K * τ)) / (2 * K))) =
            (K * n) * (Real.exp (-K * τ)) ^ 2 /
              (K * n / (2 * normDeg w m z) + 1 - Real.exp (-2 * K * τ)) := by
          rw [hexp2]
          field_simp [hK.ne', hn.ne', hz_pos.ne']
          ring
        rw [h_simp, Real.sqrt_div (mul_nonneg hKn_pos.le (sq_nonneg _)),
          Real.sqrt_mul hKn_pos.le, Real.sqrt_sq (Real.exp_pos _).le]
      have hsem : ∀ (k : ℕ → V →₀ ℝ) (Ck CΓk : ℝ),
          (∀ n' y, |k n' y| ≤ Ck) → (∀ n' y, |beGamma w m (k n') y| ≤ CΓk) →
          ∀ n' (τ : ℝ), 0 ≤ τ →
            beGamma w m (heatSemigroup hw hm τ (k n')) z ≤
              Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (k n')) z -
                2 * (1 / n) * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) *
                  (measureLaplacian w m (heatSemigroup hw hm τ (k n')) z) ^ 2 :=
        fun k Ck CΓk hk hΓk n' τ hτ ↦
          semigroup_cd_integral_of_bdd hw hm hcomp hn hCD hτ (hk n')
            ⟨HasFiniteGamma.of_bdd hw (hk n'), fun y ↦
              (le_abs_self _).trans (hΓk n' y)⟩ z
      have hbd := abs_heatSemigroup_sub_le_integral_of_bdd hw hm hcomp hg hgΓ
        (div_nonneg zero_le_one hn.le) z hz_pos hsem hT hcont_ref hψ_le
      exact hbd.trans (intervalIntegral_refinedKernelIntegrand_le hK hn hz_pos hT.le)
    have htri : ∀ T : ℝ, 0 < T →
        |f y₀ - f x₀| ≤
          refinedArcsinBound K n (normDeg w m x₀) + refinedArcsinBound K n (normDeg w m y₀) +
            |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| := fun T hT ↦ by
      rw [← hgx₀, ← hgy₀, abs_sub_comm (g y₀) (g x₀)]
      have h1 : |g x₀ - g y₀| ≤
          |heatSemigroup hw hm T g x₀ - g x₀| +
            |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| +
            |heatSemigroup hw hm T g y₀ - g y₀| := by
        have hid : g x₀ - g y₀ =
            -(heatSemigroup hw hm T g x₀ - g x₀) +
              (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀) +
              (heatSemigroup hw hm T g y₀ - g y₀) := by ring
        rw [hid]
        calc |-(heatSemigroup hw hm T g x₀ - g x₀) +
              (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀) +
              (heatSemigroup hw hm T g y₀ - g y₀)|
            ≤ |-(heatSemigroup hw hm T g x₀ - g x₀) +
                (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀)| +
                |heatSemigroup hw hm T g y₀ - g y₀| := abs_add_le _ _
          _ ≤ (|-(heatSemigroup hw hm T g x₀ - g x₀)| +
                |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀|) +
                |heatSemigroup hw hm T g y₀ - g y₀| := by gcongr; exact abs_add_le _ _
          _ = |heatSemigroup hw hm T g x₀ - g x₀| +
                |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| +
                |heatSemigroup hw hm T g y₀ - g y₀| := by rw [abs_neg]
      linarith [h_step_z x₀ hx_pos hT, h_step_z y₀ hy_pos hT]
    have htend : Tendsto (fun T : ℝ ↦
        refinedArcsinBound K n (normDeg w m x₀) + refinedArcsinBound K n (normDeg w m y₀) +
          |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀|) atTop
        (nhds (refinedArcsinBound K n (normDeg w m x₀) +
          refinedArcsinBound K n (normDeg w m y₀))) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_heatSemigroup_sub_zero hw hconn hm hcomp hK (hCD.satisfiesCDInfty hn)
          hg hgΓ x₀ y₀))
    have hfg_le : |f y₀ - f x₀| ≤
        refinedArcsinBound K n (normDeg w m x₀) + refinedArcsinBound K n (normDeg w m y₀) :=
      ge_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ htri T hT)
    linarith

/-- Uniform resistance diameter bound $2 \cdot \mathrm{refinedArcsinBound}(K, n,
\mathrm{Deg}_{\max})$ under $CD(K, n)$ with $K > 0$, $0 < n$, and bounded normalized degrees. -/
theorem resistanceDiam_le_refinedArcsinBound {V : Type*} {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (hbdd : HasBoundedNormDeg w m) :
    resistanceDiam w m ≤ 2 * refinedArcsinBound K n (maxNormDeg w m) := by
  have hne : Nonempty V := hconn.nonempty
  rcases subsingleton_or_nontrivial V with hsub | _
  · rw [resistanceDiam_def]
    have hset : {r : ℝ | ∃ x y : V, r = resistanceDist w m x y} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, y, hr⟩ ↦ ?_, fun hr ↦ ⟨hne.some, hne.some, by simp [hr]⟩⟩
      rw [hr, Subsingleton.elim y x, resistanceDist_self]
    rw [hset, csSup_singleton]
    refine mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _)
      (Real.arcsin_nonneg.mpr (by positivity)))
  · have hD_pos : 0 < maxNormDeg w m :=
      (normDeg_pos_of_nontrivial_connected hw hconn hm.pos hne.some).trans_le
        (normDeg_le_maxNormDeg hbdd hne.some)
    rw [resistanceDiam_def]
    refine csSup_le ⟨0, hne.some, hne.some, (resistanceDist_self w m hne.some).symm⟩ ?_
    rintro r ⟨x, y, rfl⟩
    have hx := normDeg_pos_of_nontrivial_connected hw hconn hm.pos x
    have hy := normDeg_pos_of_nontrivial_connected hw hconn hm.pos y
    calc resistanceDist w m x y
        ≤ refinedArcsinBound K n (normDeg w m x) + refinedArcsinBound K n (normDeg w m y) :=
          resistanceDist_le_refinedArcsinBound hw hconn hm hcomp hK hn hCD x y
      _ ≤ refinedArcsinBound K n (maxNormDeg w m) + refinedArcsinBound K n (maxNormDeg w m) :=
          add_le_add (refinedArcsinBound_mono_deg hK hn hx (normDeg_le_maxNormDeg hbdd x))
            (refinedArcsinBound_mono_deg hK hn hy (normDeg_le_maxNormDeg hbdd y))
      _ = 2 * refinedArcsinBound K n (maxNormDeg w m) := by ring

/-- Resistance distance bound under $CD(K, \infty)$ with $K > 0$ on a connected complete
weighted graph with non-degenerate vertex measure:
$\rho(x_0, y_0) \le \frac{\sqrt{2\,\mathrm{Deg}(x_0)} + \sqrt{2\,\mathrm{Deg}(y_0)}}{K}$. -/
theorem resistanceDist_le_of_satisfiesCDInfty {V : Type*} {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K : ℝ} (hK : 0 < K)
    (hCD : SatisfiesCDInfty w m K) (x₀ y₀ : V) :
    resistanceDist w m x₀ y₀ ≤
      Real.sqrt (2 * normDeg w m x₀) / K + Real.sqrt (2 * normDeg w m y₀) / K := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · rw [Subsingleton.elim y₀ x₀, resistanceDist_self]
    positivity
  · have hx_pos : 0 < normDeg w m x₀ := normDeg_pos_of_nontrivial_connected hw hconn hm.pos x₀
    have hy_pos : 0 < normDeg w m y₀ := normDeg_pos_of_nontrivial_connected hw hconn hm.pos y₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : resistanceDist w m x₀ y₀ - ε < resistanceDist w m x₀ y₀ := by linarith
    obtain ⟨_, ⟨f, hfΓ, rfl⟩, hflt⟩ :=
      exists_lt_of_lt_csSup (nonempty_resistanceDistSet w m x₀ y₀) hlt
    let M : ℝ := max |f x₀| |f y₀|
    let g : V → ℝ := fun z ↦ max (-M) (min M (f z))
    have hg : ∀ y, |g y| ≤ M := fun y ↦ abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith [abs_nonneg (f x₀), le_max_left |f x₀| |f y₀|])
        (min_le_left _ _)⟩
    have hgΓ : HasGammaLe w m g 1 := hfΓ.truncate hw (fun z ↦ (hm.pos z).le) M
    have hgx₀ : g x₀ = f x₀ := by
      have h2 := abs_le.mp (le_max_left |f x₀| |f y₀|)
      dsimp only [g]
      rw [min_eq_right h2.2, max_eq_right h2.1]
    have hgy₀ : g y₀ = f y₀ := by
      have h2 := abs_le.mp (le_max_right |f x₀| |f y₀|)
      dsimp only [g]
      rw [min_eq_right h2.2, max_eq_right h2.1]
    have h_step_z : ∀ (z : V), 0 < normDeg w m z → ∀ {T : ℝ}, 0 < T →
        |heatSemigroup hw hm T g z - g z| ≤ Real.sqrt (2 * normDeg w m z) / K := by
      intro z hz_pos T hT
      let ψ : ℝ → ℝ := fun τ ↦ Real.sqrt (2 * normDeg w m z) * Real.exp (-K * τ)
      have hcont_ψ : ContinuousOn ψ (Set.Icc 0 T) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hψ_le : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          Real.sqrt (Real.exp (-2 * K * τ) /
            (1 / (2 * normDeg w m z) + 2 * 0 * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)))) ≤
          ψ τ := fun τ _ ↦ by
        rw [mul_zero, zero_mul, add_zero, one_div, div_inv_eq_mul]
        have hexp2 : Real.exp (-2 * K * τ) = Real.exp (-K * τ) ^ 2 := by
          rw [sq, ← Real.exp_add]
          congr 1; ring
        rw [hexp2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      have hsem : ∀ (k : ℕ → V →₀ ℝ) (Ck CΓk : ℝ),
          (∀ n' y, |k n' y| ≤ Ck) → (∀ n' y, |beGamma w m (k n') y| ≤ CΓk) →
          ∀ n' (τ : ℝ), 0 ≤ τ →
            beGamma w m (heatSemigroup hw hm τ (k n')) z ≤
              Real.exp (-2 * K * τ) * heatSemigroup hw hm τ (beGamma w m (k n')) z -
                2 * 0 * (∫ s in (0 : ℝ)..τ, Real.exp (-2 * K * s)) *
                  (measureLaplacian w m (heatSemigroup hw hm τ (k n')) z) ^ 2 := by
        intro k Ck CΓk hk hΓk n' τ hτ
        rw [mul_zero, zero_mul, zero_mul, sub_zero]
        exact semigroup_cdInfty_of_bdd hw hm hcomp hCD hτ (hk n')
          ⟨HasFiniteGamma.of_bdd hw (hk n'), fun y ↦ (le_abs_self _).trans (hΓk n' y)⟩ z
      have hbd := abs_heatSemigroup_sub_le_integral_of_bdd hw hm hcomp hg hgΓ le_rfl z hz_pos
        hsem hT hcont_ψ hψ_le
      have hint_eq : ∫ τ in (0 : ℝ)..T, ψ τ =
          (Real.sqrt (2 * normDeg w m z) / K) * (1 - Real.exp (-K * T)) := by
        have hderiv : ∀ τ ∈ Set.uIcc 0 T,
            HasDerivAt (fun s ↦ -(Real.sqrt (2 * normDeg w m z) / K) * Real.exp (-K * s))
              (ψ τ) τ := fun τ _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) τ := by
            simpa using (hasDerivAt_id τ).const_mul (-K)
          convert (h1.exp.const_mul (-(Real.sqrt (2 * normDeg w m z) / K))) using 1
          dsimp only [ψ]
          field_simp [hK.ne']
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 T)
        rw [hint]
        simp only [mul_zero, Real.exp_zero]
        ring
      have hint_le : ∫ τ in (0 : ℝ)..T, ψ τ ≤ Real.sqrt (2 * normDeg w m z) / K := by
        rw [hint_eq]
        have h1 : 1 - Real.exp (-K * T) ≤ 1 := by linarith [Real.exp_pos (-K * T)]
        calc (Real.sqrt (2 * normDeg w m z) / K) * (1 - Real.exp (-K * T))
            ≤ (Real.sqrt (2 * normDeg w m z) / K) * 1 :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.sqrt_nonneg _) hK.le)
          _ = Real.sqrt (2 * normDeg w m z) / K := mul_one _
      exact hbd.trans hint_le
    have htri : ∀ T : ℝ, 0 < T →
        |f y₀ - f x₀| ≤
          Real.sqrt (2 * normDeg w m x₀) / K + Real.sqrt (2 * normDeg w m y₀) / K +
            |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| := fun T hT ↦ by
      rw [← hgx₀, ← hgy₀, abs_sub_comm (g y₀) (g x₀)]
      have h1 : |g x₀ - g y₀| ≤
          |heatSemigroup hw hm T g x₀ - g x₀| +
            |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| +
            |heatSemigroup hw hm T g y₀ - g y₀| := by
        have hid : g x₀ - g y₀ =
            -(heatSemigroup hw hm T g x₀ - g x₀) +
              (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀) +
              (heatSemigroup hw hm T g y₀ - g y₀) := by ring
        rw [hid]
        calc |-(heatSemigroup hw hm T g x₀ - g x₀) +
              (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀) +
              (heatSemigroup hw hm T g y₀ - g y₀)|
            ≤ |-(heatSemigroup hw hm T g x₀ - g x₀) +
                (heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀)| +
                |heatSemigroup hw hm T g y₀ - g y₀| := abs_add_le _ _
          _ ≤ (|-(heatSemigroup hw hm T g x₀ - g x₀)| +
                |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀|) +
                |heatSemigroup hw hm T g y₀ - g y₀| := by gcongr; exact abs_add_le _ _
          _ = |heatSemigroup hw hm T g x₀ - g x₀| +
                |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀| +
                |heatSemigroup hw hm T g y₀ - g y₀| := by rw [abs_neg]
      linarith [h_step_z x₀ hx_pos hT, h_step_z y₀ hy_pos hT]
    have htend : Tendsto (fun T : ℝ ↦
        Real.sqrt (2 * normDeg w m x₀) / K + Real.sqrt (2 * normDeg w m y₀) / K +
          |heatSemigroup hw hm T g x₀ - heatSemigroup hw hm T g y₀|) atTop
        (nhds (Real.sqrt (2 * normDeg w m x₀) / K + Real.sqrt (2 * normDeg w m y₀) / K)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_heatSemigroup_sub_zero hw hconn hm hcomp hK hCD hg hgΓ x₀ y₀))
    have hfg_le : |f y₀ - f x₀| ≤
        Real.sqrt (2 * normDeg w m x₀) / K + Real.sqrt (2 * normDeg w m y₀) / K :=
      ge_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ htri T hT)
    linarith

end ResistanceBounds

/-! ### Repaired Corollary 1.10 and Joint Intended-Domain Witnesses -/

section DiameterBounds

variable {V : Type*}

private lemma sqrt_div_two_mul_refinedArcsinBound_eq {D K n : ℝ} (hD : 0 ≤ D) :
    Real.sqrt (D / 2) * (2 * refinedArcsinBound K n D) =
      Real.sqrt (2 * n * D / K) * Real.arcsin (1 / Real.sqrt (K * n / (2 * D) + 1)) := by
  rw [refinedArcsinBound_def]
  have hsqrt : Real.sqrt (D / 2) * (2 * Real.sqrt (n / K)) = Real.sqrt (2 * n * D / K) := by
    calc Real.sqrt (D / 2) * (2 * Real.sqrt (n / K))
        = Real.sqrt (2 ^ 2) * (Real.sqrt (D / 2) * Real.sqrt (n / K)) := by
          rw [Real.sqrt_sq zero_le_two]; ring
      _ = Real.sqrt (2 ^ 2) * Real.sqrt ((D / 2) * (n / K)) := by
          rw [Real.sqrt_mul (div_nonneg hD zero_le_two)]
      _ = Real.sqrt (2 ^ 2 * ((D / 2) * (n / K))) :=
          (Real.sqrt_mul (sq_nonneg 2) ((D / 2) * (n / K))).symm
      _ = Real.sqrt (2 * n * D / K) := by congr 1; ring
  calc Real.sqrt (D / 2) * (2 * (Real.sqrt (n / K) * Real.arcsin _))
      = (Real.sqrt (D / 2) * (2 * Real.sqrt (n / K))) * Real.arcsin _ := by ring
    _ = Real.sqrt (2 * n * D / K) * Real.arcsin _ := by rw [hsqrt]

/-- Pairwise combinatorial distance bound under $CD(K, n)$ with $K > 0$, $0 < n < \infty$, and
$\mathrm{Deg}_{\max} < \infty$ (with `0 < K` restored). -/
theorem combDist_le_refined_diam {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (hbdd : HasBoundedNormDeg w m) (x₀ y₀ : V) :
    combDist hw x₀ y₀ ≤
      Real.sqrt (2 * n * maxNormDeg w m / K) *
        Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1)) := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · rw [Subsingleton.elim y₀ x₀, combDist_self]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.arcsin_nonneg.mpr (by positivity))
  · have hne : Nonempty V := hconn.nonempty
    have hD_pos : 0 < maxNormDeg w m :=
      (normDeg_pos_of_nontrivial_connected hw hconn hm.pos hne.some).trans_le
        (normDeg_le_maxNormDeg hbdd hne.some)
    have hx := normDeg_pos_of_nontrivial_connected hw hconn hm.pos x₀
    have hy := normDeg_pos_of_nontrivial_connected hw hconn hm.pos y₀
    have hcomb := combDist_le_sqrt_maxNormDeg_mul_resistanceDist hw hconn hm.pos hbdd x₀ y₀
    have hres := resistanceDist_le_refinedArcsinBound hw hconn hm hcomp hK hn hCD x₀ y₀
    have hmono :
        refinedArcsinBound K n (normDeg w m x₀) + refinedArcsinBound K n (normDeg w m y₀) ≤
          2 * refinedArcsinBound K n (maxNormDeg w m) := by
      have h1 := refinedArcsinBound_mono_deg hK hn hx (normDeg_le_maxNormDeg hbdd x₀)
      have h2 := refinedArcsinBound_mono_deg hK hn hy (normDeg_le_maxNormDeg hbdd y₀)
      linarith
    calc combDist hw x₀ y₀
        ≤ Real.sqrt (maxNormDeg w m / 2) * resistanceDist w m x₀ y₀ := hcomb
      _ ≤ Real.sqrt (maxNormDeg w m / 2) * (2 * refinedArcsinBound K n (maxNormDeg w m)) :=
          mul_le_mul_of_nonneg_left (hres.trans hmono) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * n * maxNormDeg w m / K) *
            Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1)) :=
          sqrt_div_two_mul_refinedArcsinBound_eq hD_pos.le

/-- Extended combinatorial diameter bound under $CD(K, n)$ with $K > 0$, $0 < n < \infty$, and
$\mathrm{Deg}_{\max} < \infty$ on a connected complete weighted graph with non-degenerate measure:
$\mathrm{diam}_d(G) \le \sqrt{\frac{2 n \mathrm{Deg}_{\max}}{K}}
  \arcsin \frac{1}{\sqrt{K n / (2 \mathrm{Deg}_{\max}) + 1}}$. -/
theorem combEDiam_le_refined_diam {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (hbdd : HasBoundedNormDeg w m) :
    combEDiam hw ≤
      ENNReal.ofReal
        (Real.sqrt (2 * n * maxNormDeg w m / K) *
          Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1))) := by
  refine (combEDiam_le_ofReal_iff hw ?_).mpr
    (combDist_le_refined_diam hw hconn hm hcomp hK hn hCD hbdd)
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.arcsin_nonneg.mpr (by positivity))

/-- Automatic finiteness of `(supportGraph w hw).ediam` under $CD(K, n)$ with $K > 0$,
$0 < n < \infty$, and $\mathrm{Deg}_{\max} < \infty$. -/
theorem ediam_ne_top_of_satisfiesCD {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (hbdd : HasBoundedNormDeg w m) :
    (supportGraph w hw).ediam ≠ ⊤ := by
  let R : ℝ :=
    Real.sqrt (2 * n * maxNormDeg w m / K) *
      Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1))
  have hdist : ∀ x y : V, (supportGraph w hw).dist x y ≤ Nat.ceil R := fun x y ↦ by
    have h1 := combDist_le_refined_diam hw hconn hm hcomp hK hn hCD hbdd x y
    rw [combDist_def] at h1
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil R))
  have hedist : ∀ x y : V, (supportGraph w hw).edist x y ≤ (Nat.ceil R : ℕ∞) := fun x y ↦ by
    rw [← (hconn x y).coe_dist_eq_edist]
    exact ENat.natCast_le_natCast.mpr (hdist x y)
  have hediam : (supportGraph w hw).ediam ≤ (Nat.ceil R : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le hedist
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Nat.ceil R)) hediam

/-- Real combinatorial diameter bound under $CD(K, n)$ with $K > 0$, $0 < n < \infty$, and
$\mathrm{Deg}_{\max} < \infty$ on a connected complete weighted graph with non-degenerate measure:
$\mathrm{diam}_d(G) \le \sqrt{\frac{2 n \mathrm{Deg}_{\max}}{K}}
  \arcsin \frac{1}{\sqrt{K n / (2 \mathrm{Deg}_{\max}) + 1}}$. -/
theorem combDiam_le_refined_diam {w : V → V → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) {m : V → ℝ} (hm : IsNonDegenerateMeasure m)
    (hcomp : IsCompleteGraph w m) {K n : ℝ} (hK : 0 < K) (hn : 0 < n)
    (hCD : SatisfiesCD w m K n) (hbdd : HasBoundedNormDeg w m) :
    combDiam hw ≤
      Real.sqrt (2 * n * maxNormDeg w m / K) *
        Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1)) := by
  have hfin := ediam_ne_top_of_satisfiesCD hw hconn hm hcomp hK hn hCD hbdd
  have heq := combEDiam_eq_ofReal_combDiam hw hconn hfin
  have hle := combEDiam_le_refined_diam hw hconn hm hcomp hK hn hCD hbdd
  rw [heq] at hle
  have hR_nn : 0 ≤ Real.sqrt (2 * n * maxNormDeg w m / K) *
      Real.arcsin (1 / Real.sqrt (K * n / (2 * maxNormDeg w m) + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.arcsin_nonneg.mpr (by positivity))
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hle

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Exact Bakry–Émery curvature-dimension verification on $K_2$: `(fin2TopWeight, fin2UnitMeasure)`
satisfies $CD(1, 2)$. -/
theorem fin2TopWeight_satisfiesCD_one_two :
    SatisfiesCD fin2TopWeight fin2UnitMeasure 1 2 := by
  intro f _ x
  have hΔ : ∀ y : Fin 2, (measureLaplacian fin2TopWeight fin2UnitMeasure f y) ^ 2 =
      (f 1 - f 0) ^ 2 := by
    have h0 : measureLaplacian fin2TopWeight fin2UnitMeasure f 0 = f 1 - f 0 := by
      rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_two]
      simp [fin2TopWeight_def]
    have h1 : measureLaplacian fin2TopWeight fin2UnitMeasure f 1 = f 0 - f 1 := by
      rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_two]
      simp [fin2TopWeight_def]
    intro y
    fin_cases y
    · change (measureLaplacian fin2TopWeight fin2UnitMeasure f 0) ^ 2 = _; rw [h0]
    · change (measureLaplacian fin2TopWeight fin2UnitMeasure f 1) ^ 2 = _; rw [h1]; ring
  have hΓ : ∀ y : Fin 2, beGamma fin2TopWeight fin2UnitMeasure f y =
      (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
    have h0 : beGamma fin2TopWeight fin2UnitMeasure f 0 = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
      rw [beGamma_eq_tsum, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype,
        Fin.sum_univ_two]
      simp [fin2TopWeight_def]
    have h1 : beGamma fin2TopWeight fin2UnitMeasure f 1 = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
      rw [beGamma_eq_tsum, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype,
        Fin.sum_univ_two]
      simp only [fin2TopWeight_def, Fin.isValue]
      norm_num; ring
    intro y
    fin_cases y
    · exact h0
    · exact h1
  have hΓ2 : beGamma2 fin2TopWeight fin2UnitMeasure f x = (f 1 - f 0) ^ 2 := by
    have hΔ0 : measureLaplacian fin2TopWeight fin2UnitMeasure f 0 = f 1 - f 0 := by
      rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_two]
      simp [fin2TopWeight_def]
    have hΔ1 : measureLaplacian fin2TopWeight fin2UnitMeasure f 1 = f 0 - f 1 := by
      rw [measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_two]
      simp [fin2TopWeight_def]
    have hB0 : beGammaBilin fin2TopWeight fin2UnitMeasure f
        (measureLaplacian fin2TopWeight fin2UnitMeasure f) 0 = -(f 1 - f 0) ^ 2 := by
      rw [beGammaBilin_def, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype,
        Fin.sum_univ_two, hΔ0, hΔ1]
      simp only [fin2TopWeight_def, Fin.isValue]
      norm_num; ring
    have hB1 : beGammaBilin fin2TopWeight fin2UnitMeasure f
        (measureLaplacian fin2TopWeight fin2UnitMeasure f) 1 = -(f 1 - f 0) ^ 2 := by
      rw [beGammaBilin_def, fin2UnitMeasure_apply, inv_one, mul_one, tsum_fintype,
        Fin.sum_univ_two, hΔ0, hΔ1]
      simp only [fin2TopWeight_def, Fin.isValue]
      norm_num; ring
    fin_cases x
    · change beGamma2 fin2TopWeight fin2UnitMeasure f 0 = (f 1 - f 0) ^ 2
      rw [beGamma2_def, measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul,
        tsum_fintype, Fin.sum_univ_two, hΓ 0, hΓ 1, hB0]
      simp only [fin2TopWeight_def, Fin.isValue]; norm_num
    · change beGamma2 fin2TopWeight fin2UnitMeasure f 1 = (f 1 - f 0) ^ 2
      rw [beGamma2_def, measureLaplacian_def, fin2UnitMeasure_apply, inv_one, one_mul,
        tsum_fintype, Fin.sum_univ_two, hΓ 0, hΓ 1, hB1]
      simp only [fin2TopWeight_def, Fin.isValue]; norm_num
  rw [hΔ x, hΓ x, hΓ2]
  ring_nf
  exact le_rfl

/-- Concrete intended-domain witness jointly satisfying the graph, completeness, $CD(1, 2)$,
bounded-degree, and combinatorial diameter bound hypotheses on `(Fin 2, fin2TopWeight,
fin2UnitMeasure)` with positive diameter `combDiam = 1`. -/
theorem fin2TopWeight_joint_witness_coro1_10 :
    IsGraphWeight fin2TopWeight ∧
      (supportGraph fin2TopWeight isGraphWeight_fin2TopWeight).Connected ∧
      IsNonDegenerateMeasure fin2UnitMeasure ∧
      IsCompleteGraph fin2TopWeight fin2UnitMeasure ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      SatisfiesCD fin2TopWeight fin2UnitMeasure 1 2 ∧
      HasBoundedNormDeg fin2TopWeight fin2UnitMeasure ∧
      combDiam isGraphWeight_fin2TopWeight = 1 ∧
      combDiam isGraphWeight_fin2TopWeight ≤
        Real.sqrt (2 * 2 * maxNormDeg fin2TopWeight fin2UnitMeasure / 1) *
          Real.arcsin
            (1 / Real.sqrt (1 * 2 / (2 * maxNormDeg fin2TopWeight fin2UnitMeasure) + 1)) :=
  ⟨isGraphWeight_fin2TopWeight, connected_fin2TopWeight, isNonDegenerateMeasure_fin2UnitMeasure,
    isCompleteGraph_fin2TopWeight, zero_lt_one, zero_lt_two, fin2TopWeight_satisfiesCD_one_two,
    hasBoundedNormDeg_fin2TopWeight, combDiam_fin2TopWeight,
    combDiam_le_refined_diam isGraphWeight_fin2TopWeight connected_fin2TopWeight
      isNonDegenerateMeasure_fin2UnitMeasure isCompleteGraph_fin2TopWeight zero_lt_one zero_lt_two
      fin2TopWeight_satisfiesCD_one_two hasBoundedNormDeg_fin2TopWeight⟩

/-- Unit edge weight of the complete three-vertex graph $K_3$ on `Fin 3`. -/
def fin3TopWeight (x y : Fin 3) : ℝ :=
  if x = y then 0 else 1

/-- Constant unit vertex measure on `Fin 3`. -/
def fin3UnitMeasure (_ : Fin 3) : ℝ := 1

/-- Locally summable graph weight proof for `fin3TopWeight`. -/
theorem isGraphWeight_fin3TopWeight : IsGraphWeight fin3TopWeight := by
  rw [isGraphWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · dsimp only [fin3TopWeight]; split_ifs <;> norm_num
  · dsimp only [fin3TopWeight]; simp only [eq_comm]
  · dsimp only [fin3TopWeight]; simp

/-- Non-degeneracy of `fin3UnitMeasure`. -/
theorem isNonDegenerateMeasure_fin3UnitMeasure : IsNonDegenerateMeasure fin3UnitMeasure :=
  ⟨fun _ ↦ zero_lt_one, 1, zero_lt_one, fun _ ↦ le_rfl⟩

/-- Connectedness of the support graph of `fin3TopWeight`. -/
theorem connected_fin3TopWeight :
    (supportGraph fin3TopWeight isGraphWeight_fin3TopWeight).Connected := by
  have heq :
      supportGraph fin3TopWeight isGraphWeight_fin3TopWeight = (⊤ : SimpleGraph (Fin 3)) := by
    ext x y
    rw [supportGraph_adj, fin3TopWeight]
    fin_cases x <;> fin_cases y <;> simp
  rw [heq]
  exact SimpleGraph.connected_top

/-- Completeness of `(Fin 3, fin3TopWeight, fin3UnitMeasure)`. -/
theorem isCompleteGraph_fin3TopWeight : IsCompleteGraph fin3TopWeight fin3UnitMeasure :=
  isCompleteGraph_of_finite fin3TopWeight fin3UnitMeasure

/-- On $K_3$, `(fin3TopWeight, fin3UnitMeasure)` satisfies $CD(3/2, 4)$. -/
theorem fin3TopWeight_satisfiesCD :
    SatisfiesCD fin3TopWeight fin3UnitMeasure (3 / 2) 4 := by
  intro f _ x
  have hΔ : ∀ y : Fin 3, measureLaplacian fin3TopWeight fin3UnitMeasure f y =
      f 0 + f 1 + f 2 - 3 * f y := fun y ↦ by
    rw [measureLaplacian_def, fin3UnitMeasure, inv_one, one_mul, tsum_fintype,
      Fin.sum_univ_three]
    fin_cases y <;> simp [fin3TopWeight] <;> ring
  have hΓ : ∀ y : Fin 3, beGamma fin3TopWeight fin3UnitMeasure f y =
      (1 / 2 : ℝ) * ∑ z : Fin 3, (if y = z then 0 else 1) * (f z - f y) ^ 2 := fun y ↦ by
    rw [beGamma_eq_tsum, fin3UnitMeasure, inv_one, mul_one, tsum_fintype]
    rfl
  have hB : ∀ y : Fin 3, beGammaBilin fin3TopWeight fin3UnitMeasure f
      (measureLaplacian fin3TopWeight fin3UnitMeasure f) y =
      (1 / 2 : ℝ) * ∑ z : Fin 3,
        (if y = z then 0 else 1) * (f z - f y) *
          ((f 0 + f 1 + f 2 - 3 * f z) - (f 0 + f 1 + f 2 - 3 * f y)) := fun y ↦ by
    rw [beGammaBilin_def, fin3UnitMeasure, inv_one, mul_one, tsum_fintype]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [hΔ z, hΔ y, fin3TopWeight]
  have hΓ_eval :
      beGamma fin3TopWeight fin3UnitMeasure f 0 =
        (1 / 2 : ℝ) * ((f 1 - f 0) ^ 2 + (f 2 - f 0) ^ 2) ∧
      beGamma fin3TopWeight fin3UnitMeasure f 1 =
        (1 / 2 : ℝ) * ((f 0 - f 1) ^ 2 + (f 2 - f 1) ^ 2) ∧
      beGamma fin3TopWeight fin3UnitMeasure f 2 =
        (1 / 2 : ℝ) * ((f 0 - f 2) ^ 2 + (f 1 - f 2) ^ 2) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [hΓ, Fin.sum_univ_three]
        simp
  have hB_eval :
      beGammaBilin fin3TopWeight fin3UnitMeasure f
          (measureLaplacian fin3TopWeight fin3UnitMeasure f) 0 =
        (1 / 2 : ℝ) * ((f 1 - f 0) * ((f 0 + f 1 + f 2 - 3 * f 1) - (f 0 + f 1 + f 2 - 3 * f 0)) +
          (f 2 - f 0) * ((f 0 + f 1 + f 2 - 3 * f 2) - (f 0 + f 1 + f 2 - 3 * f 0))) ∧
      beGammaBilin fin3TopWeight fin3UnitMeasure f
          (measureLaplacian fin3TopWeight fin3UnitMeasure f) 1 =
        (1 / 2 : ℝ) * ((f 0 - f 1) * ((f 0 + f 1 + f 2 - 3 * f 0) - (f 0 + f 1 + f 2 - 3 * f 1)) +
          (f 2 - f 1) * ((f 0 + f 1 + f 2 - 3 * f 2) - (f 0 + f 1 + f 2 - 3 * f 1))) ∧
      beGammaBilin fin3TopWeight fin3UnitMeasure f
          (measureLaplacian fin3TopWeight fin3UnitMeasure f) 2 =
        (1 / 2 : ℝ) * ((f 0 - f 2) * ((f 0 + f 1 + f 2 - 3 * f 0) - (f 0 + f 1 + f 2 - 3 * f 2)) +
          (f 1 - f 2) * ((f 0 + f 1 + f 2 - 3 * f 1) - (f 0 + f 1 + f 2 - 3 * f 2))) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [hB, Fin.sum_univ_three]
        simp
  fin_cases x
  · change (1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 0) ^ 2 +
        (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 0 ≤
      beGamma2 fin3TopWeight fin3UnitMeasure f 0
    have hrem : beGamma2 fin3TopWeight fin3UnitMeasure f 0 -
        ((1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 0) ^ 2 +
          (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 0) =
        (3 / 4 : ℝ) * (f 1 - f 2) ^ 2 := by
      rw [beGamma2_def, measureLaplacian_def, fin3UnitMeasure, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_three, fin3TopWeight, fin3TopWeight, fin3TopWeight]
      simp only [Fin.isValue]
      norm_num
      rw [hΔ 0, hΓ_eval.1, hΓ_eval.2.1, hΓ_eval.2.2, hB_eval.1]
      ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (f 1 - f 2))]
  · change (1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 1) ^ 2 +
        (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 1 ≤
      beGamma2 fin3TopWeight fin3UnitMeasure f 1
    have hrem : beGamma2 fin3TopWeight fin3UnitMeasure f 1 -
        ((1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 1) ^ 2 +
          (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 1) =
        (3 / 4 : ℝ) * (f 0 - f 2) ^ 2 := by
      rw [beGamma2_def, measureLaplacian_def, fin3UnitMeasure, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_three, fin3TopWeight, fin3TopWeight, fin3TopWeight]
      simp only [Fin.isValue]
      norm_num
      rw [hΔ 1, hΓ_eval.1, hΓ_eval.2.1, hΓ_eval.2.2, hB_eval.2.1]
      ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (f 0 - f 2))]
  · change (1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 2) ^ 2 +
        (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 2 ≤
      beGamma2 fin3TopWeight fin3UnitMeasure f 2
    have hrem : beGamma2 fin3TopWeight fin3UnitMeasure f 2 -
        ((1 / 4 : ℝ) * (measureLaplacian fin3TopWeight fin3UnitMeasure f 2) ^ 2 +
          (3 / 2 : ℝ) * beGamma fin3TopWeight fin3UnitMeasure f 2) =
        (3 / 4 : ℝ) * (f 0 - f 1) ^ 2 := by
      rw [beGamma2_def, measureLaplacian_def, fin3UnitMeasure, inv_one, one_mul, tsum_fintype,
        Fin.sum_univ_three, fin3TopWeight, fin3TopWeight, fin3TopWeight]
      simp only [Fin.isValue]
      norm_num
      rw [hΔ 2, hΓ_eval.1, hΓ_eval.2.1, hΓ_eval.2.2, hB_eval.2.2]
      ring
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (f 0 - f 1))]

/-- Non-degenerate three-vertex joint witness on `(Fin 3, fin3TopWeight, fin3UnitMeasure)`
satisfying every resistance-distance bound hypothesis at `K = 3/2, n = 4`. -/
theorem fin3TopWeight_joint_witness_them1_8 :
    IsGraphWeight fin3TopWeight ∧
      (supportGraph fin3TopWeight isGraphWeight_fin3TopWeight).Connected ∧
      IsNonDegenerateMeasure fin3UnitMeasure ∧
      IsCompleteGraph fin3TopWeight fin3UnitMeasure ∧
      (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 4 ∧
      SatisfiesCD fin3TopWeight fin3UnitMeasure (3 / 2) 4 ∧
      resistanceDist fin3TopWeight fin3UnitMeasure 0 1 ≤
        refinedArcsinBound (3 / 2) 4 (normDeg fin3TopWeight fin3UnitMeasure 0) +
          refinedArcsinBound (3 / 2) 4 (normDeg fin3TopWeight fin3UnitMeasure 1) :=
  ⟨isGraphWeight_fin3TopWeight, connected_fin3TopWeight, isNonDegenerateMeasure_fin3UnitMeasure,
    isCompleteGraph_fin3TopWeight, by norm_num, by norm_num, fin3TopWeight_satisfiesCD,
    resistanceDist_le_refinedArcsinBound isGraphWeight_fin3TopWeight connected_fin3TopWeight
      isNonDegenerateMeasure_fin3UnitMeasure isCompleteGraph_fin3TopWeight (by norm_num)
      (by norm_num) fin3TopWeight_satisfiesCD 0 1⟩

end DiameterBounds

end Papers.arxiv_2405_11174
