module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2411_13788.BakryEmery
public import Papers.arxiv_2411_13788.SemigroupInterpolation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functional Inequalities for Hypoelliptic Kolmogorov Diffusions

Section 3 (Theorems 3.1 and 3.2) of Bin Qian and Beibei Zhang, *Gradient bounds and Liouville
property for a class of hypoelliptic diffusion via coupling* (`arXiv:2411.13788`,
`main.tex`, lines 450–520):

- **Theorem 3.1** (`kolmogorovForwardCov_eq_integral_sub`,
  `theorem_3_1_poincare_right`, `theorem_3_1_poincare_reverse`, `poincare_right_block_sum`,
  `poincare_reverse_block_sum`): Poincaré and reverse Poincaré inequalities (`\eqref{PI-0-3}`,
  `\eqref{RPI-0-3}`) and their repaired explicit block expansions (lines 479–487).
- **Theorem 3.2** (`theorem_3_2_logSobolev_right_of_pos_lower_bound`,
  `theorem_3_2_logSobolev_right_ennreal`, `theorem_3_2_logSobolev_right`,
  `theorem_3_2_logSobolev_right_of_bounded_second_deriv`,
  `theorem_3_2_logSobolev_reverse_of_nonneg`, `theorem_3_2_logSobolev_reverse`): logarithmic
  Sobolev and reverse logarithmic Sobolev inequalities (`\eqref{LSI-0-3}`, `\eqref{RLSI-0-3}`).

## Formalization Notes

- **Errata 3 & 4 (`main.tex`, lines 480 and 485)**: The displayed block expansions of
  `\eqref{PI-0-3}` and `\eqref{RPI-0-3}` omit the exponent $2$ on the diagonal $A_0$-seminorm
  terms $\|\prod_{j=1}^k B_j
abla^{(k+1)} \cdot\|_{A_0}^2$. `poincare_right_block_sum` and
  `poincare_reverse_block_sum` establish the repaired expansions with `kolmogorovNormA0Sq A₀`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section FunctionalInequalities

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
  {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
  {t : ℝ} {f : KolmogorovSpace m → ℝ}

/-! ### 1. Private Helpers for Functional Inequalities -/

private lemma inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin v, w⟫_ℝ = ∑ i : ι, ∑ j : ι, M i j * (v.ofLp j * w.ofLp i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_kolmogorovBlock_le (k : Fin (r + 1)) (v : KolmogorovSpace m) :
    ‖kolmogorovBlock k v‖ ≤ ‖v‖ := by
  have hsq : ‖kolmogorovBlock k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_kolmogorovBlock v]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (‖kolmogorovBlock l v‖)) (Finset.mem_univ k)
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr

private lemma abs_le_max_abs_of_Icc {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private lemma continuous_gradient_of_contDiff {g : KolmogorovSpace m → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private lemma norm_gradient_le_of_lipschitz {g : KolmogorovSpace m → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K g) (y : KolmogorovSpace m) : ‖gradient g y‖ ≤ (K : ℝ) := by
  rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hlip

private lemma inner_matrix_le_opNorm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {v : EuclideanSpace ℝ ι} {C : ℝ} (hC : 0 ≤ C) (hv : ‖v‖ ≤ C) :
    |⟪M.toEuclideanLin v, v⟫_ℝ| ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * C ^ 2 := by
  let ML := M.toEuclideanLin.toContinuousLinearMap
  calc |⟪M.toEuclideanLin v, v⟫_ℝ|
      ≤ ‖ML v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖ML‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ML.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖ML‖ * C) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hv (norm_nonneg _) (by positivity)
    _ = ‖ML‖ * C ^ 2 := by ring

private lemma gradient_log_comp {g : KolmogorovSpace m → ℝ} {y : KolmogorovSpace m}
    (hg : DifferentiableAt ℝ g y) (hg_pos : 0 < g y) :
    gradient (fun z ↦ Real.log (g z)) y = (g y)⁻¹ • gradient g y := by
  have hlog : HasFDerivAt (fun z ↦ Real.log (g z)) ((g y)⁻¹ • fderiv ℝ g y) y :=
    (Real.hasDerivAt_log hg_pos.ne').comp_hasFDerivAt y hg.hasFDerivAt
  rw [gradient, hlog.fderiv, map_smul, ← gradient]

private lemma kolmogorovGamma_log_comp {g : KolmogorovSpace m → ℝ} {y : KolmogorovSpace m}
    (hg : DifferentiableAt ℝ g y) (hg_pos : 0 < g y) :
    g y * kolmogorovGamma A₀ (fun z ↦ Real.log (g z)) y =
      (g y)⁻¹ * kolmogorovGamma A₀ g y := by
  have hgrad : kolmogorovBlockGrad 0 (fun z ↦ Real.log (g z)) y =
      (g y)⁻¹ • kolmogorovBlockGrad 0 g y := by
    rw [kolmogorovBlockGrad_apply, gradient_log_comp hg hg_pos, map_smul,
      ← kolmogorovBlockGrad_apply]
  rw [kolmogorovGamma_apply, hgrad, kolmogorovNormA0Sq_smul, kolmogorovGamma_apply]
  field_simp [hg_pos.ne']

private lemma inner_matrix_log_comp {M : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ}
    {g : KolmogorovSpace m → ℝ} {y : KolmogorovSpace m}
    (hg : DifferentiableAt ℝ g y) (hg_pos : 0 < g y) :
    g y * ⟪M.toEuclideanLin (gradient (fun z ↦ Real.log (g z)) y),
        gradient (fun z ↦ Real.log (g z)) y⟫_ℝ =
      (g y)⁻¹ * ⟪M.toEuclideanLin (gradient g y), gradient g y⟫_ℝ := by
  rw [gradient_log_comp hg hg_pos, map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp [hg_pos.ne']

private lemma inner_kolmogorovForwardCov_nonneg {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosSemidef) (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (v : KolmogorovSpace m) :
    0 ≤ ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin v, v⟫_ℝ := by
  rw [inner_kolmogorovForwardCov_eq_integral]; simp_rw [inner_kolmogorovExp_neg_diffMatrix_eq]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ kolmogorovNormA0Sq_nonneg hA₀ _

private lemma integrable_bounded_kolmogorovMeasure (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ)
    {g : KolmogorovSpace m → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ y, |g y| ≤ M) (x : KolmogorovSpace m) :
    Integrable g (kolmogorovMeasure A₀ B t x) := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  by_cases ht : 0 < t
  · have habs : kolmogorovMeasure A₀ B t x ≪ volume := by
      rw [kolmogorovMeasure_of_pos _ _ ht]; exact withDensity_absolutelyContinuous _ _
    exact Integrable.of_bound (hg_meas.mono_ac habs) M
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)
  · rw [kolmogorovMeasure_of_nonpos _ _ (not_lt.mp ht)]; exact integrable_dirac (by simp)

private lemma lipschitzWith_kolmogorovSemigroup_of_bounded (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 < s)
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    ∃ K_s : ℝ≥0, LipschitzWith K_s (kolmogorovSemigroup A₀ B s f) := by
  obtain ⟨B₁, _, hB₁⟩ :=
    exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB hs le_rfl hf_meas hb 1
  have hcd := contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hs hf_meas
    ((abs_nonneg (f 0)).trans (hb 0)) hb
  refine ⟨B₁.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable (by simp)) fun y ↦ ?_⟩
  change ‖fderiv ℝ (kolmogorovSemigroup A₀ B s f) y‖ ≤ (B₁.toNNReal : ℝ)
  rw [← norm_iteratedFDeriv_one]
  exact (hB₁ s ⟨le_rfl, le_rfl⟩ y).trans (Real.le_coe_toNNReal B₁)

private lemma lipschitzWith_kolmogorovSemigroup_of_le (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 ≤ s)
    (hf_cont : Continuous f) {K : ℝ≥0} (hlip : LipschitzWith K f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    ∃ K_s : ℝ≥0, LipschitzWith K_s (kolmogorovSemigroup A₀ B s f) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [show kolmogorovSemigroup A₀ B 0 f = f from funext (kolmogorovSemigroup_zero A₀ B f)]
    exact ⟨K, hlip⟩
  · exact lipschitzWith_kolmogorovSemigroup_of_bounded hA₀ hB hs_pos hf_cont.aestronglyMeasurable hb

private lemma contDiff_one_kolmogorovSemigroup_of_le (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 ≤ s)
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    ContDiff ℝ 1 (kolmogorovSemigroup A₀ B s f) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [show kolmogorovSemigroup A₀ B 0 f = f from funext (kolmogorovSemigroup_zero A₀ B f)]
    exact hf
  · exact (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hs_pos
      hf.continuous.aestronglyMeasurable ((abs_nonneg (f 0)).trans (hb 0)) hb).of_le (by simp)

private lemma continuous_kolmogorovSemigroup_of_le (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 ≤ s)
    {g : KolmogorovSpace m → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ y, |g y| ≤ M) :
    Continuous (kolmogorovSemigroup A₀ B s g) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [show kolmogorovSemigroup A₀ B 0 g = g from funext (kolmogorovSemigroup_zero A₀ B g)]
    exact hg
  · exact (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hs_pos
      hg.aestronglyMeasurable ((abs_nonneg (g 0)).trans (hb 0)) hb).continuous

private lemma kolmogorovSemigroup_range_Icc (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (s : ℝ)
    (hf_meas : AEStronglyMeasurable f volume) {a b : ℝ}
    (hfa : ∀ y, a ≤ f y) (hfb : ∀ y, f y ≤ b) (y : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B s f y ∈ Set.Icc a b := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB s y
  have hf_int := integrable_bounded_kolmogorovMeasure hA₀ hB s hf_meas
    (fun z ↦ abs_le_max_abs_of_Icc (hfa z) (hfb z)) y
  exact ⟨by rw [← kolmogorovSemigroup_const hA₀ hB s a y]
            exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B) (integrable_const a) hf_int hfa,
         by rw [← kolmogorovSemigroup_const hA₀ hB s b y]
            exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B) hf_int (integrable_const b) hfb⟩

private lemma kolmogorovSemigroup_add_time_of_bounded (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hg_meas : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B s (kolmogorovSemigroup A₀ B u f) x =
      kolmogorovSemigroup A₀ B (s + u) f x :=
  kolmogorovSemigroup_add_time hA₀ hB hs hu
    (integrable_bounded_kolmogorovMeasure hA₀ hB (s + u) hg_meas hb x)

private lemma integral_weighted_matrix_inner_eq_sum
    {μ : Measure (KolmogorovSpace m)} (M : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ)
    (w : KolmogorovSpace m → ℝ) (v : KolmogorovSpace m → KolmogorovSpace m)
    (hint : ∀ i j : KolmogorovIndex m,
      Integrable (fun y ↦ w y * ((v y).ofLp j * (v y).ofLp i)) μ) :
    ∫ y, w y * ⟪M.toEuclideanLin (v y), v y⟫_ℝ ∂μ =
      ∑ i : KolmogorovIndex m, ∑ j : KolmogorovIndex m,
        M i j * ∫ y, w y * ((v y).ofLp j * (v y).ofLp i) ∂μ := by
  have hexp (y : KolmogorovSpace m) : w y * ⟪M.toEuclideanLin (v y), v y⟫_ℝ =
      ∑ i, ∑ j, M i j * (w y * ((v y).ofLp j * (v y).ofLp i)) := by
    rw [inner_toEuclideanLin_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij i j := (hint i j).const_mul (M i j)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _


private lemma tendsto_kolmogorovCov_inner (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    {c t : ℝ} {ε : ℕ → ℝ} (hε : Tendsto (fun n : ℕ ↦ t - ε n) atTop (𝓝 t))
    (v : KolmogorovSpace m) :
    Tendsto (fun n : ℕ ↦ c * ⟪(kolmogorovCov A₀ B (t - ε n)).toEuclideanLin v, v⟫_ℝ) atTop
      (𝓝 (c * ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ)) := by
  have hcont : Continuous (fun s : ℝ ↦ c * ⟪(kolmogorovCov A₀ B s).toEuclideanLin v, v⟫_ℝ) := by
    simp_rw [inner_toEuclideanLin_eq_sum]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply_apply i j).comp (continuous_kolmogorovCov A₀ B)).mul continuous_const)
  exact hcont.continuousAt.tendsto.comp hε

private lemma tendsto_kolmogorovSemigroup_mul_log (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ) (x : KolmogorovSpace m)
    (hf_meas : AEStronglyMeasurable f (kolmogorovMeasure A₀ B t x))
    {M : ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_ub : ∀ y, f y ≤ M)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_le1 : ∀ n, δ n ≤ 1)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        kolmogorovSemigroup A₀ B t (fun y ↦ (f y + δ n) * Real.log (f y + δ n)) x) atTop
      (𝓝 (kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x)) := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  obtain ⟨B_ml, hB_ml⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Set.Icc (0 : ℝ) (M + 1)))
  simp_rw [kolmogorovSemigroup_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max 0 B_ml)
    (fun n ↦ (Real.continuous_mul_log.measurable.comp_aemeasurable
      (hf_meas.add aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun y ↦
      (hB_ml (f y + δ n) ⟨((hδ_pos n).trans_le (by linarith [hf_nn y])).le,
        by linarith [hf_ub y, hδ_le1 n]⟩).trans (le_max_right 0 B_ml))
    (ae_of_all _ fun y ↦ Real.continuous_mul_log.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add hδ_tend))


/-! ### 3. Theorem 3.1 (`\label{PI-3}`, `main.tex` lines 452–487) -/

/-- Reverse-time integral representation of the forward controllability covariance:
$(\mathcal{C}_{\mathrm{fwd}}(t))_{ij} =
\int_0^t (E(-(t - s)) A E(-(t - s))^*)_{ij} \, ds$. -/
theorem kolmogorovForwardCov_eq_integral_sub
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (t : ℝ) (i j : KolmogorovIndex m) :
    kolmogorovForwardCov A₀ B t i j = ∫ s in (0 : ℝ)..t,
      (kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-(t - s)))ᵀ) i j := by
  rw [kolmogorovForwardCov_apply]
  have h := intervalIntegral.integral_comp_sub_left
    (fun s ↦ (kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) i j)
    t (a := 0) (b := t)
  rw [sub_self, sub_zero] at h; exact h.symm

private lemma intervalIntegrable_semigroup_forward_mat
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ) (t : ℝ)
    (w : KolmogorovSpace m → ℝ) (v : KolmogorovSpace m → KolmogorovSpace m)
    (x : KolmogorovSpace m)
    (hint : ∀ i j : KolmogorovIndex m,
      Integrable (fun y ↦ w y * ((v y).ofLp j * (v y).ofLp i)) (kolmogorovMeasure A₀ B t x)) :
    IntervalIntegrable (fun s : ℝ ↦ kolmogorovSemigroup A₀ B t
      (fun y ↦ w y * ⟪(kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-(t - s)))ᵀ).toEuclideanLin (v y), v y⟫_ℝ) x) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, kolmogorovSemigroup A₀ B t
        (fun y ↦ w y * ⟪(kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ *
          (kolmogorovExp B (-(t - s)))ᵀ).toEuclideanLin (v y), v y⟫_ℝ) x) =
      kolmogorovSemigroup A₀ B t
        (fun y ↦ w y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin (v y), v y⟫_ℝ) x := by
  let Mat s := kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-(t - s)))ᵀ
  let c i j := ∫ y, w y * ((v y).ofLp j * (v y).ofLp i) ∂(kolmogorovMeasure A₀ B t x)
  have hMat_cont i j : Continuous (fun s : ℝ ↦ Mat s i j) :=
    (continuous_apply_apply i j).comp
      ((((continuous_kolmogorovExp B).comp (continuous_const.sub continuous_id).neg).mul
        continuous_const).mul
        ((continuous_kolmogorovExp B).comp
          (continuous_const.sub continuous_id).neg).matrix_transpose)
  have hrew s : kolmogorovSemigroup A₀ B t (fun y ↦ w y * ⟪(Mat s).toEuclideanLin (v y), v y⟫_ℝ) x =
      ∑ i, ∑ j, Mat s i j * c i j := by
    rw [kolmogorovSemigroup_apply]; exact integral_weighted_matrix_inner_eq_sum (Mat s) w v hint
  refine ⟨by
    rw [show (fun s ↦ kolmogorovSemigroup A₀ B t
      (fun y ↦ w y * ⟪(Mat s).toEuclideanLin (v y), v y⟫_ℝ) x) =
        fun s ↦ ∑ i, ∑ j, Mat s i j * c i j from funext hrew]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (hMat_cont i j).mul continuous_const).intervalIntegrable 0 t, ?_⟩
  rw [intervalIntegral.integral_congr (fun s _ ↦ hrew s),
    intervalIntegral.integral_finsetSum (f := fun i s ↦ ∑ j, Mat s i j * c i j) fun i _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦
        (hMat_cont i j).mul continuous_const).intervalIntegrable 0 t]
  have hsum_eq : ∑ i, ∫ s in (0 : ℝ)..t, ∑ j, Mat s i j * c i j =
      ∑ i, ∑ j, kolmogorovForwardCov A₀ B t i j * c i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_finsetSum (f := fun j s ↦ Mat s i j * c i j) fun j _ ↦
        ((hMat_cont i j).mul continuous_const).intervalIntegrable 0 t]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_mul_const, kolmogorovForwardCov_eq_integral_sub]
  rw [hsum_eq, kolmogorovSemigroup_apply]
  exact (integral_weighted_matrix_inner_eq_sum (kolmogorovForwardCov A₀ B t) w v hint).symm

private lemma continuous_kolmogorovExp_inner
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    (c : ℝ) (v : KolmogorovSpace m) :
    Continuous (fun s : ℝ ↦ c *
      ⟪(kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ).toEuclideanLin v,
        v⟫_ℝ) := by
  simp_rw [inner_toEuclideanLin_eq_sum]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply_apply i j).comp
      (((continuous_kolmogorovExp B).mul continuous_const).mul
        (continuous_kolmogorovExp B).matrix_transpose)).mul continuous_const)

private lemma integrable_weighted_grad_prod (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ)
    {w : KolmogorovSpace m → ℝ} {v : KolmogorovSpace m → KolmogorovSpace m}
    (hw_cont : Continuous w) (hv_cont : Continuous v)
    {Cw Cv : ℝ} (hCw : 0 ≤ Cw) (hCv : 0 ≤ Cv) (hw_bd : ∀ y, |w y| ≤ Cw) (hv_bd : ∀ y, ‖v y‖ ≤ Cv)
    (x : KolmogorovSpace m) (i j : KolmogorovIndex m) :
    Integrable (fun y ↦ w y * ((v y).ofLp j * (v y).ofLp i)) (kolmogorovMeasure A₀ B t x) :=
  integrable_bounded_kolmogorovMeasure hA₀ hB t
    (hw_cont.mul (((PiLp.continuous_apply 2 _ j).comp hv_cont).mul
      ((PiLp.continuous_apply 2 _ i).comp hv_cont))).aestronglyMeasurable
    (M := Cw * Cv ^ 2) (fun y ↦ by
      change |w y * ((v y).ofLp j * (v y).ofLp i)| ≤ Cw * Cv ^ 2
      rw [abs_mul, abs_mul, sq]
      have hc k : |(v y).ofLp k| ≤ Cv :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v y) k).trans (hv_bd y)
      exact mul_le_mul (hw_bd y) (mul_le_mul (hc j) (hc i) (abs_nonneg _) hCv)
        (by positivity) hCw) x

private lemma continuous_and_bound_kolmogorovGamma (hA₀ : A₀.PosDef)
    {g : KolmogorovSpace m → ℝ} (hg : ContDiff ℝ 1 g) {K : ℝ≥0} (hlip : LipschitzWith K g) :
    Continuous (kolmogorovGamma A₀ g) ∧
      ∀ y, |kolmogorovGamma A₀ g y| ≤
        (1 / 2 : ℝ) * ‖A₀.toEuclideanLin.toContinuousLinearMap‖ * (K : ℝ) ^ 2 := by
  refine ⟨by
    have hrew : kolmogorovGamma A₀ g = fun y ↦ (1 / 2 : ℝ) *
        ⟪A₀.toEuclideanLin (kolmogorovBlock 0 (gradient g y)),
          kolmogorovBlock 0 (gradient g y)⟫_ℝ := funext fun y ↦ by
      rw [kolmogorovGamma_apply, kolmogorovNormA0Sq_apply, kolmogorovBlockGrad_apply]
    rw [hrew]
    have hbc := (kolmogorovBlock 0).continuous.comp (continuous_gradient_of_contDiff hg)
    exact continuous_const.mul
      ((A₀.toEuclideanLin.continuous_of_finiteDimensional.comp hbc).inner hbc),
    fun y ↦ ?_⟩
  rw [abs_of_nonneg (kolmogorovGamma_nonneg hA₀.posSemidef _ _),
    kolmogorovGamma_apply, kolmogorovNormA0Sq_apply, kolmogorovBlockGrad_apply]
  have hn := (norm_kolmogorovBlock_le 0 _).trans (norm_gradient_le_of_lipschitz hlip y)
  linarith [(le_abs_self _).trans (inner_matrix_le_opNorm_mul A₀ K.coe_nonneg hn)]

private lemma tendsto_sub_div_add_two (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t - t / (n + 2 : ℝ)) atTop (𝓝 t) := by
  simpa only [sub_zero] using tendsto_const_nhds.sub
    (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))

private lemma tendsto_one_div_add_one :
    Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Theorem 3.1 (Right Poincaré inequality)** (`PI-3`, `\eqref{PI-0-3}`, `main.tex` line 455):
for $t \ge 0$ and any bounded globally Lipschitz $C^1$ observable $f$,
$P_t(f^2)(x) - (P_t f(x))^2 \le P_t(\langle C_{\mathrm{fwd}}(t) \nabla f, \nabla f \rangle)(x)$. -/
theorem theorem_3_1_poincare_right (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 ≤
      kolmogorovSemigroup A₀ B t
        (fun y ↦ ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin (gradient f y), gradient f y⟫_ℝ)
        x := by
  rw [poincare_semigroup_interpolation hA₀ hB ht hf.continuous hb x,
    ← intervalIntegral.integral_const_mul]
  have hgc := continuous_gradient_of_contDiff hf
  have hgb := norm_gradient_le_of_lipschitz hlip
  obtain ⟨hPtQ_int, hswap⟩ :=
    intervalIntegrable_semigroup_forward_mat A₀ B t (fun _ ↦ 1) (gradient f)
    x (integrable_weighted_grad_prod hA₀ hB t continuous_const hgc zero_le_one K.coe_nonneg
      (fun _ ↦ by norm_num) hgb x)
  simp only [one_mul] at hPtQ_int hswap
  refine (intervalIntegral.integral_mono_on ht
    (intervalIntegrable_poincare_interpolation hA₀ hB ht hf.continuous hb x)
    hPtQ_int fun s hs ↦ ?_).trans_eq hswap
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  obtain ⟨K_ts, hlip_ts⟩ := lipschitzWith_kolmogorovSemigroup_of_le hA₀ hB hts hf.continuous hlip hb
  obtain ⟨hgc_ts, hgb_ts⟩ := continuous_and_bound_kolmogorovGamma hA₀
    (contDiff_one_kolmogorovSemigroup_of_le hA₀ hB hts hf hb) hlip_ts
  let Mat := kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-(t - s)))ᵀ
  have hQc : Continuous (fun y ↦ ⟪Mat.toEuclideanLin (gradient f y), gradient f y⟫_ℝ) :=
    (Mat.toEuclideanLin.continuous_of_finiteDimensional.comp hgc).inner hgc
  have hQb y : |⟪Mat.toEuclideanLin (gradient f y), gradient f y⟫_ℝ| ≤
      ‖Mat.toEuclideanLin.toContinuousLinearMap‖ * (K : ℝ) ^ 2 :=
    inner_matrix_le_opNorm_mul Mat K.coe_nonneg (hgb y)
  have h1_int : Integrable
      (fun y ↦ 2 * kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y)
      (kolmogorovMeasure A₀ B s x) :=
    integrable_bounded_kolmogorovMeasure hA₀ hB s
      (continuous_const.mul hgc_ts).aestronglyMeasurable
      (M := 2 * ((1 / 2 : ℝ) * ‖A₀.toEuclideanLin.toContinuousLinearMap‖ * (K_ts : ℝ) ^ 2))
      (fun y ↦ by
        change |2 * kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y| ≤ _
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hgb_ts y) (by norm_num)) x
  have h1 := kolmogorovSemigroup_mono (A₀ := A₀) (B := B) h1_int
    (integrable_bounded_kolmogorovMeasure hA₀ hB s
      (continuous_kolmogorovSemigroup_of_le hA₀ hB hts hQc hQb).aestronglyMeasurable
      (fun y ↦ abs_kolmogorovSemigroup_le hA₀ hB hQb) x)
    (corollary_2_7_bakryEmery_right hA₀ hB hts hf hlip)
  rw [kolmogorovSemigroup_const_mul] at h1
  have h2 := kolmogorovSemigroup_add_time_of_bounded hA₀ hB hs.1 hts hQc.aestronglyMeasurable hQb x
  rw [add_sub_cancel] at h2; exact h1.trans_eq h2

private lemma poincare_reverse_smooth (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    ⟪(kolmogorovCov A₀ B t).toEuclideanLin (gradient (kolmogorovSemigroup A₀ B t f) x),
      gradient (kolmogorovSemigroup A₀ B t f) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 := by
  rw [poincare_semigroup_interpolation hA₀ hB ht hf.continuous hb x,
    ← intervalIntegral.integral_const_mul, inner_kolmogorovCov_eq_integral]
  have hcont := continuous_kolmogorovExp_inner A₀ B 1 (gradient (kolmogorovSemigroup A₀ B t f) x)
  simp only [one_mul] at hcont
  refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
    (intervalIntegrable_poincare_interpolation hA₀ hB ht hf.continuous hb x) fun s hs ↦ ?_
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  obtain ⟨_, hlip_ts⟩ := lipschitzWith_kolmogorovSemigroup_of_le hA₀ hB hts hf.continuous hlip hb
  have hsem_eq : kolmogorovSemigroup A₀ B s (kolmogorovSemigroup A₀ B (t - s) f) =
      kolmogorovSemigroup A₀ B t f := funext fun y ↦ by
    have h := kolmogorovSemigroup_add_time_of_bounded hA₀ hB hs.1 hts
      hf.continuous.aestronglyMeasurable hb y
    rwa [add_sub_cancel] at h
  have hbe := corollary_2_7_bakryEmery_reverse hA₀ hB hs.1
    (contDiff_one_kolmogorovSemigroup_of_le hA₀ hB hts hf hb) hlip_ts x
  rwa [hsem_eq] at hbe

/-- **Theorem 3.1 (Reverse Poincaré inequality)** (`PI-3`, `\eqref{RPI-0-3}`, `main.tex` line 459):
for $t > 0$ and any bounded measurable observable $f$,
$\langle \mathcal{C}(t) \nabla P_t f(x), \nabla P_t f(x) \rangle \le P_t(f^2)(x) - (P_t f(x))^2$. -/
theorem theorem_3_1_poincare_reverse (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    ⟪(kolmogorovCov A₀ B t).toEuclideanLin (gradient (kolmogorovSemigroup A₀ B t f) x),
      gradient (kolmogorovSemigroup A₀ B t f) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 := by
  let ε (n : ℕ) : ℝ := t / (n + 2 : ℝ)
  have hbound (n : ℕ) :
      1 * ⟪(kolmogorovCov A₀ B (t - ε n)).toEuclideanLin
            (gradient (kolmogorovSemigroup A₀ B t f) x),
          gradient (kolmogorovSemigroup A₀ B t f) x⟫_ℝ ≤
        kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x -
          (kolmogorovSemigroup A₀ B t f x) ^ 2 := by
    rw [one_mul]; set g := kolmogorovSemigroup A₀ B (ε n) f
    have hε_pos : 0 < ε n := div_pos ht (by positivity)
    have hε_lt : ε n < t := div_lt_self ht (by linarith)
    have hg_cd : ContDiff ℝ 1 g := (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos hf_meas
      ((abs_nonneg (f 0)).trans (hb 0)) hb).of_le (by simp)
    obtain ⟨_, hlip_n⟩ := lipschitzWith_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos hf_meas hb
    have hg_bd y : |g y| ≤ M := abs_kolmogorovSemigroup_le hA₀ hB hb
    have hrev := poincare_reverse_smooth hA₀ hB (sub_nonneg.mpr hε_lt.le) hg_cd hlip_n hg_bd x
    have hP_eq : kolmogorovSemigroup A₀ B (t - ε n) g = kolmogorovSemigroup A₀ B t f :=
      funext fun y ↦ by
        have h := kolmogorovSemigroup_add_time_of_bounded hA₀ hB (sub_nonneg.mpr hε_lt.le)
          hε_pos.le hf_meas hb y
        rwa [sub_add_cancel] at h
    have hf2_bd y : |(f y) ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
    have hPf2_cont := (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos (hf_meas.pow 2)
      (sq_nonneg M) hf2_bd).continuous
    have hmono : kolmogorovSemigroup A₀ B (t - ε n) (fun y ↦ (g y) ^ 2) x ≤
        kolmogorovSemigroup A₀ B (t - ε n)
          (kolmogorovSemigroup A₀ B (ε n) (fun y ↦ (f y) ^ 2)) x :=
      kolmogorovSemigroup_mono (A₀ := A₀) (B := B)
        (integrable_bounded_kolmogorovMeasure hA₀ hB (t - ε n)
          (hg_cd.continuous.pow 2).aestronglyMeasurable
          (fun y ↦ by simp only [Pi.pow_apply, abs_pow]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd y) 2) x)
        (integrable_bounded_kolmogorovMeasure hA₀ hB (t - ε n) hPf2_cont.aestronglyMeasurable
          (fun _ ↦ abs_kolmogorovSemigroup_le hA₀ hB hf2_bd) x)
        fun y ↦ sq_kolmogorovSemigroup_le hA₀ hB
          (integrable_bounded_kolmogorovMeasure hA₀ hB (ε n) hf_meas hb y)
          (integrable_bounded_kolmogorovMeasure hA₀ hB (ε n) (hf_meas.pow 2) hf2_bd y)
    have hadd : kolmogorovSemigroup A₀ B (t - ε n)
          (kolmogorovSemigroup A₀ B (ε n) (fun y ↦ (f y) ^ 2)) x =
        kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x := by
      have h := kolmogorovSemigroup_add_time_of_bounded hA₀ hB (sub_nonneg.mpr hε_lt.le) hε_pos.le
        (hf_meas.pow 2) hf2_bd x
      rwa [sub_add_cancel] at h
    rw [hP_eq] at hrev; linarith
  simpa only [one_mul] using le_of_tendsto
    (tendsto_kolmogorovCov_inner A₀ B (c := 1) (tendsto_sub_div_add_two t)
      (gradient (kolmogorovSemigroup A₀ B t f) x)) (Eventually.of_forall hbound)

/-- **Theorem 3.1 (Repaired right block-sum Poincaré inequality)** (`main.tex`, lines 480–481,
restoring the square `kolmogorovNormA0Sq A₀` on the diagonal terms — Erratum 3). -/
theorem poincare_right_block_sum (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 ≤
      (∑ k : Fin (r + 1),
        t ^ (2 * (k : ℕ) + 1) / (((k : ℕ).factorial : ℝ) ^ 2 * (2 * (k : ℕ) + 1 : ℝ)) *
          kolmogorovSemigroup A₀ B t (fun y ↦ kolmogorovNormA0Sq A₀
            ((kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) x) +
      2 * ∑ k₁ : Fin (r + 1), ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
        t ^ ((k₁ : ℕ) + (k₂ : ℕ) + 1) /
          (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ) *
            ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ)) *
          kolmogorovSemigroup A₀ B t (fun y ↦ ⟪A₀.toEuclideanLin
            ((kolmogorovBlockProd B k₁).toEuclideanLin (kolmogorovBlockGrad k₁ f y)),
            (kolmogorovBlockProd B k₂).toEuclideanLin (kolmogorovBlockGrad k₂ f y)⟫_ℝ) x := by
  have hA₀_symm : A₀.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA₀.isHermitian
  let blk (k : Fin (r + 1)) (y : KolmogorovSpace m) :=
    (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y)
  let A₀L := A₀.toEuclideanLin.toContinuousLinearMap
  have hblk_cont k : Continuous (blk k) := by
    have h1 := (kolmogorovBlockProd B k).toEuclideanLin.continuous_of_finiteDimensional.comp
      ((kolmogorovBlock k).continuous.comp (continuous_gradient_of_contDiff hf))
    exact h1.congr fun y ↦ by simp only [Function.comp_apply, blk, kolmogorovBlockGrad_apply]
  have hblk_bd k : ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ y, ‖blk k y‖ ≤ C_k := by
    let Lk := (kolmogorovBlockProd B k).toEuclideanLin.toContinuousLinearMap
    refine ⟨‖Lk‖ * (K : ℝ), by positivity, fun y ↦ ?_⟩
    dsimp only [blk]; rw [kolmogorovBlockGrad_apply]
    exact (Lk.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_kolmogorovBlock_le k _).trans (norm_gradient_le_of_lipschitz hlip y)) (norm_nonneg _))
  have hint_inner k₁ k₂ : Integrable (fun y ↦ ⟪A₀.toEuclideanLin (blk k₁ y), blk k₂ y⟫_ℝ)
      (kolmogorovMeasure A₀ B t x) := by
    obtain ⟨C₁, _, hC₁⟩ := hblk_bd k₁; obtain ⟨C₂, _, hC₂⟩ := hblk_bd k₂
    refine integrable_bounded_kolmogorovMeasure hA₀ hB t
      ((A₀L.continuous.comp (hblk_cont k₁)).inner (hblk_cont k₂)).aestronglyMeasurable
      (M := ‖A₀L‖ * C₁ * C₂) (fun y ↦ ?_) x
    calc |⟪A₀L (blk k₁ y), blk k₂ y⟫_ℝ|
        ≤ ‖A₀L (blk k₁ y)‖ * ‖blk k₂ y‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A₀L‖ * C₁) * C₂ := mul_le_mul ((A₀L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC₁ y) (norm_nonneg _))) (hC₂ y)
          (norm_nonneg _) (by positivity)
      _ = ‖A₀L‖ * C₁ * C₂ := by ring
  have hint_diag k c : Integrable (fun y ↦ c * kolmogorovNormA0Sq A₀ (blk k y))
      (kolmogorovMeasure A₀ B t x) := by
    simp_rw [kolmogorovNormA0Sq_apply]; exact (hint_inner k k).const_mul c
  refine (theorem_3_1_poincare_right hA₀ hB ht hf hlip hb x).trans_eq ?_
  rw [kolmogorovSemigroup_apply]
  have hexp y := inner_kolmogorovForwardCov_eq_block_sum (B := B) hA₀_symm t (gradient f y)
  simp_rw [← kolmogorovBlockGrad_apply] at hexp; simp_rw [hexp]
  rw [integral_add (integrable_finsetSum Finset.univ fun k _ ↦ hint_diag k _)
      ((integrable_finsetSum Finset.univ fun k₁ _ ↦
        integrable_finsetSum _ fun k₂ _ ↦ (hint_inner k₁ k₂).const_mul _).const_mul 2),
    integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_diag k _,
    integral_finsetSum Finset.univ fun k₁ _ ↦
      integrable_finsetSum _ fun k₂ _ ↦ (hint_inner k₁ k₂).const_mul _]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, ← kolmogorovSemigroup_apply]
  · congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ (hint_inner k₁ k₂).const_mul _]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [integral_const_mul, ← kolmogorovSemigroup_apply]

/-- **Theorem 3.1 (Repaired reverse block-sum Poincaré inequality)** (`main.tex`, lines 485–486,
restoring the square `kolmogorovNormA0Sq A₀` on the diagonal terms — Erratum 4). -/
theorem poincare_reverse_block_sum (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    (x : KolmogorovSpace m) :
    (∑ k : Fin (r + 1),
      t ^ (2 * (k : ℕ) + 1) / (((k : ℕ).factorial : ℝ) ^ 2 * (2 * (k : ℕ) + 1 : ℝ)) *
        kolmogorovNormA0Sq A₀ ((kolmogorovBlockProd B k).toEuclideanLin
          (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B t f) x))) +
    2 * ∑ k₁ : Fin (r + 1), ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
      (-1 : ℝ) ^ ((k₁ : ℕ) + (k₂ : ℕ)) * t ^ ((k₁ : ℕ) + (k₂ : ℕ) + 1) /
        (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ) *
          ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ)) *
        ⟪A₀.toEuclideanLin ((kolmogorovBlockProd B k₁).toEuclideanLin
          (kolmogorovBlockGrad k₁ (kolmogorovSemigroup A₀ B t f) x)),
          (kolmogorovBlockProd B k₂).toEuclideanLin
            (kolmogorovBlockGrad k₂ (kolmogorovSemigroup A₀ B t f) x)⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 := by
  have hA₀_symm : A₀.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA₀.isHermitian
  have hrev := theorem_3_1_poincare_reverse hA₀ hB ht hf_meas hb x
  rw [inner_kolmogorovCov_eq_block_sum (B := B) hA₀_symm t
    (gradient (kolmogorovSemigroup A₀ B t f) x)] at hrev
  simpa only [← kolmogorovBlockGrad_apply] using hrev

/-! ### 4. Theorem 3.2 (`\label{thm-LSI-3}`, `main.tex` lines 491–519) -/

/-- **Theorem 3.2 (Right logarithmic Sobolev inequality, uniformly positive $C^1$)**
(`thm-LSI-3`, `\eqref{LSI-0-3}`, `main.tex` line 494): for $t \ge 0$ and any uniformly positive
bounded globally Lipschitz $C^1$ observable $f$,
$P_t(f \ln f)(x) - P_t f(x) \ln P_t f(x) \le
\frac{1}{2} P_t(f \langle \mathcal{C}_{\mathrm{fwd}}(t) \nabla \ln f, \nabla \ln f \rangle)(x)$. -/
theorem theorem_3_2_logSobolev_right_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {δ M : ℝ} (hδ : 0 < δ)
    (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) ≤
      (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
          (gradient (fun z ↦ Real.log (f z)) y),
          gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  rw [logSobolev_semigroup_interpolation hA₀ hB ht hf.continuous hδ hf_lb hf_ub x]
  have hf_pos y : 0 < f y := hδ.trans_le (hf_lb y)
  have hM_bd y : |f y| ≤ max |δ| |M| := abs_le_max_abs_of_Icc (hf_lb y) (hf_ub y)
  have hlog_grad_cont : Continuous (fun y ↦ gradient (fun z ↦ Real.log (f z)) y) := by
    rw [show (fun y ↦ gradient (fun z ↦ Real.log (f z)) y) = fun y ↦ (f y)⁻¹ • gradient f y from
      funext fun y ↦ gradient_log_comp (hf.differentiable one_ne_zero y) (hf_pos y)]
    exact (hf.continuous.inv₀ fun y ↦ (hf_pos y).ne').smul (continuous_gradient_of_contDiff hf)
  have hlog_grad_bd y : ‖gradient (fun z ↦ Real.log (f z)) y‖ ≤ (K : ℝ) / δ := by
    rw [gradient_log_comp (hf.differentiable one_ne_zero y) (hf_pos y), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hf_pos y)), inv_mul_eq_div]
    exact div_le_div₀ K.coe_nonneg (norm_gradient_le_of_lipschitz hlip y) hδ (hf_lb y)
  obtain ⟨hPtQ_int, hswap⟩ := intervalIntegrable_semigroup_forward_mat A₀ B t f
    (fun y ↦ gradient (fun z ↦ Real.log (f z)) y) x
    (integrable_weighted_grad_prod hA₀ hB t hf.continuous hlog_grad_cont
      (by positivity) (by positivity) hM_bd hlog_grad_bd x)
  have hle := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_logSobolev_interpolation hA₀ hB ht hf.continuous hδ hf_lb hf_ub x)
    (hPtQ_int.const_mul (1 / 2 : ℝ)) fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hcd := contDiff_one_kolmogorovSemigroup_of_le hA₀ hB hts hf hM_bd
    obtain ⟨K_ts, hlip_ts⟩ :=
      lipschitzWith_kolmogorovSemigroup_of_le hA₀ hB hts hf.continuous hlip hM_bd
    obtain ⟨hgc_ts, hgb_ts⟩ := continuous_and_bound_kolmogorovGamma hA₀ hcd hlip_ts
    have hts_lb y : δ ≤ kolmogorovSemigroup A₀ B (t - s) f y :=
      (kolmogorovSemigroup_range_Icc hA₀ hB (t - s) hf.continuous.aestronglyMeasurable
        hf_lb hf_ub y).1
    have hts_pos y : 0 < kolmogorovSemigroup A₀ B (t - s) f y := hδ.trans_le (hts_lb y)
    have hrew : (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
          kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) =
        fun y ↦ (kolmogorovSemigroup A₀ B (t - s) f y)⁻¹ *
          kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y := funext fun y ↦
      kolmogorovGamma_log_comp (hcd.differentiable one_ne_zero y) (hts_pos y)
    have hlhs_cont : Continuous (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
        kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) := by
      rw [hrew]; exact (hcd.continuous.inv₀ fun y ↦ (hts_pos y).ne').mul hgc_ts
    have hlhs_bd y : |kolmogorovSemigroup A₀ B (t - s) f y *
          kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y| ≤
          ((1 / 2 : ℝ) * ‖A₀.toEuclideanLin.toContinuousLinearMap‖ * (K_ts : ℝ) ^ 2) / δ := by
      rw [congrFun hrew y, abs_mul, abs_of_pos (inv_pos.mpr (hts_pos y)), inv_mul_eq_div]
      exact div_le_div₀ (by positivity) (hgb_ts y) hδ (hts_lb y)
    let Mat := kolmogorovExp B (-(t - s)) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-(t - s)))ᵀ
    let Q y := f y * ⟪Mat.toEuclideanLin (gradient (fun z ↦ Real.log (f z)) y),
      gradient (fun z ↦ Real.log (f z)) y⟫_ℝ
    have hQc : Continuous Q := hf.continuous.mul
      ((Mat.toEuclideanLin.continuous_of_finiteDimensional.comp hlog_grad_cont).inner
        hlog_grad_cont)
    have hQb y : |Q y| ≤ ‖Mat.toEuclideanLin.toContinuousLinearMap‖ * (K : ℝ) ^ 2 / δ := by
      dsimp only [Q]
      rw [inner_matrix_log_comp (hf.differentiable one_ne_zero y) (hf_pos y), abs_mul,
        abs_of_pos (inv_pos.mpr (hf_pos y)), inv_mul_eq_div]
      exact div_le_div₀ (by positivity)
        (inner_matrix_le_opNorm_mul Mat K.coe_nonneg (norm_gradient_le_of_lipschitz hlip y))
        hδ (hf_lb y)
    have hP_int : Integrable (fun y ↦ (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B (t - s) Q y)
        (kolmogorovMeasure A₀ B s x) :=
      integrable_bounded_kolmogorovMeasure hA₀ hB s
        (continuous_const.mul (continuous_kolmogorovSemigroup_of_le hA₀ hB hts hQc
          hQb)).aestronglyMeasurable
        (M := (1 / 2 : ℝ) * (‖Mat.toEuclideanLin.toContinuousLinearMap‖ * (K : ℝ) ^ 2 / δ))
        (fun y ↦ by
          change |(1 / 2 : ℝ) * kolmogorovSemigroup A₀ B (t - s) Q y| ≤ _
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_left (abs_kolmogorovSemigroup_le hA₀ hB hQb) (by norm_num)) x
    have h1 := kolmogorovSemigroup_mono (A₀ := A₀) (B := B)
      (integrable_bounded_kolmogorovMeasure hA₀ hB s hlhs_cont.aestronglyMeasurable hlhs_bd x)
      hP_int fun y ↦ by
        linarith [corollary_2_10_bakryEmery_log_right_of_pos_lower_bound
          hA₀ hB hts hf hlip hδ hf_lb y]
    rw [kolmogorovSemigroup_const_mul] at h1
    have h2 :=
      kolmogorovSemigroup_add_time_of_bounded hA₀ hB hs.1 hts hQc.aestronglyMeasurable hQb x
    rw [add_sub_cancel] at h2; exact h1.trans_eq (by rw [h2])
  rw [intervalIntegral.integral_const_mul] at hle
  exact hle.trans_eq (congrArg ((1 / 2 : ℝ) * ·) hswap)

/-- **Theorem 3.2 (Right logarithmic Sobolev inequality, `ℝ≥0∞` form)** (`thm-LSI-3`,
`\eqref{LSI-0-3}`, `main.tex` line 494): unconditional extended-real logarithmic Sobolev inequality
for all positive bounded globally Lipschitz $C^1$ observables. -/
theorem theorem_3_2_logSobolev_right_ennreal (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f)
    {M : ℝ} (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m) :
    ENNReal.ofReal (kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x)) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * kolmogorovSemigroupENNReal A₀ B t
        (fun y ↦ ENNReal.ofReal (f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
          (gradient (fun z ↦ Real.log (f z)) y),
          gradient (fun z ↦ Real.log (f z)) y⟫_ℝ)) x := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ_pos n : 0 < δ n := div_pos zero_lt_one (by positivity)
  let fn (n : ℕ) (y : KolmogorovSpace m) : ℝ := f y + δ n
  let Q (g : KolmogorovSpace m → ℝ) y := g y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
    (gradient (fun z ↦ Real.log (g z)) y), gradient (fun z ↦ Real.log (g z)) y⟫_ℝ
  have hfn_bound (n : ℕ) :
      ENNReal.ofReal (kolmogorovSemigroup A₀ B t (fun y ↦ fn n y * Real.log (fn n y)) x -
          kolmogorovSemigroup A₀ B t (fn n) x * Real.log (kolmogorovSemigroup A₀ B t (fn n) x)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) *
          kolmogorovSemigroupENNReal A₀ B t (fun y ↦ ENNReal.ofReal (Q f y)) x := by
    have hfn_cd : ContDiff ℝ 1 (fn n) := hf.add contDiff_const
    have hfn_lip : LipschitzWith K (fn n) := lipschitzWith_iff_dist_le_mul.mpr fun y z ↦ by
      simpa [fn, Real.dist_eq] using hlip.dist_le_mul y z
    have hfn_lb y : δ n ≤ fn n y := by dsimp [fn]; linarith [hf_pos y]
    have hfn_pos y : 0 < fn n y := (hδ_pos n).trans_le (hfn_lb y)
    have hls := theorem_3_2_logSobolev_right_of_pos_lower_bound hA₀ hB ht hfn_cd hfn_lip
      (hδ_pos n) hfn_lb (M := M + δ n) (fun y ↦ by dsimp [fn]; linarith [hf_ub y]) x
    have hfn_rew y : Q (fn n) y =
        (fn n y)⁻¹ *
          ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin (gradient f y), gradient f y⟫_ℝ := by
      dsimp only [Q]
      rw [inner_matrix_log_comp (hfn_cd.differentiable one_ne_zero y) (hfn_pos y), gradient,
        show fderiv ℝ (fn n) y = fderiv ℝ f y from fderiv_add_const (δ n), ← gradient]
    have hC_cont : Continuous (Q (fn n)) := by
      rw [funext hfn_rew]
      have hgc := continuous_gradient_of_contDiff hf
      exact (hfn_cd.continuous.inv₀ fun y ↦ (hfn_pos y).ne').mul
        (((kolmogorovForwardCov A₀ B t).toEuclideanLin.continuous_of_finiteDimensional.comp
          hgc).inner hgc)
    have hC_bd y : |Q (fn n) y| ≤
        ‖(kolmogorovForwardCov A₀ B t).toEuclideanLin.toContinuousLinearMap‖ *
          (K : ℝ) ^ 2 / δ n := by
      rw [hfn_rew, abs_mul, abs_of_pos (inv_pos.mpr (hfn_pos y)), inv_mul_eq_div]
      exact div_le_div₀ (by positivity) (inner_matrix_le_opNorm_mul (kolmogorovForwardCov A₀ B t)
        K.coe_nonneg (norm_gradient_le_of_lipschitz hlip y)) (hδ_pos n) (hfn_lb y)
    have hC_nn y : 0 ≤ Q (fn n) y :=
      mul_nonneg (hfn_pos y).le (inner_kolmogorovForwardCov_nonneg hA₀.posSemidef B ht _)
    have henn := ENNReal.ofReal_le_ofReal hls
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _ hC_nn
        (integrable_bounded_kolmogorovMeasure hA₀ hB t
          hC_cont.aestronglyMeasurable hC_bd x)] at henn
    refine henn.trans (mul_le_mul_right ?_ _)
    simp_rw [kolmogorovSemigroupENNReal_apply]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hfn_rew]; dsimp only [Q]
    rw [inner_matrix_log_comp (hf.differentiable one_ne_zero y) (hf_pos y)]
    refine mul_le_mul_of_nonneg_right ?_
      (inner_kolmogorovForwardCov_nonneg hA₀.posSemidef B ht (gradient f y))
    rw [inv_le_inv₀ (hfn_pos y) (hf_pos y)]; dsimp [fn]; linarith [hδ_pos n]
  have h_num_tend := tendsto_kolmogorovSemigroup_mul_log hA₀ hB t x
    hf.continuous.aestronglyMeasurable
    (fun y ↦ (hf_pos y).le) hf_ub hδ_pos (fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity))
    tendsto_one_div_add_one
  have h_ptf_tend : Tendsto (fun n ↦ kolmogorovSemigroup A₀ B t (fn n) x) atTop
      (𝓝 (kolmogorovSemigroup A₀ B t f x)) := by
    have hfn_eq n : kolmogorovSemigroup A₀ B t (fn n) x = kolmogorovSemigroup A₀ B t f x + δ n := by
      have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
      have hf_int := integrable_bounded_kolmogorovMeasure hA₀ hB t
        hf.continuous.aestronglyMeasurable (fun y ↦ by rw [abs_of_pos (hf_pos y)]; exact hf_ub y) x
      dsimp only [fn]
      rw [kolmogorovSemigroup_add (A₀ := A₀) (B := B) hf_int (integrable_const _),
        kolmogorovSemigroup_const hA₀ hB]
    simp_rw [hfn_eq]; simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_one
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (h_num_tend.sub (Real.continuous_mul_log.continuousAt.tendsto.comp h_ptf_tend)))
    (Eventually.of_forall hfn_bound)

/-- **Theorem 3.2 (Right logarithmic Sobolev inequality, `ℝ`-valued form)** (`thm-LSI-3`,
`\eqref{LSI-0-3}`, `main.tex` line 494) under integrability of the right-hand side against
`kolmogorovMeasure A₀ B t x`. -/
theorem theorem_3_2_logSobolev_right (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hf_pos : ∀ y, 0 < f y) {K : ℝ≥0} (hlip : LipschitzWith K f)
    {M : ℝ} (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m)
    (hint : Integrable (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
      (gradient (fun z ↦ Real.log (f z)) y), gradient (fun z ↦ Real.log (f z)) y⟫_ℝ)
      (kolmogorovMeasure A₀ B t x)) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) ≤
      (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
          (gradient (fun z ↦ Real.log (f z)) y),
          gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  have hnn y : 0 ≤ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
      (gradient (fun z ↦ Real.log (f z)) y), gradient (fun z ↦ Real.log (f z)) y⟫_ℝ :=
    mul_nonneg (hf_pos y).le (inner_kolmogorovForwardCov_nonneg hA₀.posSemidef B ht _)
  have henn := theorem_3_2_logSobolev_right_ennreal hA₀ hB ht hf hf_pos hlip hf_ub x
  rw [kolmogorovSemigroupENNReal_eq_ofReal_of_integrable _ _ hnn hint,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at henn
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (kolmogorovSemigroup_nonneg _ _ hnn))).mp henn

/-- **Theorem 3.2 (Right logarithmic Sobolev inequality, $C^2$ bounded second derivative)**
(`thm-LSI-3`, `\eqref{LSI-0-3}`, `main.tex` line 492): unconditional `ℝ`-valued form for positive
bounded $C^2$ observables with bounded second Fréchet derivative, discharging global Lipschitz
regularity and right-hand-side integrability via `glaeser_inequality`. -/
theorem theorem_3_2_logSobolev_right_of_bounded_second_deriv (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ y, 0 < f y) {M M₂ : ℝ} (hf_ub : ∀ y, f y ≤ M)
    (hb2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) ≤
      (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t
        (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
          (gradient (fun z ↦ Real.log (f z)) y),
          gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) x := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb2 0)
  have hM_pos : 0 < M := (hf_pos 0).trans_le (hf_ub 0)
  have hglaeser y : ‖gradient f y‖ ^ 2 ≤ 2 * M₂ * f y :=
    glaeser_inequality hf (fun z ↦ (hf_pos z).le) hb2 y
  have hlip : LipschitzWith (Real.sqrt (2 * M₂ * M)).toNNReal f := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable two_ne_zero) fun y ↦ ?_
    change ‖fderiv ℝ f y‖ ≤ ((Real.sqrt (2 * M₂ * M)).toNNReal : ℝ)
    have hgn : ‖fderiv ℝ f y‖ = ‖gradient f y‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
    have hsq : ‖gradient f y‖ ^ 2 ≤ (Real.sqrt (2 * M₂ * M)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact (hglaeser y).trans (mul_le_mul_of_nonneg_left (hf_ub y) (by positivity))
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
    exact hgn ▸ hsr.trans (Real.le_coe_toNNReal _)
  have hint : Integrable (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
      (gradient (fun z ↦ Real.log (f z)) y), gradient (fun z ↦ Real.log (f z)) y⟫_ℝ)
      (kolmogorovMeasure A₀ B t x) := by
    let CfL := (kolmogorovForwardCov A₀ B t).toEuclideanLin.toContinuousLinearMap
    rw [show (fun y ↦ f y * ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin
          (gradient (fun z ↦ Real.log (f z)) y), gradient (fun z ↦ Real.log (f z)) y⟫_ℝ) =
        fun y ↦ (f y)⁻¹ * ⟪CfL (gradient f y), gradient f y⟫_ℝ from
      funext fun y ↦ inner_matrix_log_comp (hf.differentiable two_ne_zero y) (hf_pos y)]
    have hgc := continuous_gradient_of_contDiff (hf.of_le one_le_two)
    refine integrable_bounded_kolmogorovMeasure hA₀ hB t
      ((hf.continuous.inv₀ fun y ↦ (hf_pos y).ne').mul
        ((CfL.continuous.comp hgc).inner hgc)).aestronglyMeasurable
      (M := ‖CfL‖ * (2 * M₂)) (fun y ↦ ?_) x
    change |(f y)⁻¹ * ⟪CfL (gradient f y), gradient f y⟫_ℝ| ≤ ‖CfL‖ * (2 * M₂)
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hf_pos y)), inv_mul_eq_div, div_le_iff₀ (hf_pos y)]
    calc |⟪CfL (gradient f y), gradient f y⟫_ℝ|
        ≤ ‖CfL‖ * ‖gradient f y‖ ^ 2 :=
          inner_matrix_le_opNorm_mul (kolmogorovForwardCov A₀ B t) (norm_nonneg _) le_rfl
      _ ≤ ‖CfL‖ * (2 * M₂ * f y) := mul_le_mul_of_nonneg_left (hglaeser y) (norm_nonneg _)
      _ = ‖CfL‖ * (2 * M₂) * f y := by ring
  exact theorem_3_2_logSobolev_right hA₀ hB ht (hf.of_le one_le_two) hf_pos hlip hf_ub x hint

private lemma logSobolev_reverse_smooth (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    {K : ℝ≥0} (hlip : LipschitzWith K f) {δ M : ℝ} (hδ : 0 < δ)
    (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m) :
    (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) := by
  rw [logSobolev_semigroup_interpolation hA₀ hB ht hf.continuous hδ hf_lb hf_ub x,
    inner_kolmogorovCov_eq_integral, ← intervalIntegral.integral_const_mul]
  have hM_bd y : |f y| ≤ max |δ| |M| := abs_le_max_abs_of_Icc (hf_lb y) (hf_ub y)
  have hcont := continuous_kolmogorovExp_inner A₀ B ((1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x)
    (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)
  refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
    (intervalIntegrable_logSobolev_interpolation hA₀ hB ht hf.continuous hδ hf_lb hf_ub x)
    fun s hs ↦ ?_
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  obtain ⟨_, hlip_ts⟩ := lipschitzWith_kolmogorovSemigroup_of_le hA₀ hB hts hf.continuous hlip hM_bd
  have hsem_eq : kolmogorovSemigroup A₀ B s (kolmogorovSemigroup A₀ B (t - s) f) =
      kolmogorovSemigroup A₀ B t f := funext fun y ↦ by
    have h := kolmogorovSemigroup_add_time_of_bounded hA₀ hB hs.1 hts
      hf.continuous.aestronglyMeasurable hM_bd y
    rwa [add_sub_cancel] at h
  have hbe := corollary_2_10_bakryEmery_log_reverse_of_pos_lower_bound hA₀ hB hs.1
    (contDiff_one_kolmogorovSemigroup_of_le hA₀ hB hts hf hM_bd) hlip_ts hδ
    (fun y ↦ (kolmogorovSemigroup_range_Icc hA₀ hB (t - s) hf.continuous.aestronglyMeasurable
      hf_lb hf_ub y).1) x
  rw [hsem_eq] at hbe; linarith

private lemma logSobolev_reverse_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume) {δ M : ℝ} (hδ : 0 < δ)
    (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m) :
    (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) := by
  have hM_bd y : |f y| ≤ max |δ| |M| := abs_le_max_abs_of_Icc (hf_lb y) (hf_ub y)
  obtain ⟨B_ml, hB_ml⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Set.Icc (0 : ℝ) M))
  have hml_bd y : |f y * Real.log (f y)| ≤ max 0 B_ml :=
    Real.norm_eq_abs _ ▸
      (hB_ml (f y) ⟨(hδ.trans_le (hf_lb y)).le, hf_ub y⟩).trans (le_max_right 0 B_ml)
  have hml_meas : AEStronglyMeasurable (fun y ↦ f y * Real.log (f y)) volume :=
    (Real.continuous_mul_log.measurable.comp_aemeasurable hf_meas.aemeasurable).aestronglyMeasurable
  let ε (n : ℕ) : ℝ := t / (n + 2 : ℝ)
  have hbound (n : ℕ) :
      (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
          ⟪(kolmogorovCov A₀ B (t - ε n)).toEuclideanLin
              (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
            gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
        kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
          kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) := by
    set g := kolmogorovSemigroup A₀ B (ε n) f
    have hε_pos : 0 < ε n := div_pos ht (by positivity)
    have hε_lt : ε n < t := div_lt_self ht (by linarith)
    have hg_cd : ContDiff ℝ 1 g := (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos hf_meas
      (by positivity) hM_bd).of_le (by simp)
    obtain ⟨_, hlip_n⟩ := lipschitzWith_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos hf_meas hM_bd
    have hg_Icc y := kolmogorovSemigroup_range_Icc hA₀ hB (ε n) hf_meas hf_lb hf_ub y
    have hrev := logSobolev_reverse_smooth hA₀ hB (sub_nonneg.mpr hε_lt.le) hg_cd hlip_n hδ
      (fun y ↦ (hg_Icc y).1) (fun y ↦ (hg_Icc y).2) x
    have hP_eq : kolmogorovSemigroup A₀ B (t - ε n) g = kolmogorovSemigroup A₀ B t f :=
      funext fun y ↦ by
        have h := kolmogorovSemigroup_add_time_of_bounded hA₀ hB (sub_nonneg.mpr hε_lt.le)
          hε_pos.le hf_meas hM_bd y
        rwa [sub_add_cancel] at h
    have hjensen y :
        g y * Real.log (g y) ≤ kolmogorovSemigroup A₀ B (ε n) (fun z ↦ f z * Real.log (f z)) y := by
      have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB (ε n) y
      dsimp only [g]
      simpa only [kolmogorovSemigroup_apply] using
        Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn isClosed_Ici
          (ae_of_all _ fun z ↦ (hδ.trans_le (hf_lb z)).le)
          (integrable_bounded_kolmogorovMeasure hA₀ hB (ε n) hf_meas hM_bd y)
          (integrable_bounded_kolmogorovMeasure hA₀ hB (ε n) hml_meas hml_bd y)
    have hPml_cont := (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hε_pos hml_meas
      (le_max_left 0 B_ml) hml_bd).continuous
    have hmono : kolmogorovSemigroup A₀ B (t - ε n) (fun y ↦ g y * Real.log (g y)) x ≤
        kolmogorovSemigroup A₀ B (t - ε n)
          (kolmogorovSemigroup A₀ B (ε n) (fun y ↦ f y * Real.log (f y))) x :=
      kolmogorovSemigroup_mono (A₀ := A₀) (B := B)
        (integrable_bounded_kolmogorovMeasure hA₀ hB (t - ε n)
          (Real.continuous_mul_log.comp hg_cd.continuous).aestronglyMeasurable
          (fun y ↦ Real.norm_eq_abs _ ▸
            (hB_ml (g y) ⟨(hδ.trans_le (hg_Icc y).1).le, (hg_Icc y).2⟩).trans
              (le_max_right 0 B_ml)) x)
        (integrable_bounded_kolmogorovMeasure hA₀ hB (t - ε n) hPml_cont.aestronglyMeasurable
          (fun _ ↦ abs_kolmogorovSemigroup_le hA₀ hB hml_bd) x) hjensen
    have hadd := kolmogorovSemigroup_add_time_of_bounded hA₀ hB (sub_nonneg.mpr hε_lt.le) hε_pos.le
      hml_meas hml_bd x
    rw [sub_add_cancel] at hadd; rw [hP_eq] at hrev; linarith
  exact le_of_tendsto (tendsto_kolmogorovCov_inner A₀ B
    (c := (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x) (tendsto_sub_div_add_two t)
    (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) (Eventually.of_forall hbound)

/-- **Theorem 3.2 (Reverse logarithmic Sobolev inequality, nonnegative observables)** (`thm-LSI-3`,
`\eqref{RLSI-0-3}`, `main.tex` line 498): for $t > 0$ and any nonnegative bounded measurable
observable $f$ with $P_t f(x) > 0$,
$\frac{1}{2} P_t f(x) \langle \mathcal{C}(t) \nabla \ln P_t f(x), \nabla \ln P_t f(x) \rangle \le
P_t(f \ln f)(x) - P_t f(x) \ln P_t f(x)$. -/
theorem theorem_3_2_logSobolev_reverse_of_nonneg (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_ub : ∀ y, f y ≤ M) {x : KolmogorovSpace m}
    (hPtf_pos : 0 < kolmogorovSemigroup A₀ B t f x) :
    (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) := by
  have hf_abs y : |f y| ≤ M := by rw [abs_of_nonneg (hf_nn y)]; exact hf_ub y
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ_pos n : 0 < δ n := div_pos zero_lt_one (by positivity)
  let fn (n : ℕ) (y : KolmogorovSpace m) : ℝ := f y + δ n
  have hPtfn_eq n : kolmogorovSemigroup A₀ B t (fn n) =
      fun y ↦ kolmogorovSemigroup A₀ B t f y + δ n := funext fun y ↦ by
    have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t y
    dsimp only [fn]
    rw [kolmogorovSemigroup_add (A₀ := A₀) (B := B)
        (integrable_bounded_kolmogorovMeasure hA₀ hB t hf_meas hf_abs y) (integrable_const _),
      kolmogorovSemigroup_const hA₀ hB]
  have hPtf_cd : ContDiff ℝ 1 (kolmogorovSemigroup A₀ B t f) :=
    (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht hf_meas ((hf_nn 0).trans (hf_ub 0))
      hf_abs).of_le (by simp)
  have h_ptfn_tend : Tendsto (fun n ↦ kolmogorovSemigroup A₀ B t (fn n) x) atTop
      (𝓝 (kolmogorovSemigroup A₀ B t f x)) := by
    simp_rw [hPtfn_eq]; simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_one
  have h_loggrad_tend : Tendsto
      (fun n ↦ gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t (fn n) y)) x) atTop
      (𝓝 (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x)) := by
    have heq n : gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t (fn n) y)) x =
        (kolmogorovSemigroup A₀ B t (fn n) x)⁻¹ • gradient (kolmogorovSemigroup A₀ B t f) x := by
      have hcd_n : ContDiff ℝ 1 (kolmogorovSemigroup A₀ B t (fn n)) := by
        rw [hPtfn_eq n]; exact hPtf_cd.add contDiff_const
      rw [gradient_log_comp (hcd_n.differentiable one_ne_zero x)
        (by rw [hPtfn_eq n]; linarith [hδ_pos n]), hPtfn_eq n, gradient, fderiv_add_const (δ n),
        ← gradient]
    simp_rw [heq]; rw [gradient_log_comp (hPtf_cd.differentiable one_ne_zero x) hPtf_pos]
    exact (h_ptfn_tend.inv₀ hPtf_pos.ne').smul_const _
  have h_lhs_tend : Tendsto (fun n ↦
      (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t (fn n) x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t (fn n) y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t (fn n) y)) x⟫_ℝ) atTop
      (𝓝 ((1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ)) :=
    (tendsto_const_nhds.mul h_ptfn_tend).mul
      ((((kolmogorovCov A₀ B t).toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto
        |>.comp h_loggrad_tend).inner h_loggrad_tend)
  have h_num_tend := tendsto_kolmogorovSemigroup_mul_log hA₀ hB t x
    (hf_meas.mono_ac (by
      rw [kolmogorovMeasure_of_pos _ _ ht]; exact withDensity_absolutelyContinuous _ _))
    hf_nn hf_ub hδ_pos (fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity))
    tendsto_one_div_add_one
  exact le_of_tendsto_of_tendsto h_lhs_tend
    (h_num_tend.sub (Real.continuous_mul_log.continuousAt.tendsto.comp h_ptfn_tend))
    (Eventually.of_forall fun n ↦ logSobolev_reverse_of_pos_lower_bound hA₀ hB ht
      (hf_meas.add aestronglyMeasurable_const) (hδ_pos n)
      (fun y ↦ by dsimp [fn]; linarith [hf_nn y])
      (M := M + δ n) (fun y ↦ by dsimp [fn]; linarith [hf_ub y]) x)

/-- **Theorem 3.2 (Reverse logarithmic Sobolev inequality)** (`thm-LSI-3`, `\eqref{RLSI-0-3}`,
`main.tex` line 498): for $t > 0$ and any positive bounded measurable observable $f$,
$\frac{1}{2} P_t f(x) \langle \mathcal{C}(t) \nabla \ln P_t f(x), \nabla \ln P_t f(x) \rangle \le
P_t(f \ln f)(x) - P_t f(x) \ln P_t f(x)$. -/
theorem theorem_3_2_logSobolev_reverse (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume) (hf_pos : ∀ y, 0 < f y)
    {M : ℝ} (hf_ub : ∀ y, f y ≤ M) (x : KolmogorovSpace m) :
    (1 / 2 : ℝ) * kolmogorovSemigroup A₀ B t f x *
        ⟪(kolmogorovCov A₀ B t).toEuclideanLin
            (gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x),
          gradient (fun y ↦ Real.log (kolmogorovSemigroup A₀ B t f y)) x⟫_ℝ ≤
      kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) :=
  theorem_3_2_logSobolev_reverse_of_nonneg hA₀ hB ht hf_meas (fun y ↦ (hf_pos y).le) hf_ub
    (kolmogorovSemigroup_pos hA₀ hB (integrable_bounded_kolmogorovMeasure hA₀ hB t hf_meas
      (fun y ↦ by rw [abs_of_pos (hf_pos y)]; exact hf_ub y) x) hf_pos)

end FunctionalInequalities

end Papers.arxiv_2411_13788
