module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v1), https://arxiv.org/abs/2405.15415v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15415.Covariance

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.Matrix

/-!
# Bootstrap Covariance Estimation, Plug-In Optimal Tuning, and Tuned CPPI Algorithm

This module formalizes the empirical Hessian estimator, finite-index empirical covariance and
cross-covariance matrices, bootstrap unlabeled gradient covariance and out-of-bag cross-covariance
estimators, out-of-bag sample independence, plug-in optimal tuning estimator (with `[0, 1]`
clipping and scalar mean-estimation specialization), two-stage tuned CPPI algorithm, plug-in
consistency in probability, and a 2D intended-domain non-vacuity witness from Section IV-C and
Appendix A of Sifaou and Simeone, *Semi-Supervised Learning via Cross-Prediction-Powered Inference
for Wireless Systems* (`arXiv:2405.15415v1`), in Lean under standard Lean axioms.

## Main declarations

* `empiricalHessian`, `isHermitian_empiricalHessian`, `integral_empiricalHessian_apply`,
  `integral_empiricalHessian`, `tendsto_measureReal_empiricalHessian_sub_ge`: empirical Hessian
  estimator on labeled data, symmetry, fixed-parameter unbiasedness, and entrywise plug-in
  consistency in probability.
* `empiricalMean`, `empiricalCovMatrix`, `empiricalCrossCovMatrix`,
  `empiricalCrossCovMatrix_self_eq_empiricalCovMatrix`, `empiricalCrossCovMatrix_transpose`,
  `empiricalCrossCovMatrix_add_transpose`, `isHermitian_empiricalCovMatrix`,
  `posSemidef_empiricalCovMatrix`, `empiricalCrossCovMatrix_eq_sub_outer`: finite-index empirical
  first and second central moment matrices and outer-product centering identity.
* `bootstrapAvgPredictor`, `bootstrapUnlabeledGradCov`, `posSemidef_bootstrapUnlabeledGradCov`,
  `bootstrapOutOfBagPairs`, `bootstrapCrossGradCov`, `bootstrapCrossGradCov_add_transpose`,
  `indepFun_outOfBag_subsample`, `indepFun_outOfBag_sample`: bootstrap average predictor,
  unlabeled gradient covariance, out-of-bag cross-covariance, and out-of-bag independence.
* `lambdaHat`, `bootstrapLambdaHat`, `clippedLambdaHat`, `clippedBootstrapLambdaHat`,
  `bootstrapLambdaHatMean`, `bootstrapLambdaHat_mean_eq`, `IsAlgorithm1TunedCppi`,
  `IsClippedAlgorithm1TunedCppi`, `tendsto_measureReal_lambdaHat_sub_lambdaOpt_ge`,
  `tendsto_measureReal_clipUnit_lambdaHat_ge`, `exists_bootstrap_estimation_witness`: plug-in
  tuning estimators, mean-estimation reduction, two-stage tuned CPPI procedure, consistency in
  probability, and 2D non-vacuity witness.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v1`):

* Section IV-C (`\eqref{hessian_est}`, `\eqref{opt_lam_hat}`, line 594 `[0, 1]` clipping,
  `\eqref{opt_lam_mean}`, Algorithm `\ref{alg}` lines 608–622): `empiricalHessian`, `lambdaHat`,
  `bootstrapLambdaHat`, `clippedLambdaHat`, `clippedBootstrapLambdaHat`,
  `bootstrapLambdaHatMean`, `bootstrapLambdaHat_mean_eq`, `IsAlgorithm1TunedCppi`,
  `IsClippedAlgorithm1TunedCppi`, `tendsto_measureReal_lambdaHat_sub_lambdaOpt_ge`,
  `tendsto_measureReal_clipUnit_lambdaHat_ge`.
* Appendix A (`\label{appen_A}`, `\eqref{bootstrap_cov_unlabeled}`, `\eqref{bootstrap_cross_cov}`,
  lines 1907–1929; note that line 1914 writes `\frac{1}{b}\sum_{b=1}^B f^{(b)}(\tilde X_i)`, a
  minor typographical slip for `\frac{1}{B}\sum_{b=1}^B f^{(b)}(\tilde X_i)`): `empiricalMean`,
  `empiricalCovMatrix`, `empiricalCrossCovMatrix`, `bootstrapAvgPredictor`,
  `bootstrapUnlabeledGradCov`, `bootstrapOutOfBagPairs`, `bootstrapCrossGradCov`,
  `indepFun_outOfBag_subsample`, `indepFun_outOfBag_sample`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15415

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Empirical Hessian Estimator and Plug-In Consistency -/

section EmpiricalHessian

/-- Empirical Hessian estimator $\hat H_{\hat\theta} = n^{-1} \sum_{i=1}^n \nabla^2
\ell_{\hat\theta}(X_i, Y_i)$ computed on the labeled dataset. -/
def empiricalHessian {Θ 𝒳 𝒴 I₀ : Type*} {n : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (θ_hat : Θ) : Matrix I₀ I₀ ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, hessLoss θ_hat (X i) (Y i)

/-- Definitional expansion of `empiricalHessian`. -/
lemma empiricalHessian_def {Θ 𝒳 𝒴 I₀ : Type*} {n : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (θ_hat : Θ) :
    empiricalHessian hessLoss X Y θ_hat =
      (n : ℝ)⁻¹ • ∑ i : Fin n, hessLoss θ_hat (X i) (Y i) := by rfl

/-- Entrywise evaluation formula for `empiricalHessian`. -/
@[simp, grind =] lemma empiricalHessian_apply {Θ 𝒳 𝒴 I₀ : Type*} {n : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (θ_hat : Θ) (j k : I₀) :
    empiricalHessian hessLoss X Y θ_hat j k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, hessLoss θ_hat (X i) (Y i) j k := by
  simp [empiricalHessian, Matrix.sum_apply]

/-- `empiricalHessian` is symmetric (`IsHermitian`) whenever each sample Hessian is symmetric. -/
theorem isHermitian_empiricalHessian {Θ 𝒳 𝒴 I₀ : Type*} {n : ℕ}
    {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {X : Fin n → 𝒳} {Y : Fin n → 𝒴} {θ_hat : Θ}
    (hH : ∀ x y, (hessLoss θ_hat x y).IsHermitian) :
    (empiricalHessian hessLoss X Y θ_hat).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro j k
  simp only [empiricalHessian_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := Matrix.isHermitian_iff_isSymm.mp (hH (X i) (Y i))
  exact congr_fun (congr_fun hi j) k

/-- Entrywise unbiasedness of `empiricalHessian` at a fixed parameter `θ` when `0 < n` and each
labeled pair `(X i, Y i)` has law `P_XY`. -/
theorem integral_empiricalHessian_apply {Ω Θ 𝒳 𝒴 I₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} {P_XY : Measure (𝒳 × 𝒴)}
    {n : ℕ} (hn : 0 < n) {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    {j k : I₀} (hInt : Integrable (fun z : 𝒳 × 𝒴 ↦ hessLoss θ z.1 z.2 j k) P_XY) :
    ∫ ω, empiricalHessian hessLoss (X ω) (Y ω) θ j k ∂P =
      ∫ z : 𝒳 × 𝒴, hessLoss θ z.1 z.2 j k ∂P_XY := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hInt_i : ∀ i : Fin n, Integrable (fun ω ↦ hessLoss θ (X ω i) (Y ω i) j k) P :=
    fun i ↦ (hXY i).integrable_comp hInt
  have hEq_i : ∀ i : Fin n,
      ∫ ω, hessLoss θ (X ω i) (Y ω i) j k ∂P = ∫ z : 𝒳 × 𝒴, hessLoss θ z.1 z.2 j k ∂P_XY :=
    fun i ↦ (hXY i).integral_comp hInt.aestronglyMeasurable
  simp only [empiricalHessian_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hInt_i i)]
  simp only [hEq_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Matrix-level unbiasedness of `empiricalHessian` at a fixed parameter `θ` when `0 < n`. -/
theorem integral_empiricalHessian {Ω Θ 𝒳 𝒴 I₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} {P_XY : Measure (𝒳 × 𝒴)}
    {n : ℕ} (hn : 0 < n) {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴} {θ : Θ}
    (hXY : ∀ i : Fin n, HasLaw (fun ω ↦ (X ω i, Y ω i)) P_XY P)
    (hInt : ∀ j k : I₀, Integrable (fun z : 𝒳 × 𝒴 ↦ hessLoss θ z.1 z.2 j k) P_XY) :
    Matrix.of (fun j k ↦ ∫ ω, empiricalHessian hessLoss (X ω) (Y ω) θ j k ∂P) =
      Matrix.of (fun j k ↦ ∫ z : 𝒳 × 𝒴, hessLoss θ z.1 z.2 j k ∂P_XY) := by
  ext j k
  exact integral_empiricalHessian_apply hn hXY (hInt j k)

private lemma indepFun_comp_of_hasLaw {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} {μ : Measure 𝓧} {U V : Ω → 𝓧} {φ : 𝓧 → ℝ}
    (hU : HasLaw U μ P) (hV : HasLaw V μ P) (hUV : IndepFun U V P) (hφ : AEMeasurable φ μ) :
    IndepFun (fun ω ↦ φ (U ω)) (fun ω ↦ φ (V ω)) P := by
  have hInd₀ : IndepFun (fun ω ↦ hφ.mk φ (U ω)) (fun ω ↦ hφ.mk φ (V ω)) P :=
    hUV.comp hφ.measurable_mk hφ.measurable_mk
  have haeU : (fun ω ↦ hφ.mk φ (U ω)) =ᵐ[P] (fun ω ↦ φ (U ω)) := by
    have h1 : ∀ᵐ x ∂(P.map U), hφ.mk φ x = φ x := by
      rw [hU.map_eq]; exact hφ.ae_eq_mk.symm
    exact ae_of_ae_map hU.aemeasurable h1
  have haeV : (fun ω ↦ hφ.mk φ (V ω)) =ᵐ[P] (fun ω ↦ φ (V ω)) := by
    have h1 : ∀ᵐ x ∂(P.map V), hφ.mk φ x = φ x := by
      rw [hV.map_eq]; exact hφ.ae_eq_mk.symm
    exact ae_of_ae_map hV.aemeasurable h1
  exact hInd₀.congr haeU haeV

private lemma measureReal_mono_any {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : s ⊆ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono h)

private lemma variance_empMean_eq_div {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝓧} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → 𝓧} {φ : 𝓧 → ℝ}
    (hIndep : iIndepFun Z P) (hLaw : ∀ i : Fin n, HasLaw (Z i) μ P) (hLp : MemLp φ 2 μ) :
    Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z i ω); P] = Var[φ; μ] / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hLp_i : ∀ i : Fin n, MemLp (fun ω ↦ φ (Z i ω)) 2 P := fun i ↦ by
    have hLp' : MemLp φ 2 (P.map (Z i)) := by rw [(hLaw i).map_eq]; exact hLp
    exact (memLp_map_measure_iff hLp'.aestronglyMeasurable (hLaw i).aemeasurable).mp hLp'
  have hcov : ∀ i j : Fin n, cov[fun ω ↦ φ (Z i ω), fun ω ↦ φ (Z j ω); P] =
      if i = j then Var[φ; μ] else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij
      rw [covariance_self (hLp_i i).aemeasurable]
      have hLp' : MemLp φ 2 (P.map (Z i)) := by rw [(hLaw i).map_eq]; exact hLp
      rw [← (hLaw i).map_eq,
        variance_map hLp'.aestronglyMeasurable.aemeasurable (hLaw i).aemeasurable]
      rfl
    · exact (indepFun_comp_of_hasLaw (hLaw i) (hLaw j)
        (hIndep.indepFun hij) hLp.aemeasurable).covariance_eq_zero (hLp_i i) (hLp_i j)
  have hsum_fn : (fun ω ↦ ∑ i : Fin n, φ (Z i ω)) = ∑ i : Fin n, fun ω ↦ φ (Z i ω) := by
    ext ω; simp
  rw [variance_const_mul, hsum_fn, variance_sum hLp_i]
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Entrywise plug-in consistency in probability of `empiricalHessian`: under an i.i.d. labeled
sample `(X m · i, Y m · i) ~ P_XY` of growing size `n m → ∞`, square-integrable Hessian at
`θstar`, an integrable local Lipschitz envelope `L_H` on `Metric.ball θstar δ`, and consistent
pilot estimators `θ_hat m →ᵖ θstar`, each entry of `empiricalHessian` converges in probability to
the corresponding entry of the population Hessian at `θstar`. -/
theorem tendsto_measureReal_empiricalHessian_sub_ge {ι Θ 𝒳 𝒴 I₀ : Type*} {l : Filter ι}
    [PseudoMetricSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ι) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)} {n : ι → ℕ}
    (hn : Tendsto n l atTop) {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ}
    {X : (m : ι) → Ω m → Fin (n m) → 𝒳} {Y : (m : ι) → Ω m → Fin (n m) → 𝒴}
    {θ_hat : (m : ι) → Ω m → Θ} {θstar : Θ}
    (hIndep : ∀ m, iIndepFun (fun (i : Fin (n m)) ω ↦ (X m ω i, Y m ω i)) (P m))
    (hLaw : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m))
    {j k : I₀} (hLp : MemLp (fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k) 2 P_XY)
    {δ : ℝ} (hδ : 0 < δ) {L_H : 𝒳 → 𝒴 → ℝ}
    (hLip : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      ‖hessLoss θ x y j k - hessLoss θstar x y j k‖ ≤ L_H x y * dist θ θstar)
    (hL_int : Integrable (fun z : 𝒳 × 𝒴 ↦ L_H z.1 z.2) P_XY)
    (hθ : ∀ η : ℝ, 0 < η →
      Tendsto (fun m ↦ (P m).real {ω | η ≤ dist (θ_hat m ω) θstar}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k -
        ∫ z : 𝒳 × 𝒴, hessLoss θstar z.1 z.2 j k ∂P_XY|}) l (𝓝 0) := by
  let μ_jk : ℝ := ∫ z : 𝒳 × 𝒴, hessLoss θstar z.1 z.2 j k ∂P_XY
  let M : ℝ := (∫ z : 𝒳 × 𝒴, |L_H z.1 z.2| ∂P_XY) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let K : ℝ := 4 * M / γ
  have hK_pos : 0 < K := div_pos (mul_pos (by norm_num) hM_pos) hγ
  let η : ℝ := min (δ / 2) (ε / (4 * K))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (div_pos hε (mul_pos (by norm_num) hK_pos))
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hKη_lt : K * η < ε / 2 := by
    have hle : K * η ≤ K * (ε / (4 * K)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
    have hcalc : K * (ε / (4 * K)) = ε / 4 := by field_simp [hK_pos.ne']
    linarith
  have hMK_lt : M / K < γ / 3 := by
    have hcalc : M / K = γ / 4 := by
      dsimp [K]; field_simp [hM_pos.ne', hγ.ne']
    linarith
  have hθ_ev : ∀ᶠ m in l, (P m).real {ω | η ≤ dist (θ_hat m ω) θstar} < γ / 3 := by
    have ht := (Metric.tendsto_nhds.mp (hθ η hη_pos)) (γ / 3) (by linarith)
    filter_upwards [ht] with m hm
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hm
  have hn_pos_ev : ∀ᶠ m in l, 0 < n m := hn.eventually (eventually_gt_atTop 0)
  have hcheb_tend : Tendsto (fun m ↦
      (Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY] / (n m : ℝ)) / (ε / 2) ^ 2)
      l (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ ((n m : ℝ))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    simpa [div_eq_mul_inv] using
      (hinv.const_mul Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY]).mul_const
        (((ε / 2) ^ 2)⁻¹)
  have hcheb_ev : ∀ᶠ m in l,
      (Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY] / (n m : ℝ)) / (ε / 2) ^ 2 <
        γ / 3 := by
    have ht := (Metric.tendsto_nhds.mp hcheb_tend) (γ / 3) (by linarith)
    filter_upwards [ht] with m hm
    rw [Real.dist_eq, sub_zero] at hm
    exact lt_of_le_of_lt (le_abs_self _) hm
  filter_upwards [hn_pos_ev, hθ_ev, hcheb_ev] with m hn_pos hθ_m hcheb_m
  let barL : Ω m → ℝ := fun ω ↦ (n m : ℝ)⁻¹ * ∑ i : Fin (n m), |L_H (X m ω i) (Y m ω i)|
  let H₀ : Ω m → ℝ := fun ω ↦ empiricalHessian hessLoss (X m ω) (Y m ω) θstar j k
  have hsub : {ω : Ω m | ε ≤ |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - μ_jk|} ⊆
      ({ω | η ≤ dist (θ_hat m ω) θstar} ∪ {ω | K ≤ barL ω}) ∪ {ω | ε / 2 ≤ |H₀ ω - μ_jk|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨hd_lt, hL_lt⟩, hH₀_lt⟩ := hnot
    have hball : θ_hat m ω ∈ Metric.ball θstar δ :=
      Metric.mem_ball.mpr (lt_trans hd_lt hη_lt_δ)
    have hdiff_le : |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - H₀ ω| ≤
        barL ω * dist (θ_hat m ω) θstar := by
      have hn_nn : (0 : ℝ) ≤ ((n m : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n m))
      simp only [H₀, empiricalHessian_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg hn_nn, barL, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hn_nn
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      have hi := hLip (θ_hat m ω) hball (X m ω i) (Y m ω i)
      rw [Real.norm_eq_abs] at hi
      exact le_trans hi (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
    have hKη : barL ω * dist (θ_hat m ω) θstar ≤ K * η :=
      mul_le_mul hL_lt.le hd_lt.le dist_nonneg hK_pos.le
    have htri : |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - μ_jk| ≤
        |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - H₀ ω| + |H₀ ω - μ_jk| := by
      simpa using abs_add_le
        (empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - H₀ ω) (H₀ ω - μ_jk)
    have hge : ε ≤ |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - μ_jk| := hω
    linarith
  have hL_abs_i : ∀ i : Fin (n m), Integrable (fun ω ↦ |L_H (X m ω i) (Y m ω i)|) (P m) :=
    fun i ↦ (hLaw m i).integrable_comp hL_int.abs
  have hbarL_int : Integrable barL (P m) :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hL_abs_i i) _
  have hbarL_eq : ∫ ω, barL ω ∂(P m) = ∫ z : 𝒳 × 𝒴, |L_H z.1 z.2| ∂P_XY := by
    have hn0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    dsimp [barL]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hL_abs_i i]
    have hEq_i : ∀ i : Fin (n m), ∫ ω, |L_H (X m ω i) (Y m ω i)| ∂(P m) =
        ∫ z : 𝒳 × 𝒴, |L_H z.1 z.2| ∂P_XY :=
      fun i ↦ (hLaw m i).integral_comp hL_int.abs.aestronglyMeasurable
    simp only [hEq_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hbarL_prob : (P m).real {ω | K ≤ barL ω} < γ / 3 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hbarL_int K
    rw [hbarL_eq] at hmarkov
    have hle_M : K * (P m).real {ω | K ≤ barL ω} ≤ M := by dsimp [M]; linarith
    have hdiv : (P m).real {ω | K ≤ barL ω} ≤ M / K := (le_div_iff₀' hK_pos).mpr hle_M
    exact lt_of_le_of_lt hdiv hMK_lt
  have hProb_PXY : IsProbabilityMeasure P_XY := by
    rw [← (hLaw m ⟨0, hn_pos⟩).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hLaw m ⟨0, hn_pos⟩).aemeasurable).mpr inferInstance
  have hH₀_eq : H₀ = fun ω ↦ (n m : ℝ)⁻¹ *
      ∑ i : Fin (n m), hessLoss θstar (X m ω i) (Y m ω i) j k := by
    ext ω; exact empiricalHessian_apply _ _ _ _ _ _
  have hH₀_Lp : MemLp H₀ 2 (P m) := by
    rw [hH₀_eq]
    have hLp_i : ∀ i : Fin (n m),
        MemLp (fun ω ↦ hessLoss θstar (X m ω i) (Y m ω i) j k) 2 (P m) :=
      fun i ↦ (hLaw m i).memLp_comp hLp
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hLp_i i).const_mul ((n m : ℝ)⁻¹)
  have hH₀_mean : (P m)[H₀] = μ_jk :=
    integral_empiricalHessian_apply hn_pos (hLaw m) (hLp.integrable one_le_two)
  have hH₀_var : Var[H₀; P m] =
      Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY] / (n m : ℝ) := by
    simpa [H₀] using variance_empMean_eq_div hn_pos (hIndep m) (hLaw m) hLp
  have hH₀_prob : (P m).real {ω | ε / 2 ≤ |H₀ ω - μ_jk|} < γ / 3 := by
    have hcheb := meas_ge_le_variance_div_sq hH₀_Lp (half_pos hε)
    rw [hH₀_mean, hH₀_var] at hcheb
    have hnn : 0 ≤ (Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY] / (n m : ℝ)) /
        (ε / 2) ^ 2 :=
      div_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _)
    have hreal : (P m).real {ω | ε / 2 ≤ |H₀ ω - μ_jk|} ≤
        (Var[fun z : 𝒳 × 𝒴 ↦ hessLoss θstar z.1 z.2 j k; P_XY] / (n m : ℝ)) / (ε / 2) ^ 2 := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rwa [ENNReal.toReal_ofReal hnn] at hto
    exact lt_of_le_of_lt hreal hcheb_m
  have htot : (P m).real
      {ω | ε ≤ |empiricalHessian hessLoss (X m ω) (Y m ω) (θ_hat m ω) j k - μ_jk|} < γ := by
    have h1 := measureReal_mono_any (P := P m) hsub
    have h2 := measureReal_union_le (μ := P m)
      ({ω | η ≤ dist (θ_hat m ω) θstar} ∪ {ω | K ≤ barL ω}) {ω | ε / 2 ≤ |H₀ ω - μ_jk|}
    have h3 := measureReal_union_le (μ := P m)
      {ω | η ≤ dist (θ_hat m ω) θstar} {ω | K ≤ barL ω}
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact htot

end EmpiricalHessian

/-! ### 2. Empirical Mean, Empirical Covariance, and Empirical Cross-Covariance -/

section EmpiricalCovariance

variable {α I₀ : Type*}

/-- Empirical mean $\bar v = |S|^{-1} \sum_{i \in S} v_i$ over a finite index set `S`. -/
def empiricalMean (S : Finset α) (v : α → EuclideanSpace ℝ I₀) : EuclideanSpace ℝ I₀ :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

/-- Definitional expansion of `empiricalMean`. -/
lemma empiricalMean_def (S : Finset α) (v : α → EuclideanSpace ℝ I₀) :
    empiricalMean S v = (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i := by rfl

/-- Coordinatewise evaluation formula for `empiricalMean`. -/
@[simp, grind =] lemma empiricalMean_apply (S : Finset α) (v : α → EuclideanSpace ℝ I₀) (j : I₀) :
    empiricalMean S v j = (S.card : ℝ)⁻¹ * ∑ i ∈ S, v i j := by
  simp [empiricalMean]

/-- Empirical covariance matrix $\widehat{\mathrm{Var}}(v_i; i \in S) =
|S|^{-1} \sum_{i \in S} (v_i - \bar v)(v_i - \bar v)^\top$ over `S`. -/
def empiricalCovMatrix (S : Finset α) (v : α → EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  fun j k ↦ (S.card : ℝ)⁻¹ *
    ∑ i ∈ S, (v i j - empiricalMean S v j) * (v i k - empiricalMean S v k)

/-- Definitional expansion of `empiricalCovMatrix`. -/
lemma empiricalCovMatrix_def (S : Finset α) (v : α → EuclideanSpace ℝ I₀) :
    empiricalCovMatrix S v = fun j k ↦ (S.card : ℝ)⁻¹ *
      ∑ i ∈ S, (v i j - empiricalMean S v j) * (v i k - empiricalMean S v k) := by rfl

/-- Entrywise evaluation formula for `empiricalCovMatrix`. -/
@[simp, grind =] lemma empiricalCovMatrix_apply (S : Finset α) (v : α → EuclideanSpace ℝ I₀)
    (j k : I₀) :
    empiricalCovMatrix S v j k = (S.card : ℝ)⁻¹ *
      ∑ i ∈ S, (v i j - empiricalMean S v j) * (v i k - empiricalMean S v k) := by rfl

/-- Empirical cross-covariance matrix $\widehat{\mathrm{Cov}}(u_i, v_i; i \in S) =
|S|^{-1} \sum_{i \in S} (u_i - \bar u)(v_i - \bar v)^\top$ over `S`. -/
def empiricalCrossCovMatrix (S : Finset α) (u v : α → EuclideanSpace ℝ I₀) : Matrix I₀ I₀ ℝ :=
  fun j k ↦ (S.card : ℝ)⁻¹ *
    ∑ i ∈ S, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k)

/-- Definitional expansion of `empiricalCrossCovMatrix`. -/
lemma empiricalCrossCovMatrix_def (S : Finset α) (u v : α → EuclideanSpace ℝ I₀) :
    empiricalCrossCovMatrix S u v = fun j k ↦ (S.card : ℝ)⁻¹ *
      ∑ i ∈ S, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k) := by rfl

/-- Entrywise evaluation formula for `empiricalCrossCovMatrix`. -/
@[simp, grind =] lemma empiricalCrossCovMatrix_apply (S : Finset α)
    (u v : α → EuclideanSpace ℝ I₀) (j k : I₀) :
    empiricalCrossCovMatrix S u v j k = (S.card : ℝ)⁻¹ *
      ∑ i ∈ S, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k) := by rfl

/-- Diagonal specialization: the empirical cross-covariance of `v` with itself equals
`empiricalCovMatrix S v`. -/
@[simp] theorem empiricalCrossCovMatrix_self_eq_empiricalCovMatrix (S : Finset α)
    (v : α → EuclideanSpace ℝ I₀) :
    empiricalCrossCovMatrix S v v = empiricalCovMatrix S v := by rfl

/-- Transpose identity: `(empiricalCrossCovMatrix S u v)ᵀ = empiricalCrossCovMatrix S v u`. -/
theorem empiricalCrossCovMatrix_transpose (S : Finset α) (u v : α → EuclideanSpace ℝ I₀) :
    (empiricalCrossCovMatrix S u v).transpose = empiricalCrossCovMatrix S v u := by
  ext j k
  simp [mul_comm]

/-- Symmetrized cross-covariance identity: `Cov_hat(u, v) + Cov_hat(u, v)ᵀ =
Cov_hat(u, v) + Cov_hat(v, u)`. -/
theorem empiricalCrossCovMatrix_add_transpose (S : Finset α) (u v : α → EuclideanSpace ℝ I₀) :
    empiricalCrossCovMatrix S u v + (empiricalCrossCovMatrix S u v).transpose =
      empiricalCrossCovMatrix S u v + empiricalCrossCovMatrix S v u := by
  rw [empiricalCrossCovMatrix_transpose]

/-- `empiricalCovMatrix S v` is symmetric (`IsHermitian`). -/
theorem isHermitian_empiricalCovMatrix (S : Finset α) (v : α → EuclideanSpace ℝ I₀) :
    (empiricalCovMatrix S v).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro j k
  simp [mul_comm]

/-- `empiricalCovMatrix S v` is symmetric positive semidefinite. -/
theorem posSemidef_empiricalCovMatrix (S : Finset α)
    (v : α → EuclideanSpace ℝ I₀) :
    (empiricalCovMatrix S v).PosSemidef := by
  refine ⟨isHermitian_empiricalCovMatrix S v, fun x ↦ ?_⟩
  have hquad : (x.sum fun j xj ↦ x.sum fun k xk ↦
      star xj * empiricalCovMatrix S v j k * xk) =
      (S.card : ℝ)⁻¹ *
        ∑ i ∈ S, (∑ j ∈ x.support, x j * (v i j - empiricalMean S v j)) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, empiricalCovMatrix_apply]
    have hterm : ∀ j k : I₀,
        x j * ((S.card : ℝ)⁻¹ *
          ∑ i ∈ S, (v i j - empiricalMean S v j) * (v i k - empiricalMean S v k)) * x k =
        (S.card : ℝ)⁻¹ * ∑ i ∈ S,
          (x j * (v i j - empiricalMean S v j)) * (x k * (v i k - empiricalMean S v k)) := by
      intro j k
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    refine congr_arg ((S.card : ℝ)⁻¹ * ·) ?_
    simp_rw [Finset.sum_comm (s := x.support) (t := S)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hquad]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Outer-product centering identity for `empiricalCrossCovMatrix` over any nonempty index set `S`:
`|S|⁻¹ ∑_{i ∈ S} (u_i - ū)(v_i - v̄)ᵀ = |S|⁻¹ ∑_{i ∈ S} u_i v_iᵀ - ū v̄ᵀ`. -/
theorem empiricalCrossCovMatrix_eq_sub_outer {S : Finset α} (hS : S.Nonempty)
    (u v : α → EuclideanSpace ℝ I₀) :
    empiricalCrossCovMatrix S u v =
      Matrix.of (fun j k ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, u i j * v i k) -
        Matrix.vecMulVec (empiricalMean S u).ofLp (empiricalMean S v).ofLp := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  ext j k
  simp only [empiricalCrossCovMatrix_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply]
  set su : ℝ := ∑ i ∈ S, u i j
  set sv : ℝ := ∑ i ∈ S, v i k
  have hmu : empiricalMean S u j = (S.card : ℝ)⁻¹ * su := empiricalMean_apply S u j
  have hmv : empiricalMean S v k = (S.card : ℝ)⁻¹ * sv := empiricalMean_apply S v k
  have hexp : ∑ i ∈ S, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k) =
      (∑ i ∈ S, u i j * v i k) - empiricalMean S v k * su - empiricalMean S u j * sv +
        (S.card : ℝ) * (empiricalMean S u j * empiricalMean S v k) := by
    have hlin : ∀ i : α, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k) =
        u i j * v i k - empiricalMean S v k * u i j - empiricalMean S u j * v i k +
          empiricalMean S u j * empiricalMean S v k := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  change (S.card : ℝ)⁻¹ * ∑ i ∈ S, (u i j - empiricalMean S u j) * (v i k - empiricalMean S v k) =
    (S.card : ℝ)⁻¹ * (∑ i ∈ S, u i j * v i k) - empiricalMean S u j * empiricalMean S v k
  rw [hexp, hmu, hmv]
  field_simp [hcard]
  ring

end EmpiricalCovariance

/-! ### 3. Bootstrap Covariance, Out-of-Bag Cross-Covariance, and Sample Independence -/

section BootstrapEstimators

/-- Bootstrap average predictor $\bar f(x) = B^{-1} \sum_{b=1}^B f^{(b)}(x)$ averaging `B`
bootstrap-trained models (normalizing by the bootstrap count `B`). -/
def bootstrapAvgPredictor {𝒳 𝒴 : Type*} {B : ℕ} [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    (f_boot : Fin B → 𝒳 → 𝒴) (x : 𝒳) : 𝒴 :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, f_boot b x

/-- Definitional expansion of `bootstrapAvgPredictor`. -/
lemma bootstrapAvgPredictor_def {𝒳 𝒴 : Type*} {B : ℕ} [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    (f_boot : Fin B → 𝒳 → 𝒴) :
    bootstrapAvgPredictor f_boot = fun x ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, f_boot b x := by rfl

/-- Pointwise evaluation formula for `bootstrapAvgPredictor`. -/
@[simp, grind =] lemma bootstrapAvgPredictor_apply {𝒳 𝒴 : Type*} {B : ℕ}
    [AddCommMonoid 𝒴] [Module ℝ 𝒴] (f_boot : Fin B → 𝒳 → 𝒴) (x : 𝒳) :
    bootstrapAvgPredictor f_boot x = (B : ℝ)⁻¹ • ∑ b : Fin B, f_boot b x := by rfl

/-- When all `B > 0` bootstrap models coincide with `g`, `bootstrapAvgPredictor` equals `g`. -/
theorem bootstrapAvgPredictor_const {𝒳 𝒴 : Type*} {B : ℕ} [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    (hB : 0 < B) (g : 𝒳 → 𝒴) (x : 𝒳) :
    bootstrapAvgPredictor (fun _ : Fin B ↦ g) x = g x := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  simp [bootstrapAvgPredictor, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hB0]

/-- Bootstrap unlabeled gradient covariance estimator
$\widehat{\mathrm{Var}}(\nabla \ell_{\hat\theta}(\tilde X_i, \bar f(\tilde X_i)); i \in [N])$
evaluated on the unlabeled dataset. -/
def bootstrapUnlabeledGradCov {Θ 𝒳 𝒴 I₀ : Type*} {N B : ℕ} [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀) (Xtilde : Fin N → 𝒳)
    (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) : Matrix I₀ I₀ ℝ :=
  empiricalCovMatrix Finset.univ
    (fun i : Fin N ↦ gradLoss θ_hat (Xtilde i) (bootstrapAvgPredictor f_boot (Xtilde i)))

/-- Definitional expansion of `bootstrapUnlabeledGradCov`. -/
lemma bootstrapUnlabeledGradCov_def {Θ 𝒳 𝒴 I₀ : Type*} {N B : ℕ}
    [AddCommMonoid 𝒴] [Module ℝ 𝒴] (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (Xtilde : Fin N → 𝒳) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat =
      empiricalCovMatrix Finset.univ
        (fun i : Fin N ↦ gradLoss θ_hat (Xtilde i)
          (bootstrapAvgPredictor f_boot (Xtilde i))) := by rfl

/-- `bootstrapUnlabeledGradCov` is symmetric (`IsHermitian`). -/
theorem isHermitian_bootstrapUnlabeledGradCov {Θ 𝒳 𝒴 I₀ : Type*} {N B : ℕ}
    [AddCommMonoid 𝒴] [Module ℝ 𝒴] (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (Xtilde : Fin N → 𝒳) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    (bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat).IsHermitian :=
  isHermitian_empiricalCovMatrix _ _

/-- `bootstrapUnlabeledGradCov` is symmetric positive semidefinite. -/
theorem posSemidef_bootstrapUnlabeledGradCov {Θ 𝒳 𝒴 I₀ : Type*} {N B : ℕ}
    [AddCommMonoid 𝒴] [Module ℝ 𝒴] (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (Xtilde : Fin N → 𝒳) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    (bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat).PosSemidef :=
  posSemidef_empiricalCovMatrix _ _

/-- Out-of-bag index pairs `{(b, i) ∈ Fin B × Fin n | i ∉ I_boot b}` pairing each bootstrap run
`b` with labeled samples excluded from its training subsample `I_boot b`. -/
def bootstrapOutOfBagPairs {B n : ℕ} (I_boot : Fin B → Finset (Fin n)) :
    Finset (Fin B × Fin n) :=
  Finset.univ.filter (fun p : Fin B × Fin n ↦ p.2 ∉ I_boot p.1)

/-- Definitional expansion of `bootstrapOutOfBagPairs`. -/
lemma bootstrapOutOfBagPairs_def {B n : ℕ} (I_boot : Fin B → Finset (Fin n)) :
    bootstrapOutOfBagPairs I_boot =
      Finset.univ.filter (fun p : Fin B × Fin n ↦ p.2 ∉ I_boot p.1) := by rfl

/-- Membership characterization of `bootstrapOutOfBagPairs`. -/
@[simp, grind =] lemma mem_bootstrapOutOfBagPairs_iff {B n : ℕ}
    (I_boot : Fin B → Finset (Fin n)) (p : Fin B × Fin n) :
    p ∈ bootstrapOutOfBagPairs I_boot ↔ p.2 ∉ I_boot p.1 := by
  simp [bootstrapOutOfBagPairs]

/-- Bootstrap out-of-bag cross-covariance estimator
$\widehat{\mathrm{Cov}}(\nabla \ell_{\hat\theta}(X_i, Y_i),
\nabla \ell_{\hat\theta}(X_i, f^{(b)}(X_i)); i \notin I_b, b \in [B])$. -/
def bootstrapCrossGradCov {Θ 𝒳 𝒴 I₀ : Type*} {n B : ℕ}
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    Matrix I₀ I₀ ℝ :=
  empiricalCrossCovMatrix (bootstrapOutOfBagPairs I_boot)
    (fun p ↦ gradLoss θ_hat (X p.2) (Y p.2))
    (fun p ↦ gradLoss θ_hat (X p.2) (f_boot p.1 (X p.2)))

/-- Definitional expansion of `bootstrapCrossGradCov`. -/
lemma bootstrapCrossGradCov_def {Θ 𝒳 𝒴 I₀ : Type*} {n B : ℕ}
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_hat =
      empiricalCrossCovMatrix (bootstrapOutOfBagPairs I_boot)
        (fun p ↦ gradLoss θ_hat (X p.2) (Y p.2))
        (fun p ↦ gradLoss θ_hat (X p.2) (f_boot p.1 (X p.2))) := by rfl

/-- Adding `bootstrapCrossGradCov` and its transpose reproduces the sum of the two reversed-order
empirical cross-covariance matrices over `bootstrapOutOfBagPairs I_boot`. -/
theorem bootstrapCrossGradCov_add_transpose {Θ 𝒳 𝒴 I₀ : Type*} {n B : ℕ}
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_hat +
        (bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_hat).transpose =
      empiricalCrossCovMatrix (bootstrapOutOfBagPairs I_boot)
          (fun p ↦ gradLoss θ_hat (X p.2) (Y p.2))
          (fun p ↦ gradLoss θ_hat (X p.2) (f_boot p.1 (X p.2))) +
        empiricalCrossCovMatrix (bootstrapOutOfBagPairs I_boot)
          (fun p ↦ gradLoss θ_hat (X p.2) (f_boot p.1 (X p.2)))
          (fun p ↦ gradLoss θ_hat (X p.2) (Y p.2)) :=
  empiricalCrossCovMatrix_add_transpose _ _ _

/-- Out-of-bag subsample independence: under independent labeled pairs `i ↦ (X · i, Y · i)`, for
every out-of-bag pair `p = (b, i) ∈ bootstrapOutOfBagPairs I_boot`, the held-out labeled pair
`(X · i, Y · i)` is independent of the bootstrap training subsample
`(j : I_boot b) ↦ (X · j, Y · j)`. -/
theorem indepFun_outOfBag_subsample {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {P : Measure Ω} {B n : ℕ} {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴}
    (hIndep : iIndepFun (fun (i : Fin n) ω ↦ (X ω i, Y ω i)) P)
    (hMeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ (X ω i, Y ω i)) P)
    {I_boot : Fin B → Finset (Fin n)} {p : Fin B × Fin n}
    (hp : p ∈ bootstrapOutOfBagPairs I_boot) :
    IndepFun (fun ω ↦ (X ω p.2, Y ω p.2))
      (fun ω (j : I_boot p.1) ↦ (X ω j.1, Y ω j.1)) P := by
  have hnot : p.2 ∉ I_boot p.1 := (mem_bootstrapOutOfBagPairs_iff I_boot p).mp hp
  have hdisj : Disjoint ({p.2} : Finset (Fin n)) (I_boot p.1) :=
    Finset.disjoint_singleton_left.mpr hnot
  have hfin := hIndep.indepFun_finset₀ ({p.2} : Finset (Fin n)) (I_boot p.1) hdisj hMeas
  have heval : Measurable (fun g : ({p.2} : Finset (Fin n)) → 𝒳 × 𝒴 ↦
      g ⟨p.2, Finset.mem_singleton_self p.2⟩) := measurable_pi_apply _
  exact hfin.comp heval measurable_id

/-- Out-of-bag model independence: when `model_boot b` is measurable with respect to the σ-algebra
generated by the bootstrap training subsample `(j : I_boot b) ↦ (X · j, Y · j)`, every out-of-bag
labeled pair `(X · p.2, Y · p.2)` (`p ∈ bootstrapOutOfBagPairs I_boot`) is independent of
`model_boot p.1`. -/
theorem indepFun_outOfBag_sample {Ω 𝒳 𝒴 ℳ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace ℳ] {P : Measure Ω} {B n : ℕ}
    {X : Ω → Fin n → 𝒳} {Y : Ω → Fin n → 𝒴}
    (hIndep : iIndepFun (fun (i : Fin n) ω ↦ (X ω i, Y ω i)) P)
    (hMeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ (X ω i, Y ω i)) P)
    {I_boot : Fin B → Finset (Fin n)} {model_boot : Fin B → Ω → ℳ}
    (hBoot : ∀ b : Fin B,
      Measurable[MeasurableSpace.comap (fun ω (j : I_boot b) ↦ (X ω j.1, Y ω j.1)) inferInstance]
        (model_boot b))
    {p : Fin B × Fin n} (hp : p ∈ bootstrapOutOfBagPairs I_boot) :
    IndepFun (fun ω ↦ (X ω p.2, Y ω p.2)) (model_boot p.1) P := by
  have hsub := indepFun_outOfBag_subsample hIndep hMeas hp
  rw [IndepFun_iff_Indep] at hsub ⊢
  exact indep_of_indep_of_le_right hsub (hBoot p.1).comap_le

end BootstrapEstimators

/-! ### 4. Plug-In Optimal Tuning, Clipping, Mean Specialization, Algorithm, and Consistency -/

section PlugInTuningAndAlgorithm

section EstimatorsAndAlgorithm

variable {Θ 𝒳 𝒴 I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

/-- Plug-in estimator $\hat\lambda = \frac{\mathrm{tr}(\hat H^{-1}(\widehat{\mathrm{Cov}} +
\widehat{\mathrm{Cov}}^\top)\hat H^{-1})}{2(1 + n / N)\mathrm{tr}(\hat H^{-1}
\widehat{\mathrm{Var}} \hat H^{-1})}$ of the optimal tuning parameter. -/
def lambdaHat (H_hat V_fbar_hat Cov_hat : Matrix I₀ I₀ ℝ) (n N : ℕ) : ℝ :=
  Matrix.trace (H_hat⁻¹ * (Cov_hat + Cov_hat.transpose) * H_hat⁻¹) /
    (2 * (1 + (n : ℝ) / (N : ℝ)) * Matrix.trace (H_hat⁻¹ * V_fbar_hat * H_hat⁻¹))

/-- Definitional expansion of `lambdaHat`. -/
lemma lambdaHat_def (H_hat V_fbar_hat Cov_hat : Matrix I₀ I₀ ℝ) (n N : ℕ) :
    lambdaHat H_hat V_fbar_hat Cov_hat n N =
      Matrix.trace (H_hat⁻¹ * (Cov_hat + Cov_hat.transpose) * H_hat⁻¹) /
        (2 * (1 + (n : ℝ) / (N : ℝ)) *
          Matrix.trace (H_hat⁻¹ * V_fbar_hat * H_hat⁻¹)) := by rfl

/-- Unit-interval clipped plug-in estimator `clipUnit (lambdaHat H_hat V_fbar_hat Cov_hat n N)`. -/
def clippedLambdaHat (H_hat V_fbar_hat Cov_hat : Matrix I₀ I₀ ℝ) (n N : ℕ) : ℝ :=
  clipUnit (lambdaHat H_hat V_fbar_hat Cov_hat n N)

/-- Definitional expansion of `clippedLambdaHat`. -/
lemma clippedLambdaHat_def (H_hat V_fbar_hat Cov_hat : Matrix I₀ I₀ ℝ) (n N : ℕ) :
    clippedLambdaHat H_hat V_fbar_hat Cov_hat n N =
      clipUnit (lambdaHat H_hat V_fbar_hat Cov_hat n N) := by rfl

/-- `clippedLambdaHat` always lies in `Set.Icc (0 : ℝ) 1`. -/
lemma clippedLambdaHat_mem_Icc (H_hat V_fbar_hat Cov_hat : Matrix I₀ I₀ ℝ) (n N : ℕ) :
    clippedLambdaHat H_hat V_fbar_hat Cov_hat n N ∈ Set.Icc (0 : ℝ) 1 :=
  clipUnit_mem_Icc _

/-- Concrete bootstrap data-level plug-in estimator combining `empiricalHessian`,
`bootstrapUnlabeledGradCov`, and `bootstrapCrossGradCov`. -/
def bootstrapLambdaHat [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) : ℝ :=
  lambdaHat (empiricalHessian hessLoss X Y θ_hat)
    (bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat)
    (bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_hat) n N

/-- Definitional expansion of `bootstrapLambdaHat`. -/
lemma bootstrapLambdaHat_def [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat =
      lambdaHat (empiricalHessian hessLoss X Y θ_hat)
        (bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat)
        (bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_hat) n N := by rfl

/-- Explicit trace-ratio representation of `bootstrapLambdaHat` displaying the symmetrized sum of
both empirical cross-covariances $\widehat{\mathrm{Cov}}(g, g^{\bar f}) +
\widehat{\mathrm{Cov}}(g^{\bar f}, g)$ in the numerator. -/
theorem bootstrapLambdaHat_eq_symm_crossCov [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat =
      let H_hat := empiricalHessian hessLoss X Y θ_hat
      let V_hat := bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_hat
      let S := bootstrapOutOfBagPairs I_boot
      let g_lab := fun p : Fin B × Fin n ↦ gradLoss θ_hat (X p.2) (Y p.2)
      let g_pred := fun p : Fin B × Fin n ↦ gradLoss θ_hat (X p.2) (f_boot p.1 (X p.2))
      Matrix.trace (H_hat⁻¹ *
          (empiricalCrossCovMatrix S g_lab g_pred + empiricalCrossCovMatrix S g_pred g_lab) *
          H_hat⁻¹) /
        (2 * (1 + (n : ℝ) / (N : ℝ)) * Matrix.trace (H_hat⁻¹ * V_hat * H_hat⁻¹)) := by
  rw [bootstrapLambdaHat_def, lambdaHat_def, bootstrapCrossGradCov_add_transpose]

/-- Unit-interval clipped bootstrap plug-in estimator `clipUnit (bootstrapLambdaHat ...)`. -/
def clippedBootstrapLambdaHat [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) : ℝ :=
  clipUnit (bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat)

/-- Definitional expansion of `clippedBootstrapLambdaHat`. -/
lemma clippedBootstrapLambdaHat_def [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    clippedBootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat =
      clipUnit (bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat) := by rfl

/-- `clippedBootstrapLambdaHat` always lies in `Set.Icc (0 : ℝ) 1`. -/
lemma clippedBootstrapLambdaHat_mem_Icc [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N B : ℕ}
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴) (θ_hat : Θ) :
    clippedBootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_hat ∈
      Set.Icc (0 : ℝ) 1 :=
  clipUnit_mem_Icc _

/-- Two-stage bootstrap-tuned cross-prediction-powered inference procedure:
(1–2) fix `lam₁ ∈ [0, 1]` and obtain pilot minimizer `θ_pilot` of `tunedCppiLoss ... lam₁`;
(3–5) compute plug-in tuning estimate `lam_hat = bootstrapLambdaHat ... θ_pilot`;
(6) obtain final minimizer `θ_final` of `tunedCppiLoss ... lam_hat`. -/
def IsAlgorithm1TunedCppi [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N K B : ℕ}
    (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) : Prop :=
  lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
    lam_hat = bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final

/-- Definitional expansion of `IsAlgorithm1TunedCppi`. -/
lemma isAlgorithm1TunedCppi_def [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N K B : ℕ}
    (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) :
    IsAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final =
      (lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
        lam_hat = bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final) := by rfl

/-- Characterization of `IsAlgorithm1TunedCppi`. -/
@[simp, grind =] lemma isAlgorithm1TunedCppi_iff [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N K B : ℕ}
    (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) :
    IsAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final ↔
      lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
        lam_hat = bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final := by
  rfl

/-- Clipped two-stage bootstrap-tuned CPPI procedure projecting the plug-in tuning estimate onto
`[0, 1]` via `clippedBootstrapLambdaHat`. -/
def IsClippedAlgorithm1TunedCppi [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N K B : ℕ}
    (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) : Prop :=
  lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
    lam_hat = clippedBootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
    IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final

/-- Definitional expansion of `IsClippedAlgorithm1TunedCppi`. -/
lemma isClippedAlgorithm1TunedCppi_def [AddCommMonoid 𝒴] [Module ℝ 𝒴] {n N K B : ℕ}
    (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) :
    IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final =
      (lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
        lam_hat = clippedBootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final) := by rfl

/-- Characterization of `IsClippedAlgorithm1TunedCppi`. -/
@[simp, grind =] lemma isClippedAlgorithm1TunedCppi_iff [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    {n N K B : ℕ} (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ)
    (gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → 𝒴)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → 𝒴)
    (lam₁ : ℝ) (θ_pilot : Θ) (lam_hat : ℝ) (θ_final : Θ) :
    IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final ↔
      lam₁ ∈ Set.Icc (0 : ℝ) 1 ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam₁ θ_pilot ∧
        lam_hat = clippedBootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot ∧
        IsTunedCppiMinimizer loss X Y Xtilde fold f lam_hat θ_final := by
  rfl

/-- Whenever `lam_hat` already lies in `[0, 1]`, `IsAlgorithm1TunedCppi` implies
`IsClippedAlgorithm1TunedCppi`. -/
theorem IsAlgorithm1TunedCppi.isClippedAlgorithm1TunedCppi [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    {n N K B : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ} {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ}
    {gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀} {X : Fin n → 𝒳} {Y : Fin n → 𝒴}
    {Xtilde : Fin N → 𝒳} {fold : Fin n → Fin K} {f : Fin K → 𝒳 → 𝒴}
    {I_boot : Fin B → Finset (Fin n)} {f_boot : Fin B → 𝒳 → 𝒴}
    {lam₁ : ℝ} {θ_pilot : Θ} {lam_hat : ℝ} {θ_final : Θ}
    (halg : IsAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
      lam₁ θ_pilot lam_hat θ_final)
    (hmem : lam_hat ∈ Set.Icc (0 : ℝ) 1) :
    IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
      lam₁ θ_pilot lam_hat θ_final := by
  rcases halg with ⟨hlam₁, hpilot, hlam_eq, hfinal⟩
  refine ⟨hlam₁, hpilot, ?_, hfinal⟩
  rw [clippedBootstrapLambdaHat_def, ← hlam_eq, clipUnit_eq_self hmem]

/-- In `IsClippedAlgorithm1TunedCppi`, the second-stage tuning parameter `lam_hat` always lies in
`Set.Icc (0 : ℝ) 1`. -/
theorem IsClippedAlgorithm1TunedCppi.lam_hat_mem_Icc [AddCommMonoid 𝒴] [Module ℝ 𝒴]
    {n N K B : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ} {hessLoss : Θ → 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ}
    {gradLoss : Θ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀} {X : Fin n → 𝒳} {Y : Fin n → 𝒴}
    {Xtilde : Fin N → 𝒳} {fold : Fin n → Fin K} {f : Fin K → 𝒳 → 𝒴}
    {I_boot : Fin B → Finset (Fin n)} {f_boot : Fin B → 𝒳 → 𝒴}
    {lam₁ : ℝ} {θ_pilot : Θ} {lam_hat : ℝ} {θ_final : Θ}
    (halg : IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
      lam₁ θ_pilot lam_hat θ_final) :
    lam_hat ∈ Set.Icc (0 : ℝ) 1 :=
  halg.2.2.1 ▸ clippedBootstrapLambdaHat_mem_Icc hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot

end EstimatorsAndAlgorithm

section MeanSpecialization

/-- Simplified bootstrap plug-in tuning estimator
$\hat\lambda = \frac{\widehat{\mathrm{Cov}}(Y, \bar f(X))}
{(1 + n / N)\widehat{\mathrm{Var}}(\bar f(\tilde X))}$ for scalar mean estimation
$\ell_\theta(x, y) = (y - \theta)^2$, independent of the pilot parameter. -/
def bootstrapLambdaHatMean {𝒳 : Type*} {n N B : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → ℝ) : ℝ :=
  let S := bootstrapOutOfBagPairs I_boot
  let fbar := bootstrapAvgPredictor f_boot
  let yBar := (S.card : ℝ)⁻¹ * ∑ p ∈ S, Y p.2
  let fOobBar := (S.card : ℝ)⁻¹ * ∑ p ∈ S, f_boot p.1 (X p.2)
  let covHat := (S.card : ℝ)⁻¹ * ∑ p ∈ S, (Y p.2 - yBar) * (f_boot p.1 (X p.2) - fOobBar)
  let fTildeBar := (N : ℝ)⁻¹ * ∑ i : Fin N, fbar (Xtilde i)
  let varHat := (N : ℝ)⁻¹ * ∑ i : Fin N, (fbar (Xtilde i) - fTildeBar) ^ 2
  covHat / ((1 + (n : ℝ) / (N : ℝ)) * varHat)

/-- Definitional expansion of `bootstrapLambdaHatMean`. -/
lemma bootstrapLambdaHatMean_def {𝒳 : Type*} {n N B : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → ℝ) :
    bootstrapLambdaHatMean X Y Xtilde I_boot f_boot =
      let S := bootstrapOutOfBagPairs I_boot
      let fbar := bootstrapAvgPredictor f_boot
      let yBar := (S.card : ℝ)⁻¹ * ∑ p ∈ S, Y p.2
      let fOobBar := (S.card : ℝ)⁻¹ * ∑ p ∈ S, f_boot p.1 (X p.2)
      let covHat := (S.card : ℝ)⁻¹ * ∑ p ∈ S, (Y p.2 - yBar) * (f_boot p.1 (X p.2) - fOobBar)
      let fTildeBar := (N : ℝ)⁻¹ * ∑ i : Fin N, fbar (Xtilde i)
      let varHat := (N : ℝ)⁻¹ * ∑ i : Fin N, (fbar (Xtilde i) - fTildeBar) ^ 2
      covHat / ((1 + (n : ℝ) / (N : ℝ)) * varHat) := by rfl

private lemma empiricalCrossCov_const_sub_fin_one {α : Type*} (S : Finset α)
    (c : ℝ) (a b : α → ℝ) :
    empiricalCrossCovMatrix S
      (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (c - a i)))
      (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (c - b i))) 0 0 =
      4 * ((S.card : ℝ)⁻¹ * ∑ i ∈ S,
        (a i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, a j) * (b i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, b j)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    have hmean : ∀ g : α → ℝ,
        empiricalMean S (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (c - g i))) 0 =
          2 * c - 2 * ((S.card : ℝ)⁻¹ * ∑ j ∈ S, g j) := fun g ↦ by
      simp only [empiricalMean_apply]
      have hlin : ∑ j ∈ S, 2 * (c - g j) = (S.card : ℝ) * (2 * c) - 2 * ∑ j ∈ S, g j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [hlin]
      field_simp [hcard]
    rw [empiricalCrossCovMatrix_apply, hmean a, hmean b]
    have hterm : ∀ i : α,
        (2 * (c - a i) - (2 * c - 2 * ((S.card : ℝ)⁻¹ * ∑ j ∈ S, a j))) *
          (2 * (c - b i) - (2 * c - 2 * ((S.card : ℝ)⁻¹ * ∑ j ∈ S, b j))) =
        4 * ((a i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, a j) *
          (b i - (S.card : ℝ)⁻¹ * ∑ j ∈ S, b j)) := fun _ ↦ by ring
    simp only [hterm, ← Finset.mul_sum]
    ring

/-- For 1D mean estimation (`I₀ = Fin 1`, squared-error loss `(y - θ 0)^2` with gradient
`2(θ 0 - y)` and constant Hessian `2 • 1`, `0 < n`), `bootstrapLambdaHat` reduces
identically to `bootstrapLambdaHatMean` for every pilot parameter `θ_hat`. -/
theorem bootstrapLambdaHat_mean_eq {𝒳 : Type*} {n N B : ℕ} (hn : 0 < n)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (Xtilde : Fin N → 𝒳)
    (I_boot : Fin B → Finset (Fin n)) (f_boot : Fin B → 𝒳 → ℝ)
    (θ_hat : EuclideanSpace ℝ (Fin 1)) :
    bootstrapLambdaHat
      (fun _ _ _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun θ _ y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (θ 0 - y)))
      X Y Xtilde I_boot f_boot θ_hat =
      bootstrapLambdaHatMean X Y Xtilde I_boot f_boot := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hH : empiricalHessian
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : 𝒳) (_ : ℝ) ↦
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) X Y θ_hat =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j k; fin_cases j; fin_cases k
    simp [empiricalHessian_apply, hn0]
  have hInv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul]
  have hCov := empiricalCrossCov_const_sub_fin_one (bootstrapOutOfBagPairs I_boot) (θ_hat 0)
    (fun p ↦ Y p.2) (fun p ↦ f_boot p.1 (X p.2))
  have hVar := empiricalCrossCov_const_sub_fin_one (Finset.univ : Finset (Fin N)) (θ_hat 0)
    (fun i ↦ bootstrapAvgPredictor f_boot (Xtilde i))
    (fun i ↦ bootstrapAvgPredictor f_boot (Xtilde i))
  simp only [empiricalCrossCovMatrix_self_eq_empiricalCovMatrix, Finset.card_univ,
    Fintype.card_fin, ← sq] at hVar
  rw [bootstrapLambdaHat_def, lambdaHat_def, hH, hInv, bootstrapUnlabeledGradCov_def,
    bootstrapCrossGradCov_def, bootstrapLambdaHatMean_def]
  simp only [Matrix.trace_fin_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    hCov, hVar]
  set covS : ℝ := ((bootstrapOutOfBagPairs I_boot).card : ℝ)⁻¹ *
    ∑ p ∈ bootstrapOutOfBagPairs I_boot,
      (Y p.2 - ((bootstrapOutOfBagPairs I_boot).card : ℝ)⁻¹ *
        ∑ q ∈ bootstrapOutOfBagPairs I_boot, Y q.2) *
      (f_boot p.1 (X p.2) - ((bootstrapOutOfBagPairs I_boot).card : ℝ)⁻¹ *
        ∑ q ∈ bootstrapOutOfBagPairs I_boot, f_boot q.1 (X q.2))
  set varU : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N,
    (bootstrapAvgPredictor f_boot (Xtilde i) -
      (N : ℝ)⁻¹ * ∑ j : Fin N, bootstrapAvgPredictor f_boot (Xtilde j)) ^ 2
  have hnum : 2⁻¹ * (2⁻¹ * (4 * covS + 4 * covS)) = 2 * covS := by ring
  have hden : 2 * (1 + (n : ℝ) / (N : ℝ)) * (2⁻¹ * (2⁻¹ * (4 * varU))) =
      2 * ((1 + (n : ℝ) / (N : ℝ)) * varU) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

end MeanSpecialization

section PlugInConsistency

private lemma continuousAt_matrix_inv {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {H_star : Matrix I₀ I₀ ℝ} (hH : IsUnit H_star.det) :
    ContinuousAt (fun H : Matrix I₀ I₀ ℝ ↦ H⁻¹) H_star := by
  have hdet_ne : H_star.det ≠ 0 := isUnit_iff_ne_zero.mp hH
  have hfun : (fun H : Matrix I₀ I₀ ℝ ↦ H⁻¹) = fun H ↦ (H.det)⁻¹ • H.adjugate := by
    ext H j k
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((continuousAt_inv₀ hdet_ne).comp
    continuous_id.matrix_det.continuousAt).smul continuous_id.matrix_adjugate.continuousAt

private lemma continuous_matrix_trace {I₀ : Type*} [Fintype I₀] :
    Continuous (fun M : Matrix I₀ I₀ ℝ ↦ Matrix.trace M) := by
  unfold Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)

private lemma measureReal_biUnion_finset_le {Ω β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Finset β) (E : β → Set Ω) :
    P.real (⋃ b ∈ T, E b) ≤ ∑ b ∈ T, P.real (E b) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (measureReal_union_le (E a) (⋃ b ∈ s, E b)) (add_le_add_right ih _)

/-- Plug-in consistency in probability of `lambdaHat`: if `IsUnit H_star.det`,
`0 < tr(H_star⁻¹ Var(g_fbar) H_star⁻¹)`, `0 ≤ r`, `(n m : ℝ) / (N m : ℝ) → r`, and the matrix
estimators `(H_hat m, V_fbar_hat m, Cov_hat m)` converge entrywise in probability under `P m` to
`(H_star, Var(g_fbar), Cov(g_true, g_fbar))`, then `lambdaHat` converges in probability to
`lambdaOpt P_XY H_star g_true g_fbar r`. -/
theorem tendsto_measureReal_lambdaHat_sub_lambdaOpt_ge {ι 𝒳 𝒴 I₀ : Type*} {l : Filter ι}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ι) → Measure (Ω m)}
    [∀ m, IsFiniteMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)}
    {H_star : Matrix I₀ I₀ ℝ} (hH_unit : IsUnit H_star.det)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (htr : 0 < Matrix.trace
      (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹))
    {r : ℝ} (hr_nn : 0 ≤ r) {n N : ι → ℕ}
    (hr : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) l (𝓝 r))
    {H_hat V_fbar_hat Cov_hat : (m : ι) → Ω m → Matrix I₀ I₀ ℝ}
    (hH : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real {ω | η ≤ |H_hat m ω j k - H_star j k|}) l (𝓝 0))
    (hV : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real
        {ω | η ≤ |V_fbar_hat m ω j k -
          crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar j k|}) l (𝓝 0))
    (hC : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real
        {ω | η ≤ |Cov_hat m ω j k -
          crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |lambdaHat (H_hat m ω) (V_fbar_hat m ω) (Cov_hat m ω) (n m) (N m) -
        lambdaOpt P_XY H_star g_true g_fbar r|}) l (𝓝 0) := by
  set V_star : Matrix I₀ I₀ ℝ := crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar
  set C_star : Matrix I₀ I₀ ℝ := crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1)
  let Φ : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ → ℝ := fun p ↦
    let H : Matrix I₀ I₀ ℝ := Matrix.of p.1
    let V : Matrix I₀ I₀ ℝ := Matrix.of p.2.1
    let C : Matrix I₀ I₀ ℝ := Matrix.of p.2.2.1
    let q : ℝ := p.2.2.2
    Matrix.trace (H⁻¹ * (C + C.transpose) * H⁻¹) /
      (2 * (1 + q) * Matrix.trace (H⁻¹ * V * H⁻¹))
  let p_star : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ :=
    (fun j k ↦ H_star j k, fun j k ↦ V_star j k, fun j k ↦ C_star j k, r)
  have hH_of : Matrix.of p_star.1 = H_star := by ext j k; rfl
  have hV_of : Matrix.of p_star.2.1 = V_star := by ext j k; rfl
  have hC_of : Matrix.of p_star.2.2.1 = C_star := by ext j k; rfl
  have hC_tr : C_star.transpose = crossCovMatrix P_XY (fun z ↦ g_fbar z.1) g_true := by
    ext j k
    simp [C_star, crossCovMatrix_apply, covariance_comm]
  have hΦ_star : Φ p_star = lambdaOpt P_XY H_star g_true g_fbar r := by
    dsimp only [Φ]
    rw [hH_of, hV_of, hC_of, hC_tr, lambdaOpt_def]
  have hH_cont : Continuous
      (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦ Matrix.of p.1) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hHinv_cont : ContinuousAt
      (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦
        (Matrix.of p.1)⁻¹) p_star :=
    ContinuousAt.comp
      (show ContinuousAt (fun H : Matrix I₀ I₀ ℝ ↦ H⁻¹) (Matrix.of p_star.1) by
        rw [hH_of]; exact continuousAt_matrix_inv hH_unit)
      hH_cont.continuousAt
  have hnum_cont : ContinuousAt
      (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦
        Matrix.trace ((Matrix.of p.1)⁻¹ *
          (Matrix.of p.2.2.1 + (Matrix.of p.2.2.1).transpose) *
          (Matrix.of p.1)⁻¹)) p_star := by
    have hC0_cont : Continuous
        (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦ Matrix.of p.2.2.1) :=
      continuous_matrix fun i j ↦ (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have hC_cont : Continuous
        (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦
          Matrix.of p.2.2.1 + (Matrix.of p.2.2.1).transpose) :=
      hC0_cont.add hC0_cont.matrix_transpose
    exact continuous_matrix_trace.continuousAt.comp
      ((hHinv_cont.mul hC_cont.continuousAt).mul hHinv_cont)
  have hden_cont : ContinuousAt
      (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦
        2 * (1 + p.2.2.2) *
          Matrix.trace ((Matrix.of p.1)⁻¹ * Matrix.of p.2.1 * (Matrix.of p.1)⁻¹)) p_star := by
    have hq_cont : Continuous
        (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦ 2 * (1 + p.2.2.2)) :=
      continuous_const.mul (continuous_const.add
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hV_cont : Continuous
        (fun p : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ ↦ Matrix.of p.2.1) :=
      continuous_matrix fun i j ↦
        (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    exact hq_cont.continuousAt.mul
      (continuous_matrix_trace.continuousAt.comp
        ((hHinv_cont.mul hV_cont.continuousAt).mul hHinv_cont))
  have hden_ne : 2 * (1 + p_star.2.2.2) *
      Matrix.trace ((Matrix.of p_star.1)⁻¹ * Matrix.of p_star.2.1 *
        (Matrix.of p_star.1)⁻¹) ≠ 0 := by
    rw [hH_of, hV_of]
    exact (mul_pos (mul_pos zero_lt_two (by dsimp [p_star]; linarith)) htr).ne'
  have hΦ_cont : ContinuousAt Φ p_star := hnum_cont.div hden_cont hden_ne
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont ε hε
  have hr_ev : ∀ᶠ m in l, |(n m : ℝ) / (N m : ℝ) - r| < η := by
    have ht := (Metric.tendsto_nhds.mp hr) η hη_pos
    filter_upwards [ht] with m hm
    simpa [Real.dist_eq] using hm
  let pairs : Finset (I₀ × I₀) := Finset.univ
  let bound : ι → ℝ := fun m ↦ ∑ jk ∈ pairs,
    ((P m).real {ω | η ≤ |H_hat m ω jk.1 jk.2 - H_star jk.1 jk.2|} +
      (P m).real {ω | η ≤ |V_fbar_hat m ω jk.1 jk.2 - V_star jk.1 jk.2|} +
      (P m).real {ω | η ≤ |Cov_hat m ω jk.1 jk.2 - C_star jk.1 jk.2|})
  have hbound_tend : Tendsto bound l (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _jk ∈ pairs, ((0 : ℝ) + 0 + 0) := by simp
    rw [hzero]
    exact tendsto_finsetSum pairs fun jk _ ↦
      ((hH jk.1 jk.2 η hη_pos).add (hV jk.1 jk.2 η hη_pos)).add (hC jk.1 jk.2 η hη_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hr_ev] with m hrm
  let E : I₀ × I₀ → Set (Ω m) := fun jk ↦
    ({ω | η ≤ |H_hat m ω jk.1 jk.2 - H_star jk.1 jk.2|} ∪
      {ω | η ≤ |V_fbar_hat m ω jk.1 jk.2 - V_star jk.1 jk.2|}) ∪
      {ω | η ≤ |Cov_hat m ω jk.1 jk.2 - C_star jk.1 jk.2|}
  have hsub : {ω : Ω m | ε ≤ |lambdaHat (H_hat m ω) (V_fbar_hat m ω) (Cov_hat m ω) (n m) (N m) -
      lambdaOpt P_XY H_star g_true g_fbar r|} ⊆ ⋃ jk ∈ pairs, E jk := by
    intro ω hω
    rw [Set.mem_iUnion₂]
    by_contra! hnot
    have hnot' (j k : I₀) :
        |H_hat m ω j k - H_star j k| < η ∧
        |V_fbar_hat m ω j k - V_star j k| < η ∧
        |Cov_hat m ω j k - C_star j k| < η := by
      have h := hnot (j, k) (Finset.mem_univ _)
      simp only [E, mem_union, mem_ofPred_eq, not_or, not_le] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    let p_ω : (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × (I₀ → I₀ → ℝ) × ℝ :=
      (fun j k ↦ H_hat m ω j k, fun j k ↦ V_fbar_hat m ω j k,
        fun j k ↦ Cov_hat m ω j k, (n m : ℝ) / (N m : ℝ))
    have hdist_H : dist p_ω.1 p_star.1 < η :=
      (dist_pi_lt_iff hη_pos).mpr fun j ↦ (dist_pi_lt_iff hη_pos).mpr fun k ↦ by
        simpa [p_ω, p_star, Real.dist_eq] using (hnot' j k).1
    have hdist_V : dist p_ω.2.1 p_star.2.1 < η :=
      (dist_pi_lt_iff hη_pos).mpr fun j ↦ (dist_pi_lt_iff hη_pos).mpr fun k ↦ by
        simpa [p_ω, p_star, Real.dist_eq] using (hnot' j k).2.1
    have hdist_C : dist p_ω.2.2.1 p_star.2.2.1 < η :=
      (dist_pi_lt_iff hη_pos).mpr fun j ↦ (dist_pi_lt_iff hη_pos).mpr fun k ↦ by
        simpa [p_ω, p_star, Real.dist_eq] using (hnot' j k).2.2
    have hdist_q : dist p_ω.2.2.2 p_star.2.2.2 < η := by
      simpa [p_ω, p_star, Real.dist_eq] using hrm
    have hdist_p : dist p_ω p_star < η := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt hdist_H (max_lt hdist_V (max_lt hdist_C hdist_q))
    have hΦ_ω : Φ p_ω = lambdaHat (H_hat m ω) (V_fbar_hat m ω) (Cov_hat m ω) (n m) (N m) := by
      have h1 : Matrix.of p_ω.1 = H_hat m ω := by ext j k; rfl
      have h2 : Matrix.of p_ω.2.1 = V_fbar_hat m ω := by ext j k; rfl
      have h3 : Matrix.of p_ω.2.2.1 = Cov_hat m ω := by ext j k; rfl
      dsimp only [Φ]
      rw [h1, h2, h3, lambdaHat_def]
    have hlt := hη_ball hdist_p
    rw [hΦ_ω, hΦ_star, Real.dist_eq] at hlt
    exact not_lt_of_ge hω hlt
  calc
    (P m).real
        {ω | ε ≤ |lambdaHat (H_hat m ω) (V_fbar_hat m ω) (Cov_hat m ω) (n m) (N m) -
          lambdaOpt P_XY H_star g_true g_fbar r|}
      ≤ (P m).real (⋃ jk ∈ pairs, E jk) := measureReal_mono_any (P := P m) hsub
    _ ≤ ∑ jk ∈ pairs, (P m).real (E jk) := measureReal_biUnion_finset_le pairs E
    _ ≤ bound m := Finset.sum_le_sum fun jk _ ↦ by
        have u1 := measureReal_union_le (μ := P m)
          ({ω | η ≤ |H_hat m ω jk.1 jk.2 - H_star jk.1 jk.2|} ∪
            {ω | η ≤ |V_fbar_hat m ω jk.1 jk.2 - V_star jk.1 jk.2|})
          {ω | η ≤ |Cov_hat m ω jk.1 jk.2 - C_star jk.1 jk.2|}
        have u2 := measureReal_union_le (μ := P m)
          {ω | η ≤ |H_hat m ω jk.1 jk.2 - H_star jk.1 jk.2|}
          {ω | η ≤ |V_fbar_hat m ω jk.1 jk.2 - V_star jk.1 jk.2|}
        linarith

/-- Plug-in consistency in probability of the `[0, 1]`-clipped tuning estimator
`clipUnit (lambdaHat ...) →ᵖ clipUnit (lambdaOpt ...)`. -/
theorem tendsto_measureReal_clipUnit_lambdaHat_ge {ι 𝒳 𝒴 I₀ : Type*} {l : Filter ι}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ι) → Measure (Ω m)}
    [∀ m, IsFiniteMeasure (P m)] {P_XY : Measure (𝒳 × 𝒴)}
    {H_star : Matrix I₀ I₀ ℝ} (hH_unit : IsUnit H_star.det)
    {g_true : 𝒳 × 𝒴 → EuclideanSpace ℝ I₀} {g_fbar : 𝒳 → EuclideanSpace ℝ I₀}
    (htr : 0 < Matrix.trace
      (H_star⁻¹ * crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar * H_star⁻¹))
    {r : ℝ} (hr_nn : 0 ≤ r) {n N : ι → ℕ}
    (hr : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) l (𝓝 r))
    {H_hat V_fbar_hat Cov_hat : (m : ι) → Ω m → Matrix I₀ I₀ ℝ}
    (hH : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real {ω | η ≤ |H_hat m ω j k - H_star j k|}) l (𝓝 0))
    (hV : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real
        {ω | η ≤ |V_fbar_hat m ω j k -
          crossCovMatrix (P_XY.map Prod.fst) g_fbar g_fbar j k|}) l (𝓝 0))
    (hC : ∀ (j k : I₀) (η : ℝ), 0 < η →
      Tendsto (fun m ↦ (P m).real
        {ω | η ≤ |Cov_hat m ω j k -
          crossCovMatrix P_XY g_true (fun z ↦ g_fbar z.1) j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |clipUnit (lambdaHat (H_hat m ω) (V_fbar_hat m ω) (Cov_hat m ω) (n m) (N m)) -
        clipUnit (lambdaOpt P_XY H_star g_true g_fbar r)|}) l (𝓝 0) := by
  have hbase := tendsto_measureReal_lambdaHat_sub_lambdaOpt_ge hH_unit htr hr_nn hr hH hV hC hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun m ↦ measureReal_mono_any (P := P m) fun ω hω ↦
      le_trans hω (abs_clipUnit_sub_le _ _))

end PlugInConsistency

end PlugInTuningAndAlgorithm

/-! ### 5. Two-Dimensional Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete 2D (`I₀ = Fin 2`) finite-sample and bootstrap witness verifying jointly:
equal-sized 2-fold assignment, positive-definite (invertible) `empiricalHessian`, nonzero
positive-semidefinite `bootstrapUnlabeledGradCov`, nonempty `bootstrapOutOfBagPairs`, interior
plug-in tuning parameter `bootstrapLambdaHat ∈ Set.Ioo (0 : ℝ) 1`, distinct pilot and final
minimizers (`θ_pilot ≠ θ_final`), and simultaneous satisfaction of `IsAlgorithm1TunedCppi` and
`IsClippedAlgorithm1TunedCppi`. -/
theorem exists_bootstrap_estimation_witness :
    ∃ (loss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) → ℝ)
      (hessLoss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (gradLoss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (X Y Xtilde : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (fold : Fin 2 → Fin 2)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (I_boot : Fin 2 → Finset (Fin 2))
      (f_boot : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (lam₁ : ℝ) (θ_pilot : EuclideanSpace ℝ (Fin 2))
      (lam_hat : ℝ) (θ_final : EuclideanSpace ℝ (Fin 2)),
      IsEqualSizeFold fold ∧
      (empiricalHessian hessLoss X Y θ_pilot).PosDef ∧
      IsUnit (empiricalHessian hessLoss X Y θ_pilot).det ∧
      (bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_pilot).PosSemidef ∧
      bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_pilot ≠ 0 ∧
      (bootstrapOutOfBagPairs I_boot).Nonempty ∧
      lam_hat = 1 / 2 ∧
      lam_hat ∈ Set.Ioo (0 : ℝ) 1 ∧
      θ_pilot ≠ θ_final ∧
      IsAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final ∧
      IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
        lam₁ θ_pilot lam_hat θ_final := by
  let loss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun θ _ y ↦ (1 / 2 : ℝ) * ((θ 0 - y 0) ^ 2 + (θ 1 - y 1) ^ 2)
  let hessLoss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ ↦ 1
  let gradLoss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ _ y ↦ WithLp.toLp 2 ![θ 0 - y 0, θ 1 - y 1]
  let eplus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let eminus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![eplus, eminus]
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![eplus, eminus]
  let Xtilde : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u0, u1]
  let fold : Fin 2 → Fin 2 := id
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let I_boot : Fin 2 → Finset (Fin 2) := fun b ↦ {b}
  let f_boot : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let θ_pilot : EuclideanSpace ℝ (Fin 2) := 0
  let θ_final : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hfold : IsEqualSizeFold fold := fun k ↦ by fin_cases k <;> decide
  have hH_eq : empiricalHessian hessLoss X Y θ_pilot = 1 := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [empiricalHessian_apply, hessLoss]
  have hH_pd : (empiricalHessian hessLoss X Y θ_pilot).PosDef := hH_eq ▸ Matrix.PosDef.one
  have hH_unit : IsUnit (empiricalHessian hessLoss X Y θ_pilot).det :=
    isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'
  have hAvg : ∀ x, bootstrapAvgPredictor f_boot x = x :=
    bootstrapAvgPredictor_const zero_lt_two id
  have hV_entry : ∀ j k : Fin 2,
      bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_pilot j k =
        if j = k then 1 else -1 := by
    intro j k
    rw [bootstrapUnlabeledGradCov_def, empiricalCovMatrix_apply]
    simp only [hAvg, empiricalMean_apply, Finset.card_univ, Fintype.card_fin]
    fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, gradLoss, Xtilde, u0, u1, θ_pilot] <;> norm_num
  have hV_ne : bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_pilot ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [hV_entry 0 0] at h00
    norm_num at h00
  have hoob_eq : bootstrapOutOfBagPairs I_boot = {(0, 1), (1, 0)} := by decide
  have hoob_ne : (bootstrapOutOfBagPairs I_boot).Nonempty := ⟨(0, 1), by simp [I_boot]⟩
  have hCov_entry : ∀ j k : Fin 2,
      bootstrapCrossGradCov gradLoss X Y I_boot f_boot θ_pilot j k = 1 := by
    intro j k
    rw [bootstrapCrossGradCov_def, empiricalCrossCovMatrix_apply, hoob_eq]
    have hcard : ({((0 : Fin 2), (1 : Fin 2)), (1, 0)} : Finset (Fin 2 × Fin 2)).card = 2 := by
      decide
    have hnotmem : ((0 : Fin 2), (1 : Fin 2)) ∉ ({((1 : Fin 2), (0 : Fin 2))} :
        Finset (Fin 2 × Fin 2)) := by decide
    simp only [empiricalMean_apply, hcard, Finset.sum_insert hnotmem, Finset.sum_singleton]
    fin_cases j <;> fin_cases k <;>
      simp [gradLoss, X, Y, f_boot, eplus, eminus, θ_pilot] <;> norm_num
  have hInv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hlam_eq : bootstrapLambdaHat hessLoss gradLoss X Y Xtilde I_boot f_boot θ_pilot =
      1 / 2 := by
    rw [bootstrapLambdaHat_def, lambdaHat_def, hH_eq, hInv1]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.add_apply, Matrix.transpose_apply, hCov_entry, hV_entry, ↓reduceIte]
    norm_num
  have hpilot_min : IsTunedCppiMinimizer loss X Y Xtilde fold f 0 θ_pilot := by
    rw [isTunedCppiMinimizer_zero_iff, isErmMinimizer_iff]
    intro θ'
    simp only [ermLoss_apply, Fin.sum_univ_two, loss, X, Y, eplus, eminus, θ_pilot]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
    nlinarith [sq_nonneg (θ' 0), sq_nonneg (θ' 1)]
  have hfinal_min : IsTunedCppiMinimizer loss X Y Xtilde fold f (1 / 2) θ_final := by
    rw [isTunedCppiMinimizer_iff]
    intro θ'
    have hf0 : Finset.univ.filter (fun i : Fin 2 ↦ fold i = 0) = {0} := by decide
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ fold i = 1) = {1} := by decide
    have hval : ∀ θ : EuclideanSpace ℝ (Fin 2),
        tunedCppiLoss loss X Y Xtilde fold f (1 / 2) θ =
          (1 / 2 : ℝ) * ((θ 0 - 1 / 2) ^ 2 + (θ 1 - 1 / 2) ^ 2) + 5 / 4 := by
      intro θ
      rw [tunedCppiLoss_apply]
      simp only [Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, loss, X, Y, Xtilde, f,
        eplus, eminus, u0, u1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hval θ_final, hval θ']
    have hθf0 : θ_final 0 = 1 / 2 := rfl
    have hθf1 : θ_final 1 = 1 / 2 := rfl
    rw [hθf0, hθf1]
    nlinarith [sq_nonneg (θ' 0 - 1 / 2), sq_nonneg (θ' 1 - 1 / 2)]
  have hne_θ : θ_pilot ≠ θ_final := by
    intro heq
    have h0 : θ_pilot 0 = θ_final 0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    change (0 : ℝ) = 1 / 2 at h0
    norm_num at h0
  have halg : IsAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
      0 θ_pilot (1 / 2) θ_final :=
    ⟨⟨le_rfl, zero_le_one⟩, hpilot_min, hlam_eq.symm, hfinal_min⟩
  have hclip : IsClippedAlgorithm1TunedCppi loss hessLoss gradLoss X Y Xtilde fold f I_boot f_boot
      0 θ_pilot (1 / 2) θ_final :=
    halg.isClippedAlgorithm1TunedCppi ⟨by norm_num, by norm_num⟩
  exact ⟨loss, hessLoss, gradLoss, X, Y, Xtilde, fold, f, I_boot, f_boot, 0, θ_pilot, 1 / 2,
    θ_final, hfold, hH_pd, hH_unit,
    posSemidef_bootstrapUnlabeledGradCov gradLoss Xtilde f_boot θ_pilot, hV_ne, hoob_ne, rfl,
    ⟨by norm_num, by norm_num⟩, hne_θ, halg, hclip⟩

end NonVacuityWitness

end Papers.arxiv_2405_15415
