module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Welz, Patrick Mair, Andreas Alfons,
   "Robust Estimation of Polychoric Correlation", arXiv:2407.18835 (v1),
   https://arxiv.org/abs/2407.18835, DOI: https://doi.org/10.1017/psy.2025.10066. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18835.Model
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Topology.Order.Compact

/-!
# Empirical Frequency CLT, Finite-Sample Robust Estimator, and Consistency in Probability

Formalizes the multinomial covariance matrix `multinomialCovMatrix` (`diag(f) - f fᵀ`), Euclidean
cell indicators (`cellIndicatorVec`) and empirical frequency vectors (`toCellEuclidean`,
`empiricalFreqEuclidean`), the latent-discretization i.i.d. bridge under Huber partial
misspecification, the multivariate central limit theorem and consistency in probability for
empirical relative frequencies and two-step quantile threshold estimators, compact uniform loss
convergence, the measurable finite-sample robust polychoric estimator (`polychoricTableEstimator`,
`polychoricSampleEstimator`), and consistency in probability of approximate and exact robust
polychoric estimators (`θ̂_N →ᵖ θ₀`, including unconditional zero-contamination consistency at
every tuning constant `c : ℝ≥0∞`).

## Source correspondence

Formalizes `robpolycor.tex` (`arXiv:2407.18835v1`) under standard
Lean axioms: Section 3.2 (`(eq:MLE)` lines 329–336, `(eq:twostep)` lines 349–353), Section 5.1
(lines 430–464, `(eq:estimator)` line 460, line 488), Section 5.2 (lines 510–531, 553–563), and
Appendix A.1 (`\label{sec:asymptotics}`, lines 1036–1040, 1079–1091, and consistency part `(1100)`
of `\label{thm:main}` on lines 1096–1101).
-/

public section

namespace Papers.arxiv_2407_18835

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Multinomial covariance matrix `Ω = diag(f) - f fᵀ` -/

/-- Multinomial cell-frequency covariance matrix `diag(f) - f fᵀ`. -/
def multinomialCovMatrix {ι : Type*} [DecidableEq ι] (f : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal f - Matrix.vecMulVec f f
theorem multinomialCovMatrix_def {ι : Type*} [DecidableEq ι] (f : ι → ℝ) :
    multinomialCovMatrix f = Matrix.diagonal f - Matrix.vecMulVec f f := by rfl
@[simp] theorem multinomialCovMatrix_apply {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (i j : ι) :
    multinomialCovMatrix f i j = (if i = j then f i else 0) - f i * f j := by
  simp [multinomialCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- The multinomial covariance matrix `diag(f) - f fᵀ` is symmetric. -/
theorem isSymm_multinomialCovMatrix {ι : Type*} [DecidableEq ι] (f : ι → ℝ) :
    (multinomialCovMatrix f).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  simp only [multinomialCovMatrix_apply, mul_comm (f j)]
  by_cases h : j = i
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The multinomial covariance matrix `diag(f) - f fᵀ` is real Hermitian. -/
theorem isHermitian_multinomialCovMatrix {ι : Type*} [DecidableEq ι] (f : ι → ℝ) :
    (multinomialCovMatrix f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_multinomialCovMatrix f)

/-- Quadratic form identity `vᵀ (diag(f) - f fᵀ) v = ∑ i, f i * v i ^ 2 - (∑ i, f i * v i) ^ 2`. -/
theorem dotProduct_mulVec_multinomialCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f v : ι → ℝ) : dotProduct v (multinomialCovMatrix f *ᵥ v) =
      (∑ i : ι, f i * v i ^ 2) - (∑ i : ι, f i * v i) ^ 2 := by
  have h1 : dotProduct v (Matrix.diagonal f *ᵥ v) = ∑ i : ι, f i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_diagonal]; ring
  have h2 : dotProduct v (Matrix.vecMulVec f f *ᵥ v) = (∑ i : ι, f i * v i) ^ 2 := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [multinomialCovMatrix_def, Matrix.sub_mulVec, dotProduct_sub, h1, h2]

/-- Centered variance form `vᵀ (diag(f) - f fᵀ) v = ∑ i, f i * (v i - ∑ j, f j * v j) ^ 2` when
`∑ i, f i = 1`. -/
theorem dotProduct_mulVec_multinomialCovMatrix_of_sum_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : ι → ℝ} (hf_sum : ∑ i : ι, f i = 1) (v : ι → ℝ) :
    dotProduct v (multinomialCovMatrix f *ᵥ v) =
      ∑ i : ι, f i * (v i - ∑ j : ι, f j * v j) ^ 2 := by
  let μ := ∑ j : ι, f j * v j
  have hexp : ∑ i : ι, f i * (v i - μ) ^ 2 =
      (∑ i : ι, f i * v i ^ 2) - 2 * μ * (∑ i : ι, f i * v i) + (∑ i : ι, f i) * μ ^ 2 := by
    simp_rw [show ∀ i : ι, f i * (v i - μ) ^ 2 =
      f i * v i ^ 2 - 2 * μ * (f i * v i) + f i * μ ^ 2 from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [dotProduct_mulVec_multinomialCovMatrix, show ∑ i : ι, f i * (v i - ∑ j, f j * v j) ^ 2 =
    ∑ i : ι, f i * (v i - μ) ^ 2 from rfl, hexp, hf_sum]; dsimp [μ]; ring

/-- For any probability vector `f ≥ 0` with `∑ i, f i = 1`, `multinomialCovMatrix f` is positive
semidefinite. -/
theorem posSemidef_multinomialCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hf_sum : ∑ i : ι, f i = 1) : (multinomialCovMatrix f).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_multinomialCovMatrix f, fun v ↦ by
    simp only [star_trivial, dotProduct_mulVec_multinomialCovMatrix_of_sum_eq_one hf_sum]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (sq_nonneg _)⟩

/-- The nullspace of `multinomialCovMatrix f` for a strictly positive probability vector `f`
consists strictly of constant vectors. -/
theorem eq_of_dotProduct_mulVec_multinomialCovMatrix_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f v : ι → ℝ} (hf : ∀ i, 0 < f i) (hf_sum : ∑ i : ι, f i = 1)
    (hzero : dotProduct v (multinomialCovMatrix f *ᵥ v) = 0) (i j : ι) : v i = v j := by
  rw [dotProduct_mulVec_multinomialCovMatrix_of_sum_eq_one hf_sum] at hzero
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    fun k _ ↦ mul_nonneg (hf k).le (sq_nonneg _)).mp hzero
  have hv (k : ι) : v k = ∑ l : ι, f l * v l := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_left (hf k).ne'
  exact (hv i).trans (hv j).symm

/-! ### 2. Categorical i.i.d. model, empirical CLT, and two-step threshold consistency -/

/-- One-hot Euclidean basis vector `e_{cell}` in `EuclideanSpace ℝ (Fin K_X × Fin K_Y)`. -/
noncomputable def cellIndicatorVec {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    EuclideanSpace ℝ (Fin K_X × Fin K_Y) := EuclideanSpace.single cell 1
theorem cellIndicatorVec_def {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    cellIndicatorVec cell = EuclideanSpace.single cell 1 := by rfl
@[simp] theorem cellIndicatorVec_apply {K_X K_Y : ℕ} (cell c : Fin K_X × Fin K_Y) :
    cellIndicatorVec cell c = if c = cell then 1 else 0 := by
  simp [cellIndicatorVec, PiLp.single_apply]

/-- Every cell indicator vector `cellIndicatorVec cell` has unit Euclidean norm. -/
theorem norm_cellIndicatorVec {K_X K_Y : ℕ} (cell : Fin K_X × Fin K_Y) :
    ‖cellIndicatorVec cell‖ = 1 := EuclideanSpace.orthonormal_single.1 cell

/-- Embeds a cell probability table into `EuclideanSpace ℝ (Fin K_X × Fin K_Y)`. -/
noncomputable def toCellEuclidean {K_X K_Y : ℕ} (f : Fin K_X × Fin K_Y → ℝ) :
    EuclideanSpace ℝ (Fin K_X × Fin K_Y) := WithLp.toLp 2 f
theorem toCellEuclidean_def {K_X K_Y : ℕ} (f : Fin K_X × Fin K_Y → ℝ) :
    toCellEuclidean f = WithLp.toLp 2 f := by rfl
@[simp] theorem toCellEuclidean_apply {K_X K_Y : ℕ} (f : Fin K_X × Fin K_Y → ℝ)
    (cell : Fin K_X × Fin K_Y) : toCellEuclidean f cell = f cell := by rfl

/-- Empirical relative frequency vector in `EuclideanSpace ℝ (Fin K_X × Fin K_Y)`. -/
noncomputable def empiricalFreqEuclidean {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y) :
    EuclideanSpace ℝ (Fin K_X × Fin K_Y) := toCellEuclidean (empiricalFreq sample)
theorem empiricalFreqEuclidean_def {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y) :
    empiricalFreqEuclidean sample = toCellEuclidean (empiricalFreq sample) := by rfl
@[simp] theorem empiricalFreqEuclidean_apply {K_X K_Y N : ℕ} (sample : Fin N → Fin K_X × Fin K_Y)
    (cell : Fin K_X × Fin K_Y) :
    empiricalFreqEuclidean sample cell = empiricalFreq sample cell := by rfl

/-- Sample-average representation `f̂ = N⁻¹ • ∑ k, e_{sample k}` in Euclidean cell space. -/
theorem empiricalFreqEuclidean_eq_inv_smul_sum {K_X K_Y N : ℕ}
    (sample : Fin N → Fin K_X × Fin K_Y) :
    empiricalFreqEuclidean sample = (N : ℝ)⁻¹ • ∑ k : Fin N, cellIndicatorVec (sample k) := by
  ext cell
  simp [empiricalFreqEuclidean_apply, empiricalFreq_eq_inv_mul_sum, PiLp.smul_apply, eq_comm]

private lemma abs_apply_le_norm_euclidean {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) (i : ι) : |w i| ≤ ‖w‖ := by
  classical
  have heq : ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ = w i := by
    simp [EuclideanSpace.inner_single_right]
  simpa [heq, EuclideanSpace.orthonormal_single.1 i] using
    abs_real_inner_le_norm w (EuclideanSpace.single i (1 : ℝ))

private lemma memLp_cellIndicatorVec_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K_X K_Y : ℕ} {Y : Ω → Fin K_X × Fin K_Y}
    (hY : AEMeasurable Y P) : MemLp (fun ω ↦ cellIndicatorVec (Y ω)) 2 P :=
  MemLp.of_bound ((measurable_of_countable cellIndicatorVec).comp_aemeasurable
    hY).aestronglyMeasurable 1 (.of_forall fun ω ↦ (norm_cellIndicatorVec (Y ω)).le)

private lemma integral_cellIndicatorVec_coord_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K_X K_Y : ℕ} {Y : Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hY : AEMeasurable Y P)
    (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) (c : Fin K_X × Fin K_Y) :
    ∫ ω, cellIndicatorVec (Y ω) c ∂P = f c := by
  let g : Fin K_X × Fin K_Y → ℝ := ({c} : Set _).indicator fun _ ↦ 1
  have hcomp (ω : Ω) : cellIndicatorVec (Y ω) c = g (Y ω) := by
    by_cases h : Y ω = c
    · subst h; simp [g]
    · simp [g, h, Ne.symm h]
  simp_rw [hcomp]
  rw [← integral_map hY (measurable_of_countable g).aestronglyMeasurable,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton c), smul_eq_mul, mul_one,
    Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton c),
    ← Measure.real]
  exact hf c

/-- Expectation of `cellIndicatorVec (Y ω)` equals the cell probability vector `toCellEuclidean f`.
-/
theorem integral_cellIndicatorVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} {Y : Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hY : Measurable Y)
    (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) :
    ∫ ω, cellIndicatorVec (Y ω) ∂P = toCellEuclidean f := by
  have hYa : AEMeasurable Y P := hY.aemeasurable
  have hLp := memLp_cellIndicatorVec_of_aemeasurable hYa
  have hcoord (j : Fin K_X × Fin K_Y) : MemLp (fun ω ↦ cellIndicatorVec (Y ω) j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hLp
  ext c
  rw [eval_integral_piLp (fun j ↦ (hcoord j).integrable one_le_two),
    integral_cellIndicatorVec_coord_of_aemeasurable hYa hf, toCellEuclidean_apply]

/-- Covariance matrix of `cellIndicatorVec (Y ω)` equals `multinomialCovMatrix f`. -/
theorem covMatrix_map_cellIndicatorVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} {Y : Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hY : Measurable Y)
    (hf : ∀ cell, P.real {ω | Y ω = cell} = f cell) :
    TauCeti.covMatrix (P.map (fun ω ↦ cellIndicatorVec (Y ω))) = multinomialCovMatrix f := by
  have hYa : AEMeasurable Y P := hY.aemeasurable
  have hLp := memLp_cellIndicatorVec_of_aemeasurable hYa
  refine Matrix.ext fun c₁ c₂ ↦ ?_
  have hc₁ : MemLp (fun ω ↦ cellIndicatorVec (Y ω) c₁) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) c₁).comp_memLp' hLp
  have hc₂ : MemLp (fun ω ↦ cellIndicatorVec (Y ω) c₂) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) c₂).comp_memLp' hLp
  rw [covMatrix_map_apply hLp c₁ c₂, covariance_eq_sub hc₁ hc₂,
    integral_cellIndicatorVec_coord_of_aemeasurable hYa hf c₁,
    integral_cellIndicatorVec_coord_of_aemeasurable hYa hf c₂, multinomialCovMatrix_apply]
  congr 1; by_cases h12 : c₁ = c₂
  · subst h12
    have hsq : ((fun ω ↦ cellIndicatorVec (Y ω) c₁) * fun ω ↦ cellIndicatorVec (Y ω) c₁) =
        fun ω ↦ cellIndicatorVec (Y ω) c₁ := by ext ω; by_cases h : c₁ = Y ω <;> simp [h]
    simp only [↓reduceIte]
    rw [hsq, integral_cellIndicatorVec_coord_of_aemeasurable hYa hf c₁]
  · have hzero : ((fun ω ↦ cellIndicatorVec (Y ω) c₁) * fun ω ↦ cellIndicatorVec (Y ω) c₂) =
        0 := by
      ext ω; by_cases h : c₁ = Y ω
      · subst h; simp [Ne.symm h12]
      · simp [h]
    simp only [h12, ↓reduceIte]
    rw [hzero, Pi.zero_def, integral_zero]

/-- Discretizing i.i.d. draws from `contaminatedLatentMeasure` yields i.i.d. categorical pairs with
cell probabilities `contaminatedCellProb`. -/
theorem iid_bivariateDiscretize_contaminatedLatentMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K_X K_Y : ℕ} [NeZero K_X] [NeZero K_Y]
    {θ_star : PolychoricParam K_X K_Y} (hθ : θ_star ∈ polychoricParamSet K_X K_Y)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H]
    {ξ η : ℕ → Ω → ℝ} (hindep : iIndepFun (fun i ω ↦ (ξ i ω, η i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (ξ i ω, η i ω))
      (contaminatedLatentMeasure (θ_star .corr) ε H) P) :
    let X : ℕ → Ω → Fin K_X × Fin K_Y := fun i ω ↦
      bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star) (ξ i ω, η i ω)
    iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      ∀ i cell, P.real {ω | X i ω = cell} = contaminatedCellProb θ_star ε H cell := by
  intro X
  have hdisc := measurable_bivariateDiscretize (rowThreshVec θ_star) (colThreshVec θ_star)
  refine ⟨hindep.comp (fun _ ↦ bivariateDiscretize _ _) (fun _ ↦ hdisc), fun i ↦ ?_,
    fun i cell ↦ measureReal_bivariateDiscretize_contaminatedLatentMeasure hθ hε H (hlaw i) cell⟩
  exact IdentDistrib.comp
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
    hdisc

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (g : ℕ → α) :
    ∑ k : Fin N, g k.val = ∑ k ∈ Finset.range N, g k :=
  Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Multivariate central limit theorem `√N • (f̂_N - f) →ᵈ N(0, diag(f) - f fᵀ)` for empirical
relative frequency vectors of i.i.d. contingency-table observations. -/
theorem tendstoInDistribution_empiricalFreqEuclidean {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K_X K_Y : ℕ} {X : ℕ → Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin K_X × Fin K_Y)}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell)
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCovMatrix f)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (empiricalFreqEuclidean (fun k : Fin N ↦ X k ω) - toCellEuclidean f))
      atTop Z (fun _ ↦ P) P' := by
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin K_X × Fin K_Y) := fun k ω ↦ cellIndicatorVec (X k ω)
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let ν : Measure (Fin K_X × Fin K_Y) := P.map (X 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX0).mpr inferInstance
  have hν_prob (c : Fin K_X × Fin K_Y) : ν.real {x | x = c} = f c := by
    rw [show {x | x = c} = ({c} : Set _) from rfl, Measure.real,
      Measure.map_apply_of_aemeasurable hX0 (measurableSet_singleton c), ← Measure.real]
    exact hf c
  have hcov : TauCeti.covMatrix (P.map (V 0)) = multinomialCovMatrix f := by
    rw [show V 0 = cellIndicatorVec ∘ X 0 from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_of_countable cellIndicatorVec).aemeasurable
        hX0]
    exact covMatrix_map_cellIndicatorVec measurable_id hν_prob
  have hmean : ∫ ω, V 0 ω ∂P = toCellEuclidean f := by
    dsimp only [V]
    rw [← integral_map hX0 (measurable_of_countable cellIndicatorVec).aestronglyMeasurable]
    exact integral_cellIndicatorVec measurable_id hν_prob
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ cellIndicatorVec) (fun _ ↦ measurable_of_countable _))
    (fun k ↦ (hident k).comp (measurable_of_countable _))
    (memLp_cellIndicatorVec_of_aemeasurable hX0) (hcov.symm ▸ hZ)
  have heq : (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (empiricalFreqEuclidean (fun k : Fin N ↦ X k ω) - toCellEuclidean f)) =
      fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ •
        (∑ k ∈ Finset.range N, V k ω - (N : ℝ) • ∫ ω', V 0 ω' ∂P) := by
    ext N ω c; rw [hmean]
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : (Real.sqrt (N : ℝ))⁻¹ = Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ := by
      have hself := Real.mul_self_sqrt hN_pos.le
      have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hN_pos.ne', hsqrt_ne]; linarith
    rw [empiricalFreqEuclidean_eq_inv_smul_sum, sum_fin_eq_sum_range N (fun k ↦ V k ω), hsq]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hN_pos.ne']
  exact heq ▸ hclt

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (max b 0 ^ 2)
  filter_upwards [eventually_ge_atTop M] with N hN
  exact (le_max_left b 0).trans <| (Real.sqrt_sq (le_max_right b 0)).symm.trans_le <|
    Real.sqrt_le_sqrt (hM.le.trans (Nat.cast_le.mpr hN))

/-- Consistency in probability `‖f̂_N - f‖ →ᵖ 0` of the empirical frequency vector in Euclidean
cell space. -/
theorem tendsto_measureReal_empiricalFreqEuclidean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} {X : ℕ → Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real
      {ω | η ≤ ‖empiricalFreqEuclidean (fun k : Fin N ↦ X k ω) - toCellEuclidean f‖})
      atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul tendsto_sqrt_natCast_atTop
    (tendstoInDistribution_empiricalFreqEuclidean hindep hident hf
      (HasLaw.id (μ := multivariateGaussian 0 (multinomialCovMatrix f)))) hη

/-- Coordinatewise consistency in probability `|f̂_N(cell) - f(cell)| →ᵖ 0` of empirical relative
frequencies. -/
theorem tendsto_measureReal_empiricalFreq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} {X : ℕ → Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) (cell : Fin K_X × Fin K_Y)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤ |empiricalFreq (fun k : Fin N ↦ X k ω) cell - f cell|})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω (hω : η ≤ _) ↦
    hω.trans (abs_apply_le_norm_euclidean
      (empiricalFreqEuclidean (fun k : Fin N ↦ X k ω) - toCellEuclidean f) cell))
    (tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hη)

private lemma continuousAt_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (gaussianReal 0 1).quantile p := by
  have hcont : ContinuousAt (fun u : ℝ ↦ Real.sqrt 2 * Real.erfInv (2 * u - 1)) p :=
    continuousAt_const.mul <| (Real.continuousAt_erfInv
      ⟨by linarith [hp.1], by linarith [hp.2]⟩).comp
      (f := fun u : ℝ ↦ 2 * u - 1) (by fun_prop)
  refine hcont.congr ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with u hu using (quantile_gaussianReal_zero_one hu).symm

private lemma tendsto_measureReal_continuousAt_comp_empiricalFreq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} {X : ℕ → Ω → Fin K_X × Fin K_Y}
    {f : Fin K_X × Fin K_Y → ℝ} {g : (Fin K_X × Fin K_Y → ℝ) → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) (hg : ContinuousAt g f)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤ |g (empiricalFreq (fun k : Fin N ↦ X k ω)) - g f|})
      atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin K_X × Fin K_Y) ↦ g v.ofLp)
      (toCellEuclidean f) :=
    hg.comp (PiLp.continuous_ofLp 2 (fun _ : Fin K_X × Fin K_Y ↦ ℝ)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hdist : dist (g (empiricalFreq (fun k : Fin N ↦ X k ω))) (g f) < η :=
    hδ (x := empiricalFreqEuclidean (fun k : Fin N ↦ X k ω)) (by simpa [dist_eq_norm] using hlt)
  rw [Real.dist_eq] at hdist; exact not_le_of_gt hdist hω

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s his ih =>
      simp_rw [Finset.sum_cons his]
      exact (hf i (Finset.mem_cons_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Consistency in probability of the first-step marginal sample quantile estimator
`twoStepRowThresh` for each row threshold under the polychoric model. -/
theorem tendsto_measureReal_twoStepRowThresh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} [NeZero K_Y] {θ_star : PolychoricParam K_X K_Y}
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell)
    (x : Fin (K_X - 1)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real
      {ω | η ≤ |twoStepRowThresh (fun k : Fin N ↦ X k ω) x - θ_star (.rowThresh x)|})
      atTop (𝓝 0) := by
  let S : (Fin K_X × Fin K_Y → ℝ) → ℝ :=
    fun q ↦ ∑ k : Fin K_X with k.val ≤ x.val, ∑ y : Fin K_Y, q (k, y)
  have hsum_cont : Continuous S :=
    continuous_sum_finset _ fun k _ ↦ continuous_sum_finset _ fun y _ ↦ continuous_apply (k, y)
  have hp : S (polychoricProb θ_star) ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [S]; rw [sum_le_row_polychoricProb]
    exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  simpa only [Function.comp_apply, S, twoStepRowThresh_def, quantile_sum_le_row_polychoricProb]
    using tendsto_measureReal_continuousAt_comp_empiricalFreq hindep hident hf
      (ContinuousAt.comp (f := S) (x := polychoricProb θ_star)
        (continuousAt_quantile_gaussianReal_zero_one hp) hsum_cont.continuousAt) hη

/-- Consistency in probability of the first-step marginal sample quantile estimator
`twoStepColThresh` for each column threshold under the polychoric model. -/
theorem tendsto_measureReal_twoStepColThresh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K_X K_Y : ℕ} [NeZero K_X] {θ_star : PolychoricParam K_X K_Y}
    (hθ : θ_star ∈ polychoricParamSet K_X K_Y) {X : ℕ → Ω → Fin K_X × Fin K_Y}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell)
    (y : Fin (K_Y - 1)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real
      {ω | η ≤ |twoStepColThresh (fun k : Fin N ↦ X k ω) y - θ_star (.colThresh y)|})
      atTop (𝓝 0) := by
  let S : (Fin K_X × Fin K_Y → ℝ) → ℝ :=
    fun q ↦ ∑ k : Fin K_Y with k.val ≤ y.val, ∑ x : Fin K_X, q (x, k)
  have hsum_cont : Continuous S :=
    continuous_sum_finset _ fun k _ ↦ continuous_sum_finset _ fun x _ ↦ continuous_apply (x, k)
  have hp : S (polychoricProb θ_star) ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [S]
    rw [sum_le_col_polychoricProb (Ioo_subset_Icc_self (mem_polychoricParamSet_iff.mp hθ).1)]
    exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  simpa only [Function.comp_apply, S, twoStepColThresh_def, quantile_sum_le_col_polychoricProb hθ]
    using tendsto_measureReal_continuousAt_comp_empiricalFreq hindep hident hf
      (ContinuousAt.comp (f := S) (x := polychoricProb θ_star)
        (continuousAt_quantile_gaussianReal_zero_one hp) hsum_cont.continuousAt) hη

/-! ### 3. Uniform loss convergence, finite-sample estimator, and consistency in probability -/

/-- On any compact subset `Θ₀ ⊆ polychoricParamSet K_X K_Y`, all cell probabilities
`polychoricProb θ cell` are uniformly bounded away from zero. -/
theorem exists_pos_le_polychoricProb_of_isCompact {K_X K_Y : ℕ}
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ₀, ∀ cell : Fin K_X × Fin K_Y,
      δ ≤ polychoricProb θ cell ∧ polychoricProb θ cell ≤ 1 := by
  classical
  suffices ∀ s : Finset (Fin K_X × Fin K_Y),
      ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ₀, ∀ cell ∈ s, δ ≤ polychoricProb θ cell by
    obtain ⟨δ, hδ_pos, hδ⟩ := this Finset.univ
    exact ⟨δ, hδ_pos, fun θ hθ cell ↦
      ⟨hδ θ hθ cell (Finset.mem_univ cell), polychoricProb_le_one (hΘ₀_sub hθ) cell⟩⟩
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | cons cell s hcs ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih
      by_cases hne : Θ₀.Nonempty
      · obtain ⟨θ_m, hθ_m, hmin⟩ := hΘ₀_compact.exists_isMinOn hne
          ((continuousOn_polychoricProb cell).mono
            fun _ hθ ↦ (mem_polychoricParamSet_iff.mp (hΘ₀_sub hθ)).1)
        refine ⟨min δ₁ (polychoricProb θ_m cell),
          lt_min hδ₁_pos (polychoricProb_pos (hΘ₀_sub hθ_m) cell), fun θ hθ c hc ↦ ?_⟩
        rcases Finset.mem_cons.mp hc with rfl | hc'
        · exact (min_le_right _ _).trans (hmin hθ)
        · exact (min_le_left _ _).trans (hδ₁ θ hθ c hc')
      · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨1, zero_lt_one, fun _ hθ ↦ False.elim hθ⟩

/-- Uniform equicontinuity modulus of `f ↦ polychoricLoss c θ f` across compact `Θ₀` and all
`[0, 1]`-valued cell tables. -/
theorem exists_modulus_polychoricLoss_of_isCompact {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ θ ∈ Θ₀, ∀ f₁ f₂ : Fin K_X × Fin K_Y → ℝ,
      (∀ cell, 0 ≤ f₁ cell ∧ f₁ cell ≤ 1) → (∀ cell, 0 ≤ f₂ cell ∧ f₂ cell ≤ 1) →
      (∀ cell, |f₁ cell - f₂ cell| < γ) →
        |polychoricLoss c θ f₁ - polychoricLoss c θ f₂| < η := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_polychoricProb_of_isCompact hΘ₀_sub hΘ₀_compact
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_tableDiscrepancyLoss_box (ι := Fin K_X × Fin K_Y) c hδ_pos) η hη
  refine ⟨γ, hγ_pos, fun θ hθ f₁ f₂ hf₁ hf₂ hclose ↦ ?_⟩
  have hdist : dist (polychoricProb θ, f₁) (polychoricProb θ, f₂) < γ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (dist_pi_lt_iff hγ_pos).mpr fun cell ↦ by simpa [Real.dist_eq] using hclose cell
  simpa [polychoricLoss_def, Real.dist_eq] using
    hγ (polychoricProb θ, f₁) ⟨hδ θ hθ, hf₁⟩ (polychoricProb θ, f₂) ⟨hδ θ hθ, hf₂⟩ hdist

/-- Parameter-space continuity of `θ ↦ polychoricLoss c θ f` on any subset `S` of
`polychoricParamSet K_X K_Y`. -/
theorem continuousOn_polychoricLoss {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {S : Set (PolychoricParam K_X K_Y)} (hS : S ⊆ polychoricParamSet K_X K_Y)
    (f : Fin K_X × Fin K_Y → ℝ) : ContinuousOn (fun θ ↦ polychoricLoss c θ f) S := by
  simp_rw [polychoricLoss_def]
  intro θ hθ
  have hp_cont : ContinuousOn polychoricProb S :=
    continuousOn_pi.mpr fun cell ↦ (continuousOn_polychoricProb cell).mono
      fun _ h ↦ (mem_polychoricParamSet_iff.mp (hS h)).1
  have hpair : ContinuousWithinAt (fun x ↦ (polychoricProb x, f)) S θ :=
    (hp_cont θ hθ).prodMk continuousWithinAt_const
  exact ContinuousAt.comp_continuousWithinAt
    (g := fun q : (Fin K_X × Fin K_Y → ℝ) × (Fin K_X × Fin K_Y → ℝ) ↦
      tableDiscrepancyLoss c q.1 q.2)
    (f := fun x ↦ (polychoricProb x, f))
    (continuousAt_tableDiscrepancyLoss (f := f) c (polychoricProb_pos (hS hθ))) hpair

private lemma continuous_polychoricLoss_uncurry {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) :
    Continuous fun q : (Fin K_X × Fin K_Y → ℝ) × Θ₀ ↦ polychoricLoss c q.2.1 q.1 := by
  simp_rw [polychoricLoss_def]
  refine continuous_iff_continuousAt.mpr fun ⟨f', θ⟩ ↦ ?_
  have hp_cont : Continuous (fun u : Θ₀ ↦ polychoricProb u.1) :=
    continuous_pi fun cell ↦ ((continuousOn_polychoricProb cell).mono
      fun _ h ↦ (mem_polychoricParamSet_iff.mp (hΘ₀_sub h)).1).comp_continuous
      continuous_subtype_val fun u ↦ u.2
  have hpair : ContinuousAt (fun q : (Fin K_X × Fin K_Y → ℝ) × Θ₀ ↦
      (polychoricProb q.2.1, q.1)) (f', θ) :=
    ((hp_cont.comp continuous_snd).prodMk continuous_fst).continuousAt
  exact ContinuousAt.comp
    (g := fun r : (Fin K_X × Fin K_Y → ℝ) × (Fin K_X × Fin K_Y → ℝ) ↦
      tableDiscrepancyLoss c r.1 r.2)
    (f := fun q : (Fin K_X × Fin K_Y → ℝ) × Θ₀ ↦ (polychoricProb q.2.1, q.1))
    (continuousAt_tableDiscrepancyLoss (f := f') c (polychoricProb_pos (hΘ₀_sub θ.2))) hpair

private lemma bddAbove_polychoricLoss_sub {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (f' f : Fin K_X × Fin K_Y → ℝ) :
    BddAbove (range fun θ : Θ₀ ↦ |polychoricLoss c θ.1 f' - polychoricLoss c θ.1 f|) := by
  have : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_compact
  have hj := continuous_polychoricLoss_uncurry c hΘ₀_sub
  exact (isCompact_range (((hj.sub (hj.comp (continuous_const.prodMk continuous_snd))).abs).comp
    (continuous_const.prodMk continuous_id))).bddAbove

private lemma continuous_iSup_polychoricLoss_sub {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (f : Fin K_X × Fin K_Y → ℝ) :
    Continuous fun f' : Fin K_X × Fin K_Y → ℝ ↦
      ⨆ θ : Θ₀, |polychoricLoss c θ.1 f' - polychoricLoss c θ.1 f| := by
  have : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_compact
  have hj := continuous_polychoricLoss_uncurry c hΘ₀_sub
  have hg : Continuous fun q : (Fin K_X × Fin K_Y → ℝ) × Θ₀ ↦
      |polychoricLoss c q.2.1 q.1 - polychoricLoss c q.2.1 f| :=
    (hj.sub (hj.comp (continuous_const.prodMk continuous_snd))).abs
  simpa only [image_univ, sSup_range] using
    isCompact_univ.continuous_sSup (f := fun f' (θ : Θ₀) ↦
      |polychoricLoss c θ.1 f' - polychoricLoss c θ.1 f|) hg

/-- Compact-uniform convergence in probability `sup_{θ ∈ Θ₀} |L_c(θ, f̂_N) - L_c(θ, f)| →ᵖ 0`
whenever `‖f̂_N - f‖ →ᵖ 0`. -/
theorem tendsto_measureReal_iSup_polychoricLoss_sub {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {f : Fin K_X × Fin K_Y → ℝ}
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ}
    (hf_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real
      {ω | γ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ (P N).real
      {ω | η ≤ ⨆ θ : Θ₀, |polychoricLoss c θ.1 (f_hat N ω) - polychoricLoss c θ.1 f|})
      atTop (𝓝 0) := by
  let supDiff : (Fin K_X × Fin K_Y → ℝ) → ℝ :=
    fun f' ↦ ⨆ θ : Θ₀, |polychoricLoss c θ.1 f' - polychoricLoss c θ.1 f|
  have hzero : supDiff f = 0 := by
    dsimp [supDiff]; simp_rw [sub_self, abs_zero]
    change sSup (range fun _ : Θ₀ ↦ (0 : ℝ)) = 0
    rcases isEmpty_or_nonempty Θ₀ with hE | hNE <;> simp [range_eq_empty]
  have hcont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin K_X × Fin K_Y) ↦ supDiff v.ofLp)
      (toCellEuclidean f) :=
    ((continuous_iSup_polychoricLoss_sub c hΘ₀_sub hΘ₀_compact f).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin K_X × Fin K_Y ↦ ℝ))).continuousAt
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (hf_tend γ hγ_pos)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hd : dist (supDiff (f_hat N ω)) (supDiff f) < η :=
    hγ (x := toCellEuclidean (f_hat N ω)) (by simpa [dist_eq_norm] using hlt)
  have hnn : 0 ≤ supDiff (f_hat N ω) := by
    rcases isEmpty_or_nonempty Θ₀ with hE | hNE
    · simp [supDiff, iSup, range_eq_empty]
    · obtain ⟨θ₀⟩ := hNE
      exact (abs_nonneg _).trans
        (le_ciSup (bddAbove_polychoricLoss_sub c hΘ₀_sub hΘ₀_compact (f_hat N ω) f) θ₀)
  rw [hzero, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact not_le_of_gt hd hω

/-- Exact finite-sample robust polychoric estimator as a function of contingency-table counts. -/
noncomputable def polychoricTableEstimator {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (Θ₀ : Set (PolychoricParam K_X K_Y)) (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty) (N : ℕ)
    (counts : Fin K_X × Fin K_Y → ℕ) : PolychoricParam K_X K_Y :=
  (hΘ₀_compact.exists_isMinOn hΘ₀_ne
    (continuousOn_polychoricLoss c hΘ₀_sub fun cell ↦ (counts cell : ℝ) / (N : ℝ))).choose
theorem polychoricTableEstimator_def {K_X K_Y : ℕ} (c : ℝ≥0∞)
    (Θ₀ : Set (PolychoricParam K_X K_Y)) (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty) (N : ℕ)
    (counts : Fin K_X × Fin K_Y → ℕ) :
    polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N counts =
      (hΘ₀_compact.exists_isMinOn hΘ₀_ne
        (continuousOn_polychoricLoss c hΘ₀_sub
          fun cell ↦ (counts cell : ℝ) / (N : ℝ))).choose := by rfl

/-- `polychoricTableEstimator` always belongs to the compact parameter domain `Θ₀`. -/
theorem polychoricTableEstimator_mem {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty) (N : ℕ)
    (counts : Fin K_X × Fin K_Y → ℕ) :
    polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N counts ∈ Θ₀ :=
  (hΘ₀_compact.exists_isMinOn hΘ₀_ne
    (continuousOn_polychoricLoss c hΘ₀_sub fun cell ↦ (counts cell : ℝ) / (N : ℝ))).choose_spec.1

/-- `polychoricTableEstimator` minimizes `polychoricLoss c` over `Θ₀` at `counts / N`. -/
theorem isMinOn_polychoricTableEstimator {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty) (N : ℕ)
    (counts : Fin K_X × Fin K_Y → ℕ) :
    IsMinOn (fun θ ↦ polychoricLoss c θ (fun cell ↦ (counts cell : ℝ) / (N : ℝ))) Θ₀
      (polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N counts) :=
  (hΘ₀_compact.exists_isMinOn hΘ₀_ne
    (continuousOn_polychoricLoss c hΘ₀_sub fun cell ↦ (counts cell : ℝ) / (N : ℝ))).choose_spec.2

/-- Exact finite-sample robust polychoric estimator minimizing `polychoricLoss c` at
`empiricalFreq sample` over compact `Θ₀ ⊆ polychoricParamSet K_X K_Y`. -/
noncomputable def polychoricSampleEstimator {K_X K_Y N : ℕ} (c : ℝ≥0∞)
    (Θ₀ : Set (PolychoricParam K_X K_Y)) (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    (sample : Fin N → Fin K_X × Fin K_Y) : PolychoricParam K_X K_Y :=
  polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N (empiricalCellCount sample)
theorem polychoricSampleEstimator_def {K_X K_Y N : ℕ} (c : ℝ≥0∞)
    (Θ₀ : Set (PolychoricParam K_X K_Y)) (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    (sample : Fin N → Fin K_X × Fin K_Y) :
    polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample =
      polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N (empiricalCellCount sample) := by
  rfl

/-- `polychoricSampleEstimator` always belongs to the compact parameter domain `Θ₀`. -/
theorem polychoricSampleEstimator_mem {K_X K_Y N : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    (sample : Fin N → Fin K_X × Fin K_Y) :
    polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample ∈ Θ₀ :=
  polychoricTableEstimator_mem c hΘ₀_sub hΘ₀_compact hΘ₀_ne N (empiricalCellCount sample)

/-- `polychoricSampleEstimator` minimizes `polychoricLoss c` at `empiricalFreq sample` over `Θ₀`.
-/
theorem isMinOn_polychoricSampleEstimator {K_X K_Y N : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    (sample : Fin N → Fin K_X × Fin K_Y) :
    IsMinOn (fun θ ↦ polychoricLoss c θ (empiricalFreq sample)) Θ₀
      (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample) := by
  rw [show empiricalFreq sample = fun cell ↦ (empiricalCellCount sample cell : ℝ) / (N : ℝ) from
    funext (empiricalFreq_def sample), polychoricSampleEstimator_def]
  exact isMinOn_polychoricTableEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne N (empiricalCellCount sample)

/-- Measurability of `polychoricTableEstimator` composed with any measurable count table. -/
@[fun_prop] theorem measurable_polychoricTableEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_ne : Θ₀.Nonempty) (N : ℕ) {counts : Ω → Fin K_X × Fin K_Y → ℕ}
    (hcounts : Measurable counts) :
    Measurable fun ω ↦ polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N (counts ω) :=
  (measurable_of_countable
    (polychoricTableEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne N)).comp hcounts

/-- Measurability of `polychoricSampleEstimator` composed with any measurable finite sample. -/
@[fun_prop] theorem measurable_polychoricSampleEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K_X K_Y N : ℕ} (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_ne : Θ₀.Nonempty) {sample : Ω → Fin N → Fin K_X × Fin K_Y}
    (hsample : Measurable sample) :
    Measurable fun ω ↦ polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne (sample ω) :=
  (measurable_of_countable
    (polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne)).comp hsample

/-- At `c = ⊤` and `N ≥ 1`, `polychoricSampleEstimator ⊤` maximizes the multinomial log-likelihood
`polychoricLogLikelihood` over `Θ₀`. -/
theorem isMaxOn_polychoricLogLikelihood_polychoricSampleEstimator_top {K_X K_Y N : ℕ}
    (hN : 1 ≤ N) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_ne : Θ₀.Nonempty) (sample : Fin N → Fin K_X × Fin K_Y) :
    IsMaxOn (polychoricLogLikelihood (empiricalCellCount sample)) Θ₀
      (polychoricSampleEstimator ⊤ Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample) :=
  (isMinOn_polychoricLoss_top_iff_isMaxOn_polychoricLogLikelihood hN sample hΘ₀_sub
    (polychoricSampleEstimator_mem ⊤ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample)).mp
    (isMinOn_polychoricSampleEstimator ⊤ hΘ₀_sub hΘ₀_compact hΘ₀_ne sample)

/-- Consistency in probability `‖θ̂_N - θ₀‖ →ᵖ 0` of any `o_P(1)`-approximate minimizer of
`polychoricLoss c` on compact `Θ₀` toward a unique population minimizer `θ₀`. -/
theorem tendsto_measureReal_norm_sub_of_approxMinOn_polychoricLoss {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {K_X K_Y : ℕ} (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)}
    (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y) (hΘ₀_compact : IsCompact Θ₀)
    {f : Fin K_X × Fin K_Y → ℝ} {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    {f_hat : (N : ℕ) → Ω N → Fin K_X × Fin K_Y → ℝ} (hf_meas : ∀ N, Measurable (f_hat N))
    (hf_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real
      {ω | γ ≤ ‖toCellEuclidean (f_hat N ω) - toCellEuclidean f‖}) atTop (𝓝 0))
    {θ_hat : (N : ℕ) → Ω N → PolychoricParam K_X K_Y} (hθ_mem : ∀ N ω, θ_hat N ω ∈ Θ₀)
    {tol : (N : ℕ) → Ω N → ℝ} (htol_meas : ∀ N, Measurable (tol N))
    (htol_nn : ∀ N ω, 0 ≤ tol N ω)
    (htol_tend : ∀ γ : ℝ, 0 < γ → Tendsto (fun N ↦ (P N).real {ω | γ ≤ tol N ω}) atTop (𝓝 0))
    (hopt : ∀ N ω, polychoricLoss c (θ_hat N ω) (f_hat N ω) ≤
      polychoricLoss c θ₀ (f_hat N ω) + tol N ω)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ (P N).real {ω | η ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) := by
  have : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_compact
  let θ₀_sub : Θ₀ := ⟨θ₀, hθ₀_mem⟩
  let θ_sub : (N : ℕ) → Ω N → Θ₀ := fun N ω ↦ ⟨θ_hat N ω, hθ_mem N ω⟩
  let M : Θ₀ → ℝ := fun θ ↦ -polychoricLoss c θ.1 f
  let M_crit : (N : ℕ) → Ω N → Θ₀ → ℝ := fun N ω θ ↦ -polychoricLoss c θ.1 (f_hat N ω)
  have hM_cont : Continuous M :=
    ((continuousOn_polychoricLoss c hΘ₀_sub f).comp_continuous continuous_subtype_val
      fun θ ↦ θ.2).neg
  have hsep : IsWellSeparatedMaximizer M θ₀_sub :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous fun θ hne ↦
      neg_lt_neg (huniq θ.1 θ.2 fun heq ↦ hne (Subtype.ext heq))
  have hmax : IsApproxMaximizer atTop P M_crit θ₀_sub θ_sub :=
    ⟨tol, htol_meas, htol_nn, htol_tend,
      fun N ω ↦ by dsimp [M_crit, θ₀_sub, θ_sub]; linarith [hopt N ω]⟩
  let U : (N : ℕ) → Ω N → ℝ := fun N ω ↦
    ⨆ θ : Θ₀, |polychoricLoss c θ.1 (f_hat N ω) - polychoricLoss c θ.1 f|
  have hU_meas (N : ℕ) : Measurable (U N) :=
    (continuous_iSup_polychoricLoss_sub c hΘ₀_sub hΘ₀_compact f).measurable.comp (hf_meas N)
  have hU_bound (N : ℕ) (ω : Ω N) (θ : Θ₀) : |M_crit N ω θ - M θ| ≤ U N ω := by
    have heq : |M_crit N ω θ - M θ| =
        |polychoricLoss c θ.1 (f_hat N ω) - polychoricLoss c θ.1 f| := by
      dsimp [M_crit, M]; rw [← abs_neg]; ring_nf
    exact heq.trans_le
      (le_ciSup (bddAbove_polychoricLoss_sub c hΘ₀_sub hΘ₀_compact (f_hat N ω) f) θ)
  have htend := tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_bound
    (fun γ hγ ↦ tendsto_measureReal_iSup_polychoricLoss_sub c hΘ₀_sub hΘ₀_compact hf_tend hγ) hη
  simpa only [Subtype.dist_eq, dist_eq_norm, θ_sub, θ₀_sub] using htend

private lemma measurable_empiricalFreq_sample {Ω : Type*} [MeasurableSpace Ω] {K_X K_Y N : ℕ}
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX : ∀ k, Measurable (X k)) :
    Measurable fun ω ↦ empiricalFreq fun k : Fin N ↦ X k ω :=
  (measurable_of_countable (empiricalFreq (K_X := K_X) (K_Y := K_Y) (N := N))).comp
    (measurable_pi_iff.mpr fun k ↦ hX k)

/-- Consistency in probability `‖θ̂_N - θ₀‖ →ᵖ 0` of `polychoricSampleEstimator c` under i.i.d.
contingency-table sampling toward a unique population minimizer `θ₀ ∈ Θ₀`. -/
theorem tendsto_measureReal_polychoricSampleEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (c : ℝ≥0∞)
    {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {f : Fin K_X × Fin K_Y → ℝ} {θ₀ : PolychoricParam K_X K_Y} (hθ₀_mem : θ₀ ∈ Θ₀)
    (huniq : ∀ θ ∈ Θ₀, θ ≠ θ₀ → polychoricLoss c θ₀ f < polychoricLoss c θ f)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = f cell) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      ‖polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact hΘ₀_ne (fun k : Fin N ↦ X k ω) - θ₀‖})
      atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_of_approxMinOn_polychoricLoss (P := fun _ ↦ P) c hΘ₀_sub
    hΘ₀_compact hθ₀_mem huniq (fun _ ↦ measurable_empiricalFreq_sample hX_meas)
    (fun _ hγ ↦ tendsto_measureReal_empiricalFreqEuclidean hindep hident hf hγ)
    (fun _ _ ↦ polychoricSampleEstimator_mem c hΘ₀_sub hΘ₀_compact hΘ₀_ne _)
    (fun _ ↦ measurable_const) (fun _ _ ↦ le_rfl) (fun _ hγ ↦ by simp [not_le_of_gt hγ])
    (fun _ ω ↦ by
      simpa using isMinOn_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact hΘ₀_ne
        (fun k : Fin _ ↦ X k ω) hθ₀_mem)
    hη

/-- Unconditional zero-contamination consistency `‖θ̂_N - θ_star‖ →ᵖ 0` of
`polychoricSampleEstimator c` at every tuning constant `c : ℝ≥0∞` when `K_X, K_Y ≥ 2`. -/
theorem tendsto_measureReal_polychoricSampleEstimator_true {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_X K_Y : ℕ} (hX : 2 ≤ K_X) (hY : 2 ≤ K_Y)
    (c : ℝ≥0∞) {Θ₀ : Set (PolychoricParam K_X K_Y)} (hΘ₀_sub : Θ₀ ⊆ polychoricParamSet K_X K_Y)
    (hΘ₀_compact : IsCompact Θ₀) {θ_star : PolychoricParam K_X K_Y} (hθ_star : θ_star ∈ Θ₀)
    {X : ℕ → Ω → Fin K_X × Fin K_Y} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hf : ∀ cell, P.real {ω | X 0 ω = cell} = polychoricProb θ_star cell) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N ↦ P.real {ω | η ≤
      ‖polychoricSampleEstimator c Θ₀ hΘ₀_sub hΘ₀_compact ⟨θ_star, hθ_star⟩
        (fun k : Fin N ↦ X k ω) - θ_star‖}) atTop (𝓝 0) := by
  have : NeZero K_X := ⟨by omega⟩; have : NeZero K_Y := ⟨by omega⟩
  refine tendsto_measureReal_polychoricSampleEstimator c hΘ₀_sub hΘ₀_compact ⟨θ_star, hθ_star⟩
    hθ_star (fun θ hθ hne ↦ ?_) hX_meas hindep hident hf hη
  rw [polychoricLoss_self c (hΘ₀_sub hθ_star)]
  exact lt_of_le_of_ne
    (polychoricLoss_nonneg c (hΘ₀_sub hθ)
      (fun cell ↦ (polychoricProb_pos (hΘ₀_sub hθ_star) cell).le) (sum_polychoricProb θ_star))
    (Ne.symm <|
      (polychoricLoss_eq_zero_iff_eq hX hY c (hΘ₀_sub hθ) (hΘ₀_sub hθ_star)).not.mpr hne)

end Papers.arxiv_2407_18835
