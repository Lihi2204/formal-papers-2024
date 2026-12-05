module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2401_16114.Defs
public import Papers.arxiv_2401_16114.DreamingFlow
public import Papers.arxiv_2401_16114.SpectralMeasures

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds

/-!
# Infinite-Sample Limits and Thermodynamic-Limit Empirical Spectral Convergence

Finite-`N` correlation-eigenvector reduction, infinite-sample (`M → ∞`) strong-law coupling limits,
operator-norm support bounds, and thermodynamic-limit (`N → ∞`) empirical spectral convergence
across the basic, supervised, and unsupervised dreaming Hopfield settings of Elena Agliari, Alberto
Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like neural networks*
(`arXiv:2401.16114v1`), formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16114.tendsto_probMeasure_map_affine`,
  `Papers.arxiv_2401_16114.tendsto_integral_of_tendsto_probMeasure_of_compl_Icc_eq_zero`
* `Papers.arxiv_2401_16114.correlationEigenvector`,
  `Papers.arxiv_2401_16114.mulVec_basicCorrelationMatrix_correlationEigenvector`,
  `Papers.arxiv_2401_16114.dotProduct_correlationEigenvector_self`,
  `Papers.arxiv_2401_16114.spectralMeasure_basicHebbianMatrix_of_le`
* `Papers.arxiv_2401_16114.patternSlice`, `Papers.arxiv_2401_16114.noiseSlice`,
  `Papers.arxiv_2401_16114.ae_isBinarySpin_patternSlice`,
  `Papers.arxiv_2401_16114.ae_tendsto_empiricalClassMean`,
  `Papers.arxiv_2401_16114.ae_tendsto_supervisedHebbianMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_supervisedCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_supervisedCouplingMatrix_atTop_sample`,
  `Papers.arxiv_2401_16114.unsupervisedHebbianMatrix_diag`,
  `Papers.arxiv_2401_16114.ae_tendsto_unsupervisedHebbianMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_unsupervisedCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_unsupervisedCouplingMatrix_atTop_sample`
* `Papers.arxiv_2401_16114.exists_ae_eventually_basicHebbian_spectralMeasure_compl_Icc_eq_zero`,
  `Papers.arxiv_2401_16114.exists_ae_eventually_basicCoupling_compl_Icc_eq_zero`,
  `Papers.arxiv_2401_16114.exists_ae_eventually_supervisedLimitCoupling_compl_Icc_eq_zero`,
  `Papers.arxiv_2401_16114.exists_ae_eventually_unsupervisedLimitCoupling_compl_Icc_eq_zero`
* `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_basicHebbianMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_basicCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_supervisedLimitHebbianMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_supervisedLimitCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_unsupervisedLimitHebbianMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_spectralMeasure_unsupervisedLimitCouplingMatrix`
* `Papers.arxiv_2401_16114.ae_tendsto_integral_spectralMeasure_basicCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_integral_spectralMeasure_supervisedLimitCouplingMatrix`,
  `Papers.arxiv_2401_16114.ae_tendsto_integral_spectralMeasure_unsupervisedLimitCouplingMatrix`

## Source correspondence
* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`): `\label{thm:1}`
  (lines 229–260) and `\label{app:A}`, `\label{eq:strong_law_unsup}` (lines 647–709).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_16114

open Filter Function MeasureTheory ProbabilityTheory Set Topology Unitary TauCeti.Probability
open scoped ENNReal NNReal Matrix

/-! ### Compact-support weak convergence and affine pushforwards -/

/-- Weak convergence of probability measures on `ℝ` is preserved under varying affine pushforwards
`x ↦ a k * x + b k` whenever `a k → a₀` and `b k → b₀`. -/
theorem tendsto_probMeasure_map_affine
    {ι : Type*} {l : Filter ι} {μseq : ι → ProbabilityMeasure ℝ} {μlim : ProbabilityMeasure ℝ}
    {a b : ι → ℝ} {a₀ b₀ : ℝ}
    (hTend : Tendsto μseq l (𝓝 μlim)) (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun k ↦ (μseq k).map (fun x ↦ a k * x + b k)) l
      (𝓝 (μlim.map (fun x ↦ a₀ * x + b₀))) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × ProbabilityMeasure ℝ ↦
      p.2.map (fun x : ℝ ↦ p.1.1 * x + p.1.2)) :=
    ProbabilityMeasure.continuous_map_of_continuous_uncurry
      (f := fun (ab : ℝ × ℝ) (x : ℝ) ↦ ab.1 * x + ab.2)
      (by change Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 * p.2 + p.1.2; fun_prop)
  exact (hcont.tendsto ((a₀, b₀), μlim)).comp ((ha.prodMk_nhds hb).prodMk_nhds hTend)

/-- Weak convergence in `ProbabilityMeasure ℝ` implies convergence of integrals `∫ x, f x ∂μseq k`
for every `f : ℝ → ℝ` continuous on `[0, R]` (`0 ≤ R`) whenever both `μlim` and eventually
`μseq k` assign zero mass outside `[0, R]`. -/
theorem tendsto_integral_of_tendsto_probMeasure_of_compl_Icc_eq_zero
    {ι : Type*} {l : Filter ι} {μseq : ι → ProbabilityMeasure ℝ} {μlim : ProbabilityMeasure ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hTend : Tendsto μseq l (𝓝 μlim))
    (hSuppSeq : ∀ᶠ k in l, (μseq k : Measure ℝ) (Set.Icc 0 R)ᶜ = 0)
    (hSuppLim : (μlim : Measure ℝ) (Set.Icc 0 R)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 R)) :
    Tendsto (fun k ↦ ∫ x, f x ∂(μseq k : Measure ℝ)) l (𝓝 (∫ x, f x ∂(μlim : Measure ℝ))) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min R x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc 0 R := fun x ↦
    ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (clamp x)) (hf.comp_continuous hclamp_cont hclamp_mem) C
    (fun x ↦ hC ⟨clamp x, hclamp_mem x, rfl⟩)
  have hIntEq : ∀ {ν : Measure ℝ}, ν (Set.Icc 0 R)ᶜ = 0 → ∫ x, g x ∂ν = ∫ x, f x ∂ν :=
    fun {ν} hν ↦ integral_congr_ae <| (ae_iff.mpr hν).mono fun x hx ↦ by
      change f (max 0 (min R x)) = f x; rw [min_eq_right hx.2, max_eq_right hx.1]
  rw [← hIntEq hSuppLim]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hTend g).congr'
    (hSuppSeq.mono fun _ hk ↦ hIntEq hk)

/-! ### Finite-`N` correlation eigenvector map and positive-spectrum relation -/

/-- Normalized correlation-matrix eigenvector `e = (1 / √(λ₀ N)) • (ξ *ᵥ v)` associated to an
eigenvector `v` of `basicHebbianMatrix ξ` with eigenvalue `lam0`. -/
noncomputable def correlationEigenvector {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ)
    (lam0 : ℝ) (v : Fin N → ℝ) : Fin P → ℝ := (1 / Real.sqrt (lam0 * (N : ℝ))) • (ξ *ᵥ v)
theorem correlationEigenvector_def {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ)
    (lam0 : ℝ) (v : Fin N → ℝ) :
    correlationEigenvector ξ lam0 v = (1 / Real.sqrt (lam0 * (N : ℝ))) • (ξ *ᵥ v) := by rfl
/-- Hermitian property of `basicCorrelationMatrix ξ`. -/
theorem isHermitian_basicCorrelationMatrix {P N : ℕ} (ξ : Matrix (Fin P) (Fin N) ℝ) :
    (basicCorrelationMatrix ξ).IsHermitian :=
  basicCorrelationMatrix_def ξ ▸ isHermitian_correlationMatrix (N : ℝ) ξ
/-- If `v` is an eigenvector of `basicHebbianMatrix ξ` with eigenvalue `lam0`, then
`correlationEigenvector ξ lam0 v` is an eigenvector of `basicCorrelationMatrix ξ` with eigenvalue
`lam0`. -/
theorem mulVec_basicCorrelationMatrix_correlationEigenvector {P N : ℕ}
    (ξ : Matrix (Fin P) (Fin N) ℝ) (lam0 : ℝ) {v : Fin N → ℝ}
    (heig : basicHebbianMatrix ξ *ᵥ v = lam0 • v) :
    basicCorrelationMatrix ξ *ᵥ correlationEigenvector ξ lam0 v =
      lam0 • correlationEigenvector ξ lam0 v := by
  rw [correlationEigenvector_def, Matrix.mulVec_smul, smul_comm]; congr 1
  calc basicCorrelationMatrix ξ *ᵥ (ξ *ᵥ v)
      = (1 / (N : ℝ)) • (ξ *ᵥ ((ξᵀ * ξ) *ᵥ v)) := by
        rw [basicCorrelationMatrix_def, correlationMatrix_def, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = ξ *ᵥ (basicHebbianMatrix ξ *ᵥ v) := by
        rw [← Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← hebbianCouplingMatrix_def,
          ← basicHebbianMatrix_def]
    _ = lam0 • (ξ *ᵥ v) := by rw [heig, Matrix.mulVec_smul]
/-- Euclidean unit-norm preservation: if `0 < N`, `0 < lam0`,
`basicHebbianMatrix ξ *ᵥ v = lam0 • v`, and `v ⬝ᵥ v = 1`, then
`correlationEigenvector ξ lam0 v ⬝ᵥ correlationEigenvector ξ lam0 v = 1`. -/
theorem dotProduct_correlationEigenvector_self {P N : ℕ} (hN : 0 < N)
    (ξ : Matrix (Fin P) (Fin N) ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) {v : Fin N → ℝ}
    (heig : basicHebbianMatrix ξ *ᵥ v = lam0 • v) (hv : v ⬝ᵥ v = 1) :
    correlationEigenvector ξ lam0 v ⬝ᵥ correlationEigenvector ξ lam0 v = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod_pos : 0 < lam0 * (N : ℝ) := mul_pos hlam0 hN_pos
  have hgram : (ξᵀ * ξ) *ᵥ v = (lam0 * (N : ℝ)) • v := by
    have h1 := congrArg ((N : ℝ) • ·) heig
    rw [basicHebbianMatrix_def, hebbianCouplingMatrix_def, Matrix.smul_mulVec, smul_smul,
      mul_one_div_cancel hN_pos.ne', one_smul, smul_smul, mul_comm] at h1; exact h1
  have hξv : (ξ *ᵥ v) ⬝ᵥ (ξ *ᵥ v) = lam0 * (N : ℝ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hgram,
      smul_dotProduct, hv, smul_eq_mul, mul_one]
  rw [correlationEigenvector_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hξv]
  have hsq := Real.mul_self_sqrt hprod_pos.le
  have hsqrt_ne : Real.sqrt (lam0 * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  field_simp [hsqrt_ne]; linarith
private lemma spectralMeasure_congr_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hEq : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.spectralMeasure hA = B.spectralMeasure hB := by subst hEq; rfl
/-- Finite-`N` spectral decomposition relating `basicHebbianMatrix ξ` and `basicCorrelationMatrix ξ`
when `P ≤ N` (`[NeZero N]`, `[NeZero P]`): `J^0` has atom mass `1 - P / N` at `0` plus mass `P / N`
distributed as the empirical spectral measure of `basicCorrelationMatrix ξ`. -/
theorem spectralMeasure_basicHebbianMatrix_of_le {P N : ℕ} [NeZero N] [NeZero P]
    (hPN : P ≤ N) (ξ : Matrix (Fin P) (Fin N) ℝ) :
    ((basicHebbianMatrix ξ).spectralMeasure (isHermitian_basicHebbianMatrix ξ) : Measure ℝ) =
      ENNReal.ofReal (1 - (P : ℝ) / (N : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal ((P : ℝ) / (N : ℝ)) • ((basicCorrelationMatrix ξ).spectralMeasure
          (isHermitian_basicCorrelationMatrix ξ) : Measure ℝ) := by
  set A : Matrix (Fin P) (Fin N) ℝ := (1 / Real.sqrt (N : ℝ)) • ξ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hN_pos.le]
  have hAHA : Aᴴ * A = basicHebbianMatrix ξ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq, ← hebbianCouplingMatrix_def, ← basicHebbianMatrix_def]
  have hAAH : A * Aᴴ = basicCorrelationMatrix ξ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hsq, ← correlationMatrix_def, ← basicCorrelationMatrix_def]
  have hspec := Matrix.spectralMeasure_conjTranspose_mul_self A (by simpa using hPN)
  rw [spectralMeasure_congr_eq hAHA _ (isHermitian_basicHebbianMatrix ξ),
    spectralMeasure_congr_eq hAAH _ (isHermitian_basicCorrelationMatrix ξ)] at hspec
  have hrat : ((Fintype.card (Fin P) : ℝ≥0∞) / Fintype.card (Fin N)) =
      ENNReal.ofReal ((P : ℝ) / (N : ℝ)) := by
    rw [Fintype.card_fin, Fintype.card_fin, ENNReal.ofReal_div_of_pos hN_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hspec, hrat, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (div_nonneg (Nat.cast_nonneg P) hN_pos.le), add_comm]

/-! ### Infinite-array slices and big-data (`M → ∞`) strong-law limits -/

/-- Top-left `P × N` finite pattern matrix extracted from an infinite 2D array `ξ : ℕ × ℕ → ℝ`. -/
def patternSlice (ξ : ℕ × ℕ → ℝ) (P N : ℕ) : Matrix (Fin P) (Fin N) ℝ :=
  Matrix.of fun μ i ↦ ξ (μ.val, i.val)
theorem patternSlice_def (ξ : ℕ × ℕ → ℝ) (P N : ℕ) :
    patternSlice ξ P N = Matrix.of fun μ i ↦ ξ (μ.val, i.val) := by rfl
@[simp] theorem patternSlice_apply (ξ : ℕ × ℕ → ℝ) (P N : ℕ) (μ : Fin P) (i : Fin N) :
    patternSlice ξ P N μ i = ξ (μ.val, i.val) := by rfl
/-- Top-left `P × M × N` multiplicative noise subarray extracted from `χ : ℕ × ℕ × ℕ → ℝ`. -/
def noiseSlice (χ : ℕ × ℕ × ℕ → ℝ) (P M N : ℕ) : Fin P → Fin M → Fin N → ℝ :=
  fun μ A i ↦ χ (μ.val, A.val, i.val)
theorem noiseSlice_def (χ : ℕ × ℕ × ℕ → ℝ) (P M N : ℕ) :
    noiseSlice χ P M N = fun μ A i ↦ χ (μ.val, A.val, i.val) := by rfl
@[simp] theorem noiseSlice_apply (χ : ℕ × ℕ × ℕ → ℝ) (P M N : ℕ)
    (μ : Fin P) (A : Fin M) (i : Fin N) : noiseSlice χ P M N μ A i = χ (μ.val, A.val, i.val) := by
  rfl
/-- Every row of `patternSlice (ξ · ω) P N` is almost surely a binary spin configuration when `ξ`
is a standard Rademacher array. -/
theorem ae_isBinarySpin_patternSlice {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (P N : ℕ) {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) :
    ∀ᵐ ω ∂ν, ∀ μ : Fin P, IsBinarySpin (patternSlice (ξ · ω) P N μ) := by
  obtain ⟨_, hξ_law⟩ := isIIDStandardRademacher_iff.mp hξ
  rw [eventually_all]; intro μ; simp_rw [isBinarySpin_iff, eventually_all]; intro i
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hξ_law (μ.val, i.val)).map_eq] with _ hω using hω.symm
private lemma tendsto_sum_finset {ι α : Type*} {l : Filter ι} (s : Finset α) {f : α → ι → ℝ}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private lemma tendsto_matrix_of_apply {ι m n : Type*} {l : Filter ι} {A : ι → Matrix m n ℝ}
    {A₀ : Matrix m n ℝ} (h : ∀ i j, Tendsto (fun k ↦ A k i j) l (𝓝 (A₀ i j))) :
    Tendsto A l (𝓝 A₀) := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
private lemma tendsto_matrix_mul {ι m q n : Type*} [Fintype q] {l : Filter ι}
    {A : ι → Matrix m q ℝ} {B : ι → Matrix q n ℝ} {A₀ : Matrix m q ℝ} {B₀ : Matrix q n ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun k ↦ A k * B k) l (𝓝 (A₀ * B₀)) :=
  tendsto_matrix_of_apply fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact tendsto_sum_finset Finset.univ fun c _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) c)).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB c) j)
private lemma tendsto_matrix_transpose {ι m n : Type*} {l : Filter ι} {A : ι → Matrix m n ℝ}
    {A₀ : Matrix m n ℝ} (hA : Tendsto A l (𝓝 A₀)) : Tendsto (fun k ↦ (A k)ᵀ) l (𝓝 A₀ᵀ) :=
  tendsto_matrix_of_apply fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA j) i
private lemma tendsto_spectralMeasure_of_tendsto {ι n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {l : Filter ι} {A : ι → Matrix n n ℝ} {A₀ : Matrix n n ℝ}
    (hA : ∀ k, (A k).IsHermitian) (hA₀ : A₀.IsHermitian) (hTend : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun k ↦ (A k).spectralMeasure (hA k)) l (𝓝 (A₀.spectralMeasure hA₀)) := by
  let B : ι → {M : Matrix n n ℝ // M.IsHermitian} := fun k ↦ ⟨A k, hA k⟩
  have hB : Tendsto B l (𝓝 ⟨A₀, hA₀⟩) := tendsto_subtype_rng.mpr hTend
  exact (Matrix.continuous_spectralMeasure.tendsto ⟨A₀, hA₀⟩).comp hB
/-- Pointwise transfer: if each noise empirical mean `empiricalNoiseMean (noiseSlice χ P M N) μ i`
converges to `r` as `M → ∞`, then `empiricalClassMean ζ (noiseSlice χ P M N) → r • ζ`. -/
theorem tendsto_empiricalClassMean_of_tendsto_noiseMean {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    {χ : ℕ × ℕ × ℕ → ℝ} {r : ℝ} (hmean : ∀ (μ : Fin P) (i : Fin N),
      Tendsto (fun M : ℕ ↦ empiricalNoiseMean (noiseSlice χ P M N) μ i) atTop (𝓝 r)) :
    Tendsto (fun M : ℕ ↦ empiricalClassMean ζ (noiseSlice χ P M N)) atTop (𝓝 (r • ζ)) :=
  tendsto_matrix_of_apply fun μ i ↦ by
    simp_rw [empiricalClassMean_eq_noiseMean_mul, Matrix.smul_apply, smul_eq_mul]
    exact (hmean μ i).mul_const (ζ μ i)
/-- Almost-sure convergence of `empiricalNoiseMean (noiseSlice (χ · ω) P M N)` to `r` entrywise as
`M → ∞`. -/
theorem ae_tendsto_empiricalNoiseMean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (P N : ℕ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) :
    ∀ᵐ ω ∂ν, ∀ (μ : Fin P) (i : Fin N),
      Tendsto (fun M : ℕ ↦ empiricalNoiseMean (noiseSlice (χ · ω) P M N) μ i) atTop (𝓝 r) := by
  obtain ⟨_, hχ_ind, hχ_law⟩ := isIIDBiasedRademacher_iff.mp hχ
  rw [eventually_all]; intro μ; rw [eventually_all]; intro i
  have hind : iIndepFun (fun A : ℕ ↦ χ (μ.val, A, i.val)) ν :=
    hχ_ind.precomp fun A B hAB ↦ (Prod.mk.inj (Prod.mk.inj hAB).2).1
  filter_upwards [hind.tendsto_ae_empiricalMean_biasedRademacher fun A ↦ hχ_law (μ.val, A, i.val)]
    with ω hω using hω.congr fun M ↦ by
      simp only [empiricalNoiseMean_apply, noiseSlice_apply, one_div]
      rw [Fin.sum_univ_eq_sum_range (fun A ↦ χ (μ.val, A, i.val) ω)]
/-- Almost-sure convergence `empiricalClassMean ζ (noiseSlice (χ · ω) P M N) → r • ζ` as `M → ∞`. -/
theorem ae_tendsto_empiricalClassMean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ empiricalClassMean ζ (noiseSlice (χ · ω) P M N))
      atTop (𝓝 (r • ζ)) :=
  (ae_tendsto_empiricalNoiseMean P N hχ).mono fun _ hω ↦
    tendsto_empiricalClassMean_of_tendsto_noiseMean ζ hω
/-- Almost-sure convergence of `supervisedHebbianMatrix` to `supervisedLimitHebbianMatrix r ζ` as
`M → ∞`. -/
theorem ae_tendsto_supervisedHebbianMatrix {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ supervisedHebbianMatrix ζ (noiseSlice (χ · ω) P M N))
      atTop (𝓝 (supervisedLimitHebbianMatrix r ζ)) := by
  filter_upwards [ae_tendsto_empiricalClassMean ζ hχ] with ω hω
  have hlim : hebbianCouplingMatrix (N : ℝ) (r • ζ) = supervisedLimitHebbianMatrix r ζ := by
    rw [← dreamingCouplingMatrix_zero, ← supervisedLimitCouplingMatrix_def,
      supervisedLimitCouplingMatrix_zero]
  simp_rw [supervisedHebbianMatrix_def, ← hlim, hebbianCouplingMatrix_def]
  exact (tendsto_matrix_mul (tendsto_matrix_transpose hω) hω).const_smul (1 / (N : ℝ))
/-- Almost-sure convergence of `supervisedCouplingMatrix` to `supervisedLimitCouplingMatrix r ζ t`
as `M → ∞` for `0 < N` and `0 ≤ t`. -/
theorem ae_tendsto_supervisedCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P N : ℕ} (hN : 0 < N) (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ}
    {r t : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ supervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t)
      atTop (𝓝 (supervisedLimitCouplingMatrix r ζ t)) := by
  filter_upwards [ae_tendsto_empiricalClassMean ζ hχ] with ω hω
  simp_rw [supervisedCouplingMatrix_def, supervisedLimitCouplingMatrix_def]
  have hC : Tendsto (fun M ↦ correlationMatrix (N : ℝ)
      (empiricalClassMean ζ (noiseSlice (χ · ω) P M N))) atTop
      (𝓝 (correlationMatrix (N : ℝ) (r • ζ))) := by
    simp_rw [correlationMatrix_def]
    exact (tendsto_matrix_mul hω (tendsto_matrix_transpose hω)).const_smul (1 / (N : ℝ))
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_add_smul_correlationMatrix (Nat.cast_pos.mpr hN) ht (r • ζ))).ne_zero
  have hinv := (continuousAt_id.matrix_inv hdet).tendsto.comp
    (tendsto_const_nhds.add (hC.const_smul t))
  simp_rw [dreamingCouplingMatrix_def]
  exact (tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_transpose hω)
    (hinv.const_smul (1 + t))) hω).const_smul (1 / (N : ℝ))
/-- Almost-sure weak convergence of the empirical spectral measure of `supervisedCouplingMatrix` to
that of `supervisedLimitCouplingMatrix r ζ t` as `M → ∞` (`[NeZero N]`, `0 ≤ t`). -/
theorem ae_tendsto_spectralMeasure_supervisedCouplingMatrix_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P N : ℕ} [NeZero N]
    (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun M : ℕ ↦ (supervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t).spectralMeasure
        (isHermitian_supervisedCouplingMatrix ζ _ t)) atTop
      (𝓝 ((supervisedLimitCouplingMatrix r ζ t).spectralMeasure
        (isHermitian_supervisedLimitCouplingMatrix r ζ t))) :=
  (ae_tendsto_supervisedCouplingMatrix (NeZero.pos N) ζ hχ ht).mono fun _ ↦
    tendsto_spectralMeasure_of_tendsto _ _
/-- Diagonal entries of `unsupervisedHebbianMatrix ζ χ_det` equal `P / N` whenever `0 < N`,
`0 < M`, and both `ζ` and `χ_det` are binary spin configurations. -/
theorem unsupervisedHebbianMatrix_diag {P M N : ℕ} (hN : 0 < N) (hM : 0 < M)
    {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ_det : Fin P → Fin M → Fin N → ℝ} (hχ_spin : ∀ μ A, IsBinarySpin (χ_det μ A)) (i : Fin N) :
    unsupervisedHebbianMatrix ζ χ_det i i = (P : ℝ) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rw [unsupervisedHebbianMatrix_def, hebbianCouplingMatrix_apply]
  have hterm : ∀ μA : Fin P × Fin M,
      unsupervisedInfoMatrix ζ χ_det μA i * unsupervisedInfoMatrix ζ χ_det μA i = 1 := fun μA ↦ by
    rw [unsupervisedInfoMatrix_apply, corruptedExample_apply]
    calc (χ_det μA.1 μA.2 i * ζ μA.1 i) * (χ_det μA.1 μA.2 i * ζ μA.1 i)
        = (χ_det μA.1 μA.2 i * χ_det μA.1 μA.2 i) * (ζ μA.1 i * ζ μA.1 i) := by ring
      _ = 1 := by rw [(hχ_spin μA.1 μA.2).mul_self_eq_one i, (hζ μA.1).mul_self_eq_one i, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]; field_simp [hN0, hM0]
private lemma hasLaw_mul_biasedRademacher_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {U V : Ω → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (hU : HasLaw U (biasedRademacherMeasure r) ν) (hV : HasLaw V (biasedRademacherMeasure r) ν)
    (hind : U ⟂ᵢ[ν] V) : HasLaw (fun ω ↦ U ω * V ω) (biasedRademacherMeasure (r ^ 2)) ν := by
  have haem : AEMeasurable (fun ω ↦ U ω * V ω) ν := hU.aemeasurable.mul hV.aemeasurable
  refine ⟨haem, ?_⟩; set μ := ν.map (fun ω ↦ U ω * V ω)
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  have hsupp : ∀ᵐ x ∂μ, x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    refine (ae_map_iff haem
      ((measurableSet_singleton (-1)).union (measurableSet_singleton 1))).mpr ?_
    filter_upwards [ae_mem_pair_of_hasLaw_biasedRademacherMeasure hU,
      ae_mem_pair_of_hasLaw_biasedRademacherMeasure hV] with _ h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> norm_num [h1, h2]
  have hind_int : ∀ c d : ℝ, ∫ x, (({(-1 : ℝ)} : Set ℝ).indicator (fun _ ↦ c) x +
      ({(1 : ℝ)} : Set ℝ).indicator (fun _ ↦ d) x) ∂μ = c * μ.real {-1} + d * μ.real {1} :=
    fun c d ↦ by
      rw [integral_add ((integrable_const c).indicator (measurableSet_singleton _))
          ((integrable_const d).indicator (measurableSet_singleton _)),
        integral_indicator_const _ (measurableSet_singleton _),
        integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, smul_eq_mul]; ring
  have hae_one : (fun x : ℝ ↦ ({(-1 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x +
      ({(1 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    hsupp.mono fun _ hx ↦ by rcases hx with rfl | rfl <;> norm_num
  have hae_id : (fun x : ℝ ↦ ({(-1 : ℝ)} : Set ℝ).indicator (fun _ ↦ (-1 : ℝ)) x +
      ({(1 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[μ] fun x ↦ x :=
    hsupp.mono fun _ hx ↦ by rcases hx with rfl | rfl <;> norm_num
  have hsum : 1 * μ.real {-1} + 1 * μ.real {1} = 1 := by
    rw [← hind_int 1 1, integral_congr_ae hae_one, integral_const, probReal_univ, one_smul]
  have hmean : (-1) * μ.real {-1} + 1 * μ.real {1} = r ^ 2 := by
    rw [← hind_int (-1) 1, integral_congr_ae hae_id]
    change ∫ x, (id : ℝ → ℝ) x ∂(ν.map (fun ω ↦ U ω * V ω)) = r ^ 2
    rw [integral_map haem aestronglyMeasurable_id]; simp only [id_eq]
    rw [hind.integral_fun_mul_eq_mul_integral hU.aemeasurable.aestronglyMeasurable
        hV.aemeasurable.aestronglyMeasurable,
      integral_of_hasLaw_biasedRademacherMeasure hr hU,
      integral_of_hasLaw_biasedRademacherMeasure hr hV, sq]
  refine eq_biasedRademacherMeasure hsupp ?_ ?_ <;>
    (rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real]; congr 1; linarith)
/-- Pointwise unsupervised limit transfer: if diagonal noise squares equal `1` and off-diagonal
within-class pair correlations converge to `r ^ 2` as `M → ∞`, then for every binary spin matrix
`ζ`, `unsupervisedHebbianMatrix ζ (noiseSlice χ P M N)` converges to
`unsupervisedLimitHebbianMatrix r ζ`. -/
theorem tendsto_unsupervisedHebbianMatrix_of_tendsto_noise {P N : ℕ} (hN : 0 < N)
    {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ)) {χ : ℕ × ℕ × ℕ → ℝ} {r : ℝ}
    (hsq : ∀ (μ : Fin P) (A : ℕ) (i : Fin N), χ (μ.val, A, i.val) * χ (μ.val, A, i.val) = 1)
    (hcorr : ∀ (μ : Fin P) {i j : Fin N}, i ≠ j →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ A ∈ Finset.range M,
        χ (μ.val, A, i.val) * χ (μ.val, A, j.val)) atTop (𝓝 (r ^ 2))) :
    Tendsto (fun M : ℕ ↦ unsupervisedHebbianMatrix ζ (noiseSlice χ P M N))
      atTop (𝓝 (unsupervisedLimitHebbianMatrix r ζ)) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  refine tendsto_matrix_of_apply fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hlim : unsupervisedLimitHebbianMatrix r ζ i i = (P : ℝ) / (N : ℝ) := by
      rw [unsupervisedLimitHebbianMatrix_def]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        basicHebbianMatrix_apply, smul_eq_mul, (hζ _).mul_self_eq_one i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hN0]; ring
    rw [hlim]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact (unsupervisedHebbianMatrix_diag hN hM hζ (fun μ A ↦ isBinarySpin_iff.mpr fun k ↦
      (mul_self_eq_one_iff.mp (hsq μ A.val k)).symm) i).symm
  · have hlim : unsupervisedLimitHebbianMatrix r ζ i j =
        (1 / (N : ℝ)) * ∑ μ : Fin P, r ^ 2 * (ζ μ i * ζ μ j) := by
      rw [unsupervisedLimitHebbianMatrix_def]
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        basicHebbianMatrix_apply, Finset.mul_sum, mul_left_comm]
    rw [hlim]
    refine ((tendsto_sum_finset Finset.univ fun μ _ ↦
      (hcorr μ hij).mul_const (ζ μ i * ζ μ j)).const_mul (1 / (N : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    rw [unsupervisedHebbianMatrix_def, hebbianCouplingMatrix_apply, Fintype.sum_prod_type]
    simp only [unsupervisedInfoMatrix_apply, corruptedExample_apply, noiseSlice_apply]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range
      (fun A ↦ (χ (μ.val, A, i.val) * ζ μ i) * (χ (μ.val, A, j.val) * ζ μ j)),
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hN0, hM0]
/-- Almost-sure within-class noise square and pair-correlation convergence as `M → ∞`. -/
theorem ae_tendsto_noisePairCorrelation {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (P N : ℕ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) :
    ∀ᵐ ω ∂ν, (∀ (μ : Fin P) (A : ℕ) (i : Fin N),
        χ (μ.val, A, i.val) ω * χ (μ.val, A, i.val) ω = 1) ∧
      (∀ (μ : Fin P) {i j : Fin N}, i ≠ j →
        Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ A ∈ Finset.range M,
          χ (μ.val, A, i.val) ω * χ (μ.val, A, j.val) ω) atTop (𝓝 (r ^ 2))) := by
  obtain ⟨hr, hχ_ind, hχ_law⟩ := isIIDBiasedRademacher_iff.mp hχ
  have hsq_ae : ∀ᵐ ω ∂ν, ∀ (μ : Fin P) (A : ℕ) (i : Fin N),
      χ (μ.val, A, i.val) ω * χ (μ.val, A, i.val) ω = 1 := by
    rw [ae_all_iff]; intro μ; rw [ae_all_iff]; intro A; rw [ae_all_iff]; intro i
    filter_upwards [ae_sq_eq_one_of_hasLaw_biasedRademacherMeasure (hχ_law (μ.val, A, i.val))]
      with _ hω; simpa [sq] using hω
  have hcorr_ae : ∀ᵐ ω ∂ν, ∀ (μ : Fin P) (i j : Fin N), i ≠ j →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ A ∈ Finset.range M,
        χ (μ.val, A, i.val) ω * χ (μ.val, A, j.val) ω) atTop (𝓝 (r ^ 2)) := by
    rw [eventually_all]; intro μ; rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
    · have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
      let Y : ℕ → Ω → ℝ := fun A ω ↦ χ (μ.val, A, i.val) ω * χ (μ.val, A, j.val) ω
      have hindY : Pairwise ((· ⟂ᵢ[ν] ·) on Y) := fun A B hAB ↦ by
        classical
        let S : Finset (ℕ × ℕ × ℕ) := {(μ.val, A, i.val), (μ.val, A, j.val)}
        let T : Finset (ℕ × ℕ × ℕ) := {(μ.val, B, i.val), (μ.val, B, j.val)}
        have hS2 : ∀ x ∈ S, x.2.1 = A := by simp [S]
        have hT2 : ∀ x ∈ T, x.2.1 = B := by simp [T]
        have hST := Finset.disjoint_left.mpr fun x hxS hxT ↦
          hAB ((hS2 x hxS).symm.trans (hT2 x hxT))
        exact (hχ_ind.indepFun_finset₀ S T hST fun idx ↦ (hχ_law idx).aemeasurable).comp
          (by fun_prop : Measurable fun f : S → ℝ ↦
            f ⟨(μ.val, A, i.val), by simp [S]⟩ * f ⟨(μ.val, A, j.val), by simp [S]⟩)
          (by fun_prop : Measurable fun f : T → ℝ ↦
            f ⟨(μ.val, B, i.val), by simp [T]⟩ * f ⟨(μ.val, B, j.val), by simp [T]⟩)
      have hlawY : ∀ A : ℕ, HasLaw (Y A) (biasedRademacherMeasure (r ^ 2)) ν := fun _ ↦
        hasLaw_mul_biasedRademacher_of_indepFun hr (hχ_law _) (hχ_law _)
          (hχ_ind.indepFun fun h ↦ hij_val (Prod.mk.inj (Prod.mk.inj h).2).2)
      filter_upwards [tendsto_ae_empiricalMean_biasedRademacher hindY hlawY] with _ hω _ using hω
  filter_upwards [hsq_ae, hcorr_ae] with _ h1 h2 using ⟨h1, fun μ {i j} hij ↦ h2 μ i j hij⟩
/-- Almost-sure convergence of `unsupervisedHebbianMatrix` to `unsupervisedLimitHebbianMatrix r ζ`
as `M → ∞` for `0 < N` and binary spin archetypes `ζ`. -/
theorem ae_tendsto_unsupervisedHebbianMatrix {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P N : ℕ} (hN : 0 < N) {ζ : Matrix (Fin P) (Fin N) ℝ}
    (hζ : ∀ μ, IsBinarySpin (ζ μ)) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ unsupervisedHebbianMatrix ζ (noiseSlice (χ · ω) P M N))
      atTop (𝓝 (unsupervisedLimitHebbianMatrix r ζ)) :=
  (ae_tendsto_noisePairCorrelation P N hχ).mono fun _ ⟨hsq, hcorr⟩ ↦
    tendsto_unsupervisedHebbianMatrix_of_tendsto_noise hN hζ hsq hcorr
/-- Pointwise convergence of `unsupervisedCouplingMatrix` to `unsupervisedLimitCouplingMatrix r ζ t`
whenever `unsupervisedHebbianMatrix` converges to `unsupervisedLimitHebbianMatrix r ζ` (`0 < N`,
`r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem tendsto_unsupervisedCouplingMatrix_of_tendsto_hebbian {P N : ℕ} (hN : 0 < N)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ∀ M : ℕ, Fin P → Fin M → Fin N → ℝ}
    {r t : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t)
    (hHeb : Tendsto (fun M : ℕ ↦ unsupervisedHebbianMatrix ζ (χ M))
      atTop (𝓝 (unsupervisedLimitHebbianMatrix r ζ))) :
    Tendsto (fun M : ℕ ↦ unsupervisedCouplingMatrix ζ (χ M) t)
      atTop (𝓝 (unsupervisedLimitCouplingMatrix r ζ t)) := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef
    ((posSemidef_unsupervisedLimitHebbianMatrix hr ζ).smul ht)).isUnit).ne_zero
  have hinv := (continuousAt_id.matrix_inv hdet).tendsto.comp
    (tendsto_const_nhds.add (hHeb.const_smul t))
  have hrat : Tendsto (fun M : ℕ ↦ (1 + t) • unsupervisedHebbianMatrix ζ (χ M) *
      (1 + t • unsupervisedHebbianMatrix ζ (χ M))⁻¹)
      atTop (𝓝 (unsupervisedLimitCouplingMatrix r ζ t)) := by
    rw [unsupervisedLimitCouplingMatrix_def]
    exact tendsto_matrix_mul (hHeb.const_smul (1 + t)) hinv
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  symm; rw [unsupervisedCouplingMatrix_def, unsupervisedHebbianMatrix_def]
  exact dreamingCouplingMatrix_eq_hebbian_mul_inv
    (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)) ht _
/-- Almost-sure convergence of `unsupervisedCouplingMatrix` to
`unsupervisedLimitCouplingMatrix r ζ t` as `M → ∞` (`0 < N`, `0 ≤ t`). -/
theorem ae_tendsto_unsupervisedCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P N : ℕ} (hN : 0 < N) {ζ : Matrix (Fin P) (Fin N) ℝ}
    (hζ : ∀ μ, IsBinarySpin (ζ μ)) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ unsupervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t)
      atTop (𝓝 (unsupervisedLimitCouplingMatrix r ζ t)) :=
  (ae_tendsto_unsupervisedHebbianMatrix hN hζ hχ).mono fun _ ↦
    tendsto_unsupervisedCouplingMatrix_of_tendsto_hebbian hN ζ
      (isIIDBiasedRademacher_iff.mp hχ).1 ht
/-- Almost-sure weak convergence of the empirical spectral measure of `unsupervisedCouplingMatrix`
to that of `unsupervisedLimitCouplingMatrix r ζ t` as `M → ∞` (`[NeZero N]`, `0 ≤ t`). -/
theorem ae_tendsto_spectralMeasure_unsupervisedCouplingMatrix_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P N : ℕ} [NeZero N] {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun M : ℕ ↦ (unsupervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t).spectralMeasure
        (isHermitian_unsupervisedCouplingMatrix ζ _ t)) atTop
      (𝓝 ((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
        (isHermitian_unsupervisedLimitCouplingMatrix (isIIDBiasedRademacher_iff.mp hχ).1 ζ ht))) :=
  (ae_tendsto_unsupervisedCouplingMatrix (NeZero.pos N) hζ hχ ht).mono fun _ ↦
    tendsto_spectralMeasure_of_tendsto _ _

/-! ### Thermodynamic-limit operator-norm support bounds and spectral convergence -/

private lemma spectralMeasure_smul_one_add_smul {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (d : ℝ)
    (hB : (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).IsHermitian) :
    (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).spectralMeasure hB =
      (M.spectralMeasure hM).map (fun x ↦ c * x + d) := by
  set U := hM.eigenvectorUnitary; set ev := hM.eigenvalues
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun _ : Fin N ↦ (1 : ℝ)) := by
    rw [Matrix.diagonal_one, map_one]
  have hB_diag : d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun j : Fin N ↦ c * ev j + d) := by
    conv_lhs => rw [h1, show M = conjStarAlgAut ℝ _ U (Matrix.diagonal ev) by
      simpa [ev] using hM.spectral_theorem]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, add_comm]
  have hchar : (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (c * ev j + d)) := by
    rw [hB_diag, conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.charpoly_diagonal]
  let f : ℝ → ℝ := fun x ↦ c * x + d
  have hroots : (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).charpoly.roots =
      Multiset.map (f ∘ hM.eigenvalues₀) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rw [show (fun j : Fin N ↦ c * ev j + d) = (f ∘ hM.eigenvalues₀) ∘
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm by ext; rfl,
        ← Multiset.map_map]; congr 1; simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hanti : Antitone (f ∘ hM.eigenvalues₀) := fun a b hab ↦
    add_le_add_left (mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone hab) hc) d
  have hsort : List.ofFn hB.eigenvalues₀ = List.ofFn (f ∘ hM.eigenvalues₀) := by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀,
      show (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).charpoly.roots.map RCLike.re =
        (d • (1 : Matrix (Fin N) (Fin N) ℝ) + c • M).charpoly.roots by simp,
      hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
  rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀, List.ofFn_inj.mp hsort,
    ← map_empiricalMeasureOfFintype (by fun_prop : Measurable f)]
private lemma spectralMeasure_compl_Icc_eq_zero_of_posSemidef_norm_le
    {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) (hH : A.IsHermitian)
    {R : ℝ} (hnorm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ R) :
    (A.spectralMeasure hH : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralMeasure_congr_eq rfl hH hA.isHermitian,
    Matrix.spectralMeasure_apply A hA.isHermitian isClosed_Icc.measurableSet.compl]
  have hzero : ∀ i : Fin N,
      (Set.Icc 0 R)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.isHermitian.eigenvalues i) = 0 := fun i ↦ by
    refine Set.indicator_of_notMem ?_ _; rw [Set.mem_compl_iff, not_not]
    exact ⟨hA.eigenvalues_nonneg i, (Real.le_norm_self _).trans <| (norm_le_pi_norm _ i).trans <|
      (Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA.isHermitian).symm.trans_le hnorm⟩
  simp [hzero]
private lemma tendsto_pnat_val_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun _ hN ↦ (le_max_left b 1).trans hN⟩
private def rademacherClamp (x : ℝ) : ℝ := max (-1) (min 1 x)
private lemma eventually_opNorm_schedule_bounds {P : ℕ → ℕ} {α : ℝ}
    (hTDL : IsThermodynamicLimit P α) :
    ∃ K N₀ : ℕ, 1 ≤ K ∧ ∀ N ≥ N₀, 1 ≤ N ∧ 0 < P N ∧ N ≤ K * P N ∧ P N ≤ 2 * N ∧
      (((3 * Nat.log 2 N + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 : ℝ) ^ 2 / (P N : ℝ) ≤ 1 / 2 ∧
      2 * (K : ℝ) * (P N : ℝ) * (2 : ℝ)⁻¹ ^ (3 * Nat.log 2 N + 1) ≤
        16 * (K : ℝ) * (1 / (N : ℝ) ^ 2) := by
  let K : ℕ := Nat.ceil (2 / α) + 1
  have hlog_atTop : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun _ hN ↦ Nat.le_log_of_pow_le (by norm_num) hN⟩
  have hpow_div : Tendsto (fun N : ℕ ↦ ((3 * Nat.log 2 N + 2 : ℕ) : ℝ) ^ 4 /
      (2 : ℝ) ^ Nat.log 2 N) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℕ ↦ 1250 * (((L + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (L + 1)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)).const_mul 1250
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_) (h0.comp hlog_atTop)
    set L := Nat.log 2 N
    have hle : ((3 * L + 2 : ℕ) : ℝ) ≤ 5 * ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hp4 := (pow_le_pow_left₀ (by positivity) hle 4).trans_eq
      (by ring : (5 * ((L + 1 : ℕ) : ℝ)) ^ 4 = 625 * ((L + 1 : ℕ) : ℝ) ^ 4)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [Function.comp_apply, pow_succ, div_le_iff₀ h2pos]
    exact hp4.trans_eq (by field_simp [h2pos.ne']; ring)
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 0 < P N ∧ N ≤ K * P N ∧ P N ≤ 2 * N ∧
      (((3 * Nat.log 2 N + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 : ℝ) ^ 2 / (P N : ℝ) ≤ 1 / 2 ∧
      2 * (K : ℝ) * (P N : ℝ) * (2 : ℝ)⁻¹ ^ (3 * Nat.log 2 N + 1) ≤
        16 * (K : ℝ) * (1 / (N : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1, hTDL.eventually_pos,
      hTDL.tendsto_ratio.eventually (Ioi_mem_nhds (half_lt_self hTDL.alpha_pos)),
      hTDL.tendsto_ratio.eventually (Iio_mem_nhds (show α < 2 by linarith [hTDL.alpha_le_one])),
      ((hpow_div.const_mul (2 / α)).eventually
        (Iio_mem_nhds (by norm_num [mul_zero] : (2 / α) * 0 < 1 / 2))).mono fun _ h ↦ h.le]
      with N hN1 hPN_pos hlo hhi hst
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hα_pos : 0 < α := hTDL.alpha_pos
    have hPN_ge : (α / 2) * (N : ℝ) ≤ (P N : ℝ) := ((lt_div_iff₀ hN_pos).mp hlo).le
    have hK_ge : 2 / α ≤ (K : ℝ) := (Nat.le_ceil (2 / α)).trans (by exact_mod_cast Nat.le_succ _)
    have hNK : N ≤ K * P N := by
      exact_mod_cast
        (show (N : ℝ) = (2 / α) * ((α / 2) * (N : ℝ)) by field_simp [hα_pos.ne']).trans_le
          (mul_le_mul hK_ge hPN_ge (by positivity) (by positivity))
    have hPN2 : P N ≤ 2 * N := by exact_mod_cast ((div_lt_iff₀ hN_pos).mp hhi).le
    set L := Nat.log 2 N
    have hpow_N : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hstep : (((3 * L + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 : ℝ) ^ 2 / (P N : ℝ) ≤ 1 / 2 :=
      (by push_cast; ring : (((3 * L + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 : ℝ) ^ 2 / (P N : ℝ) =
          ((3 * L + 2 : ℕ) : ℝ) ^ 4 / (P N : ℝ)).trans_le <|
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          ((mul_le_mul_of_nonneg_left hpow_N (by positivity)).trans hPN_ge)).trans <|
          (by field_simp [hα_pos.ne', h2L.ne'] : ((3 * L + 2 : ℕ) : ℝ) ^ 4 / ((α / 2) * 2 ^ L) =
            (2 / α) * (((3 * L + 2 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ L)).trans_le hst
    have hNlt : (N : ℝ) ≤ 2 * (2 : ℝ) ^ L := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      rw [pow_succ, mul_comm] at hlt; exact_mod_cast hlt.le
    have h2inv : (2 : ℝ)⁻¹ ^ L ≤ 2 / (N : ℝ) := by
      rw [inv_pow]; exact (inv_anti₀ (half_pos hN_pos) (by linarith)).trans_eq (by field_simp)
    have hm_le : (2 : ℝ)⁻¹ ^ (3 * L + 1) ≤ 4 / (N : ℝ) ^ 3 := by
      rw [mul_comm 3 L, pow_succ, pow_mul]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2inv 3)
        (by positivity)).trans_eq (by field_simp [hN_pos.ne']; ring)
    have hPN_r : (P N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hPN2
    exact ⟨hN1, hPN_pos, hNK, hPN2, hstep,
      (mul_le_mul (mul_le_mul_of_nonneg_left hPN_r (by positivity)) hm_le
        (by positivity) (by positivity)).trans_eq (by field_simp [hN_pos.ne']; ring)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨K, N₀, Nat.le_add_left 1 _, hN₀⟩
private def opNormTailEvent {Ω : Type*} (P : ℕ → ℕ) (K : ℕ) (ξt : ℕ × ℕ → Ω → ℝ) (m : ℕ) :
    Set Ω :=
  open scoped Matrix.Norms.L2Operator in
  {ω | (32 * (K : ℝ)) < ‖((P m : ℝ)⁻¹) •
    ((patternSlice (ξt · ω) (P m) m)ᵀ * ((patternSlice (ξt · ω) (P m) m)ᵀ)ᵀ)‖}
private lemma measure_opNormTailEvent_le
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {ξt : ℕ × ℕ → Ω → ℝ} (hξt_ind : iIndepFun ξt ν)
    (hξt_law : ∀ idx, HasLaw (ξt idx) rademacherMeasure ν) (hξt_bdd : ∀ idx ω, |ξt idx ω| ≤ 1)
    {N K : ℕ} (hN1 : 1 ≤ N) (hPN_pos : 0 < P N) (hK1 : 1 ≤ K) (hNK : N ≤ K * P N)
    (hstep : (((3 * Nat.log 2 N + 1 : ℕ) : ℝ) + 1) ^ 4 * (1 : ℝ) ^ 2 / (P N : ℝ) ≤ 1 / 2) :
    ν (opNormTailEvent P K ξt N) ≤
      ENNReal.ofReal (2 * (K : ℝ) * (P N : ℝ) * (2 : ℝ)⁻¹ ^ (3 * Nat.log 2 N + 1)) := by
  open scoped Matrix.Norms.L2Operator in
  let W : Ω → Matrix (Fin N) (Fin (P N)) ℝ := fun ω ↦ (patternSlice (ξt · ω) (P N) N)ᵀ
  have hindW : iIndepFun (fun ij : Fin N × Fin (P N) ↦ fun ω ↦ W ω ij.1 ij.2) ν :=
    hξt_ind.precomp fun a b hab ↦
      Prod.ext (Fin.ext (Prod.mk.inj hab).2) (Fin.ext (Prod.mk.inj hab).1)
  have hvarW : ∀ i j, ∫ ω, (W ω i j) ^ 2 ∂ν = 1 := fun i j ↦ by
    have hsq1 : (fun ω ↦ (W ω i j) ^ 2) =ᵐ[ν] fun _ ↦ (1 : ℝ) :=
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hξt_law (j.val, i.val)).map_eq).mono
        fun ω hω ↦ by change (ξt (j.val, i.val) ω) ^ 2 = 1; rcases hω with h | h <;> norm_num [h]
    rw [integral_congr_ae hsq1, integral_const, probReal_univ, one_smul]
  exact ProbabilityTheory.measure_l2_opNorm_sampleCovariance_gt_le
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1) hPN_pos (Nat.succ_pos _) hK1 hNK le_rfl hindW
    (fun i j ↦ (hξt_law (j.val, i.val)).aemeasurable.aestronglyMeasurable)
    (fun i j ↦ (hξt_law (j.val, i.val)).integral_eq.trans integral_id_rademacherMeasure) hvarW
    (fun ω i j ↦ hξt_bdd (j.val, i.val) ω) hstep
/-- Uniform eventual compact-support bound for `basicHebbianMatrix` in the thermodynamic limit:
there exists `R₀ ≥ 0` such that almost surely, eventually for `N : ℕ+`, the empirical spectral
measure of `basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)` assigns zero mass outside
`[0, R₀]`. -/
theorem exists_ae_eventually_basicHebbian_spectralMeasure_compl_Icc_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)).spectralMeasure
        (isHermitian_basicHebbianMatrix _) : Measure ℝ) (Set.Icc 0 R₀)ᶜ = 0 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hξ_ind, hξ_law⟩ := isIIDStandardRademacher_iff.mp hξ
  obtain ⟨K, N₀, hK1, hN₀⟩ := eventually_opNorm_schedule_bounds hTDL
  refine ⟨64 * (K : ℝ), by positivity, ?_⟩
  have hclamp_meas : Measurable rademacherClamp :=
    measurable_const.max (measurable_const.min measurable_id)
  let ξt : ℕ × ℕ → Ω → ℝ := fun idx ω ↦ rademacherClamp (ξ idx ω)
  have hξt_indep : iIndepFun ξt ν := hξ_ind.comp (fun _ ↦ rademacherClamp) (fun _ ↦ hclamp_meas)
  have hξt_ae : ∀ idx : ℕ × ℕ, ξt idx =ᵐ[ν] ξ idx := fun idx ↦ by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hξ_law idx).map_eq]
      with ω hω; rcases hω with h1 | h1 <;> dsimp [ξt, rademacherClamp] <;> rw [h1] <;> norm_num
  have hξt_law : ∀ idx : ℕ × ℕ, HasLaw (ξt idx) rademacherMeasure ν := fun idx ↦
    ⟨hclamp_meas.aemeasurable.comp_aemeasurable (hξ_law idx).aemeasurable,
      (Measure.map_congr (hξt_ae idx)).trans (hξ_law idx).map_eq⟩
  have hξt_bdd : ∀ idx ω, |ξt idx ω| ≤ 1 := fun _ _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hS_le : ∀ k : ℕ, ν (opNormTailEvent P K ξt (k + N₀)) ≤
      ENNReal.ofReal (16 * (K : ℝ) * (1 / ((k + N₀ : ℕ) : ℝ) ^ 2)) := fun k ↦ by
    obtain ⟨hN1, hPN_pos, hNK, _, hstep_k, htail_k⟩ := hN₀ (k + N₀) (Nat.le_add_left _ _)
    exact (measure_opNormTailEvent_le hξt_indep hξt_law hξt_bdd
      hN1 hPN_pos hK1 hNK hstep_k).trans (ENNReal.ofReal_le_ofReal htail_k)
  have htsum_ne_top : (∑' k : ℕ, ν (opNormTailEvent P K ξt (k + N₀))) ≠ ⊤ := by
    have hsum_r : Summable (fun k : ℕ ↦ 16 * (K : ℝ) * (1 / ((k + N₀ : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff N₀).mpr
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _)
    have hrhs : (∑' k : ℕ, ENNReal.ofReal (16 * (K : ℝ) * (1 / ((k + N₀ : ℕ) : ℝ) ^ 2))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hrhs
      (tsum_le_tsum (f := fun k : ℕ ↦ ν (opNormTailEvent P K ξt (k + N₀))) hS_le)
  filter_upwards [ae_all_iff.mpr hξt_ae, MeasureTheory.ae_eventually_notMem htsum_ne_top]
    with ω hω_eq hω_bc
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω_bc
  rw [eventually_atTop]; refine ⟨⟨max (K₁ + N₀) 1, by positivity⟩, fun N hN ↦ ?_⟩
  have hN_sum : K₁ + N₀ ≤ (N : ℕ) := (le_max_left _ _).trans hN
  have hN_ge0 : N₀ ≤ (N : ℕ) := (Nat.le_add_left N₀ K₁).trans hN_sum
  obtain ⟨hN1, hPN_pos, _, hPN2, _, _⟩ := hN₀ N hN_ge0
  have hnot_mem : ω ∉ opNormTailEvent P K ξt N := by
    have hne := hK₁ ((N : ℕ) - N₀) (Nat.le_sub_of_add_le hN_sum)
    rwa [Nat.sub_add_cancel hN_ge0] at hne
  have hnot : ¬ (32 * (K : ℝ)) < ‖((P N : ℝ)⁻¹) •
      ((patternSlice (ξt · ω) (P N) N)ᵀ * ((patternSlice (ξt · ω) (P N) N)ᵀ)ᵀ)‖ := hnot_mem
  have hHeb_eq : basicHebbianMatrix (patternSlice (ξ · ω) (P N) N) =
      ((P N : ℝ) / (N : ℝ)) • (((P N : ℝ)⁻¹) •
        ((patternSlice (ξt · ω) (P N) N)ᵀ * ((patternSlice (ξt · ω) (P N) N)ᵀ)ᵀ)) := by
    have hPN0 : (P N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hPN_pos).ne'
    have hslice : patternSlice (ξ · ω) (P N) N = patternSlice (ξt · ω) (P N) N := by
      ext μ i; exact (hω_eq (μ.val, i.val)).symm
    rw [hslice, basicHebbianMatrix_def, hebbianCouplingMatrix_def, Matrix.transpose_transpose,
      smul_smul]; congr 1; field_simp [hPN0]
  have hrat_le : (P N : ℝ) / (N : ℝ) ≤ 2 :=
    (div_le_iff₀ (by exact_mod_cast hN1)).mpr (by exact_mod_cast hPN2)
  have hnorm_le : ‖basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)‖ ≤ 64 * (K : ℝ) := by
    rw [hHeb_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul hrat_le (not_lt.mp hnot) (norm_nonneg _) zero_le_two).trans_eq (by ring)
  exact spectralMeasure_compl_Icc_eq_zero_of_posSemidef_norm_le
    ((basicHebbianMatrix_def _).symm ▸
      posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg (N : ℕ)) _) _ hnorm_le

private lemma spectralMeasure_basicHebbian_eq_map_sampleCovariance {p n : ℕ} [NeZero p]
    (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ) :
    (basicHebbianMatrix X).spectralMeasure (isHermitian_basicHebbianMatrix X) =
      ((Matrix.sampleCovariance Xᵀ).spectralMeasure
        (Matrix.isHermitian_sampleCovariance Xᵀ)).map (fun x ↦ ((n : ℝ) / (p : ℝ)) * x + 0) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have heq : basicHebbianMatrix X = (0 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) +
      ((n : ℝ) / (p : ℝ)) • Matrix.sampleCovariance Xᵀ := by
    rw [zero_smul, zero_add, basicHebbianMatrix_def, hebbianCouplingMatrix_def,
      Matrix.sampleCovariance_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Fintype.card_fin, smul_smul]; congr 1; field_simp [hn0]
  have hH : ((0 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) +
      ((n : ℝ) / (p : ℝ)) • Matrix.sampleCovariance Xᵀ).IsHermitian :=
    heq ▸ isHermitian_basicHebbianMatrix X
  rw [spectralMeasure_congr_eq heq (isHermitian_basicHebbianMatrix X) hH]
  exact spectralMeasure_smul_one_add_smul (Matrix.isHermitian_sampleCovariance Xᵀ)
    (by positivity) 0 hH
/-- Almost-sure weak convergence of the empirical spectral measure of `basicHebbianMatrix` to
`basicLimitingProbMeasure _ _ 0` in the thermodynamic limit (`N → ∞`, `P(N) / N → α`). -/
theorem ae_tendsto_spectralMeasure_basicHebbianMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ (basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)).spectralMeasure
        (isHermitian_basicHebbianMatrix _))
      atTop (𝓝 (basicLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one 0)) := by
  obtain ⟨hξ_ind, hξ_law⟩ := isIIDStandardRademacher_iff.mp hξ
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 0 < P N ∧ (α / 2) * (N : ℝ) ≤ (P N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hTDL.eventually_pos,
      hTDL.tendsto_ratio.eventually (Ici_mem_nhds (half_lt_self hTDL.alpha_pos))]
      with N hN1 hPN hlo using ⟨hN1, hPN, (le_div_iff₀ (by exact_mod_cast hN1)).mp hlo⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let p : ℕ → ℕ := fun k ↦ k + N₀
  let n : ℕ → ℕ := fun k ↦ P (k + N₀)
  have hp_pos : ∀ k, 0 < p k := fun k ↦ by obtain ⟨h1, _⟩ := hN₀ N₀ le_rfl; dsimp [p]; omega
  let _ : ∀ k, Nonempty (Fin (p k)) := fun k ↦ ⟨⟨0, hp_pos k⟩⟩
  have hS : IsMarchenkoPasturSchedule p n α⁻¹ := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨hp_pos, fun k ↦ (hN₀ _ (Nat.le_add_left _ _)).2.1,
      hTDL.tendsto_numPatterns_atTop.comp (tendsto_add_atTop_nat N₀), inv_pos.mpr hTDL.alpha_pos,
      ((hTDL.tendsto_ratio.comp (tendsto_add_atTop_nat N₀)).inv₀ hTDL.alpha_pos.ne').congr
        fun k ↦ by simp [p, n]⟩
  have hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left (4 / α ^ 2))
    obtain ⟨_, _, hPN_ge⟩ := hN₀ (k + N₀) (Nat.le_add_left _ _)
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (hN₀ N₀ le_rfl).1 k
    have hlo : (α / 2) * ((k + 1 : ℕ) : ℝ) ≤ (n k : ℝ) :=
      (mul_le_mul_of_nonneg_left hk1_le (half_pos hTDL.alpha_pos).le).trans hPN_ge
    have hα_pos : 0 < α := hTDL.alpha_pos
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (inv_anti₀ (sq_pos_of_pos (mul_pos (half_pos hα_pos) hk_pos))
      (pow_le_pow_left₀ (by positivity) hlo 2)).trans_eq
      (by field_simp [hα_pos.ne', hk_pos.ne']; ring)
  let A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ := fun _ ↦ 1
  have hAnorm : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖A k‖ ≤ (1 : ℝ) := by
    open scoped Matrix.Norms.L2Operator in
    refine Filter.Eventually.of_forall fun k ↦
      Matrix.l2_opNorm_le_of_row_col_sum 1 zero_le_one (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [Finset.sum_eq_single i] <;>
        [simp; (intro b _ hb; simp [Matrix.one_apply_ne hb.symm]); simp]
    · rw [Finset.sum_eq_single j] <;> simp [Matrix.one_apply]
  let μ1 : ProbabilityMeasure ℝ :=
    ⟨Measure.dirac 1, isCompactNonnegProbMeasure_dirac_one.isProbabilityMeasure⟩
  have hμ1_coe : (μ1 : Measure ℝ) = Measure.dirac 1 := by rfl
  have hspecA : Tendsto (fun k ↦ (A k).spectralMeasure (Matrix.PosSemidef.one).isHermitian)
      atTop (𝓝 μ1) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_; let _ : NeZero (p k) := ⟨(hp_pos k).ne'⟩
    have heq1 : (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) =
        (1 : ℝ) • 1 + (0 : ℝ) • (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by simp
    have hH1 : ((1 : ℝ) • 1 + (0 : ℝ) • (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ)).IsHermitian := by
      simp
    symm; apply ProbabilityMeasure.toMeasure_injective
    rw [spectralMeasure_congr_eq heq1 Matrix.PosSemidef.one.isHermitian hH1,
      spectralMeasure_smul_one_add_smul Matrix.isHermitian_zero le_rfl 1 hH1,
      ProbabilityMeasure.toMeasure_map, hμ1_coe]
    ext s hs; rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs]
    by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
  let Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    fun k ω ↦ (patternSlice (ξ · ω) (n k) (p k))ᵀ
  have hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) ν 1 := fun k ↦ by
    rw [isStandardizedFourthMomentMatrix_iff]
    have hind : iIndepFun (fun ij : Fin (p k) × Fin (n k) ↦ fun ω ↦ Z k ω ij.1 ij.2) ν :=
      hξ_ind.precomp fun a b hab ↦
        Prod.ext (Fin.ext (Prod.mk.inj hab).2) (Fin.ext (Prod.mk.inj hab).1)
    have hpm1 : ∀ i j, ∀ᵐ ω ∂ν, Z k ω i j = 1 ∨ Z k ω i j = -1 := fun i j ↦
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hξ_law (j.val, i.val)).map_eq
    have hae2 : ∀ i j, (fun ω ↦ (Z k ω i j) ^ 2) =ᵐ[ν] fun _ ↦ (1 : ℝ) := fun i j ↦
      (hpm1 i j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
    have hae4 : ∀ i j, (fun ω ↦ (Z k ω i j) ^ 4) =ᵐ[ν] fun _ ↦ (1 : ℝ) := fun i j ↦
      (hpm1 i j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
    refine ⟨hind, fun i j ↦ ?_, fun i j ↦
      (hξ_law (j.val, i.val)).integral_eq.trans integral_id_rademacherMeasure,
      fun i j ↦ by rw [integral_congr_ae (hae2 i j), integral_const, probReal_univ, one_smul],
      fun i j ↦ (integrable_const (1 : ℝ)).congr (hae4 i j).symm,
      fun i j ↦ by rw [integral_congr_ae (hae4 i j), integral_const, probReal_univ, one_smul]⟩
    have hlaw0 : HasLaw (ξ (j.val, i.val)) (biasedRademacherMeasure 0) ν := by
      rw [biasedRademacherMeasure_zero]; exact hξ_law (j.val, i.val)
    exact integrable_of_hasLaw_biasedRademacherMeasure hlaw0
  filter_upwards [anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
    hS hsum zero_lt_one isCompactNonnegProbMeasure_dirac_one zero_le_one hAnorm
    (fun _ ↦ Matrix.PosSemidef.one) hspecA hZ] with ω hω
  have hcov_eq : ∀ k : ℕ, (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (A k) (Z k ω)) =
      (Matrix.sampleCovariance (Z k ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z k ω)) := fun k ↦
    spectralMeasure_congr_eq (by simp [A, Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one]) _ _
  simp_rw [hcov_eq] at hω
  let μMP : ProbabilityMeasure ℝ := ⟨generalizedMarchenkoPasturMeasure α⁻¹ (Measure.dirac 1),
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure (inv_pos.mpr hTDL.alpha_pos)
      isCompactNonnegProbMeasure_dirac_one).isProbabilityMeasure⟩
  have hMP_coe : (μMP : Measure ℝ) = generalizedMarchenkoPasturMeasure α⁻¹ (Measure.dirac 1) := by
    rfl
  have haff := tendsto_probMeasure_map_affine (μlim := μMP) hω
    (hTDL.tendsto_ratio.comp (tendsto_add_atTop_nat N₀)) (tendsto_const_nhds (x := (0 : ℝ)))
  have hlim_eq : μMP.map (fun x ↦ α * x + 0) =
      basicLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one 0 :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, hMP_coe, basicLimitingProbMeasure_toMeasure,
        basicLimitingMeasure_zero,
        generalizedMarchenkoPasturMeasure_dirac (inv_pos.mpr hTDL.alpha_pos) zero_le_one]
      simpa [one_mul, add_zero] using map_mul_marchenkoPasturMeasure_inv hTDL.alpha_pos
        hTDL.alpha_le_one
  rw [hlim_eq] at haff
  let G : ∀ (m : ℕ) [NeZero m], ProbabilityMeasure ℝ := fun m _ ↦
    (basicHebbianMatrix (patternSlice (ξ · ω) (P m) m)).spectralMeasure
      (isHermitian_basicHebbianMatrix _)
  have hG_cast : ∀ {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂], m₁ = m₂ → G m₁ = G m₂ := by
    rintro m _ i1 i2 rfl; cases Subsingleton.elim i1 i2; rfl
  let instShift : ∀ k, NeZero (k + N₀) := fun k ↦ ⟨(hp_pos k).ne'⟩
  have haff' : Tendsto (fun k ↦ @G (k + N₀) (instShift k)) atTop
      (𝓝 (basicLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one 0)) :=
    haff.congr fun k ↦ (@spectralMeasure_basicHebbian_eq_map_sampleCovariance (k + N₀)
      (P (k + N₀)) (instShift k) (hN₀ _ (Nat.le_add_left _ _)).2.1
      (patternSlice (ξ · ω) (P (k + N₀)) (k + N₀))).symm
  have hsub_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ) - N₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max (b + N₀) 1, by positivity⟩, fun N hN ↦
      Nat.le_sub_of_add_le ((le_max_left _ _).trans hN)⟩
  refine (haff'.comp hsub_atTop).congr' ?_
  filter_upwards [tendsto_pnat_val_atTop.eventually (eventually_ge_atTop N₀)] with N hN
  exact @hG_cast ((N : ℕ) - N₀ + N₀) (N : ℕ) (instShift _) _ (Nat.sub_add_cancel hN)

/-! ### Unified affine-Hebbian and dreaming-streamed thermodynamic limits -/

private noncomputable def streamClamped (t x : ℝ) : ℝ := eigenvalueStream t (max 0 x)
private lemma continuous_streamClamped {t : ℝ} (ht : 0 ≤ t) : Continuous (streamClamped t) := by
  unfold streamClamped; rw [funext (eigenvalueStream_def t)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by
    have : 0 ≤ max 0 x := le_max_left 0 x; positivity
private lemma map_streamClamped_eq_of_ae_nonneg {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    μ.map (streamClamped t) = μ.map (eigenvalueStream t) :=
  Measure.map_congr <| hμ.mono fun x hx ↦ by simp [streamClamped, max_eq_right hx]
private lemma map_affine_limitingHebbianMeasure (α σSq δ : ℝ) :
    (limitingHebbianMeasure α 1 0 0).map (fun x ↦ σSq * x + δ) =
      limitingHebbianMeasure α σSq δ δ := by
  have hmeas : Measurable (fun x : ℝ ↦ σSq * x + δ) := by fun_prop
  rw [limitingHebbianMeasure_def, limitingHebbianMeasure_def, Measure.map_add _ _ hmeas,
    Measure.map_smul _ hmeas.aemeasurable, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_dirac' hmeas, mul_zero, zero_add, shiftedMPMeasure_one_zero, shiftedMPMeasure_def]
private lemma map_eigenvalueStream_compl_Icc_eq_zero {μ : Measure ℝ} {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hμ : μ (Set.Icc 0 R)ᶜ = 0) :
    (μ.map (eigenvalueStream t)) (Set.Icc 0 (eigenvalueStream t R))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_eigenvalueStream t) isClosed_Icc.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμ
  rw [Set.mem_preimage, Set.mem_compl_iff] at hx; rw [Set.mem_compl_iff]; intro hmem
  exact hx ⟨eigenvalueStream_nonneg ht hmem.1,
    (strictMonoOn_eigenvalueStream ht).monotoneOn hmem.1 hR hmem.2⟩
private lemma map_affine_compl_Icc_eq_zero {μ : Measure ℝ} {R₀ R₁ c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hbound : c * R₀ + d ≤ R₁) (hμ : μ (Set.Icc 0 R₀)ᶜ = 0) :
    (μ.map (fun x ↦ c * x + d)) (Set.Icc 0 R₁)ᶜ = 0 := by
  rw [Measure.map_apply (by fun_prop) isClosed_Icc.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμ
  rw [Set.mem_preimage, Set.mem_compl_iff] at hx; rw [Set.mem_compl_iff]; intro hmem
  exact hx ⟨add_nonneg (mul_nonneg hc hmem.1) hd,
    (add_le_add (mul_le_mul_of_nonneg_left hmem.2 hc) le_rfl).trans hbound⟩
private lemma ae_tendsto_affine_basicHebbian
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {c δ : ℝ} (hc : 0 ≤ c) {d : ℕ+ → ℝ} (hd : Tendsto d atTop (𝓝 δ))
    {J0 : ∀ N : ℕ+, Ω → Matrix (Fin N) (Fin N) ℝ} (hJ0 : ∀ N ω, (J0 N ω).IsHermitian)
    (hJ0_eq : ∀ N ω, J0 N ω = d N • 1 + c • basicHebbianMatrix (patternSlice (ξ · ω) (P N) N))
    {μlim : ProbabilityMeasure ℝ} (hlim_coe : (μlim : Measure ℝ) = limitingHebbianMeasure α c δ δ) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ (J0 N ω).spectralMeasure (hJ0 N ω)) atTop (𝓝 μlim) := by
  filter_upwards [ae_tendsto_spectralMeasure_basicHebbianMatrix hTDL hξ] with ω hω
  have hmap := tendsto_probMeasure_map_affine hω (tendsto_const_nhds (x := c)) hd
  have hlim : (basicLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one 0).map
      (fun x ↦ c * x + δ) = μlim := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, basicLimitingProbMeasure_toMeasure,
      basicLimitingMeasure_zero, hlim_coe]
    exact map_affine_limitingHebbianMeasure α c δ
  rw [hlim] at hmap; refine hmap.congr fun N ↦ ?_
  have hH : (d N • (1 : Matrix (Fin N) (Fin N) ℝ) +
      c • basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)).IsHermitian := hJ0_eq N ω ▸ hJ0 N ω
  symm; rw [spectralMeasure_congr_eq (hJ0_eq N ω) _ hH]
  exact spectralMeasure_smul_one_add_smul (isHermitian_basicHebbianMatrix _) hc (d N) hH
private lemma ae_tendsto_streamed_affine_basicHebbian
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {c δ t : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (ht : 0 ≤ t) {d : ℕ+ → ℝ} (hd_nn : ∀ N, 0 ≤ d N)
    (hd : Tendsto d atTop (𝓝 δ)) {J0 Jt : ∀ N : ℕ+, Ω → Matrix (Fin N) (Fin N) ℝ}
    (hJ0 : ∀ N ω, (J0 N ω).IsHermitian) (hJt : ∀ N ω, (Jt N ω).IsHermitian)
    (hJ0_eq : ∀ N ω, J0 N ω = d N • 1 + c • basicHebbianMatrix (patternSlice (ξ · ω) (P N) N))
    (hJt_eq : ∀ N ω, ((Jt N ω).spectralMeasure (hJt N ω) : Measure ℝ) =
      ((J0 N ω).spectralMeasure (hJ0 N ω) : Measure ℝ).map (eigenvalueStream t))
    {μlim : ProbabilityMeasure ℝ}
    (hlim_coe : (μlim : Measure ℝ) = limitingDreamingMeasure α c δ δ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ (Jt N ω).spectralMeasure (hJt N ω)) atTop (𝓝 μlim) := by
  let μ0 : ProbabilityMeasure ℝ := limitingHebbianProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one
    c δ δ
  filter_upwards [ae_tendsto_affine_basicHebbian hTDL hξ hc hd hJ0 hJ0_eq (μlim := μ0)
    (limitingHebbianProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one c δ δ)]
    with ω hω
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω
    (continuous_streamClamped ht)
  have hlim : μ0.map (streamClamped t) = μlim := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, limitingHebbianProbMeasure_toMeasure, hlim_coe,
      limitingDreamingMeasure_def]
    exact map_streamClamped_eq_of_ae_nonneg
      ((ae_iff.mpr (limitingHebbianMeasure_compl_Icc_eq_zero α hc hδ hδ)).mono fun _ hx ↦ hx.1) t
  rw [hlim] at hmap
  refine hmap.congr fun N ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hpsd : (J0 N ω).PosSemidef := hJ0_eq N ω ▸ (Matrix.PosSemidef.one.smul (hd_nn N)).add
    (((basicHebbianMatrix_def _).symm ▸
      posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg (N : ℕ)) _).smul hc)
  rw [ProbabilityMeasure.toMeasure_map, hJt_eq N ω]
  exact map_streamClamped_eq_of_ae_nonneg
    (spectralMeasure_congr_eq rfl (hJ0 N ω) hpsd.isHermitian ▸ hpsd.ae_mem_Ici_spectralMeasure) t
private lemma streamed_affine_compl_Icc_and_integral
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {c δ D t : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (ht : 0 ≤ t)
    {d : ℕ+ → ℝ} (hd_nn : ∀ N, 0 ≤ d N) (hd_ub : ∀ᶠ N in atTop, d N ≤ D)
    {Jt : ∀ N : ℕ+, Ω → Matrix (Fin N) (Fin N) ℝ} (hJt : ∀ N ω, (Jt N ω).IsHermitian)
    (hJt_map : ∀ N ω, ((Jt N ω).spectralMeasure (hJt N ω) : Measure ℝ) =
      ((((basicHebbianMatrix (patternSlice (ξ · ω) (P N) N)).spectralMeasure
        (isHermitian_basicHebbianMatrix _) : Measure ℝ).map (fun x ↦ c * x + d N)).map
        (eigenvalueStream t))) :
    (∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((Jt N ω).spectralMeasure (hJt N ω) : Measure ℝ) (Set.Icc 0 R)ᶜ = 0) ∧
    (∀ {f : ℝ → ℝ}, ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} →
      ∀ {μlim : ProbabilityMeasure ℝ},
        (μlim : Measure ℝ) = limitingDreamingMeasure α c δ δ t →
        (∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ (Jt N ω).spectralMeasure (hJt N ω)) atTop (𝓝 μlim)) →
        ∀ᵐ ω ∂ν, Tendsto
          (fun N : ℕ+ ↦ ∫ lam, f lam ∂((Jt N ω).spectralMeasure (hJt N ω) : Measure ℝ))
          atTop (𝓝 (∫ lam, f lam ∂limitingDreamingMeasure α c δ δ t))) := by
  obtain ⟨R₀, hR₀, hsupp⟩ :=
    exists_ae_eventually_basicHebbian_spectralMeasure_compl_Icc_eq_zero hTDL hξ
  have hseq_supp : ∀ R₁ : ℝ, 0 ≤ R₁ → c * R₀ + D ≤ R₁ → ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((Jt N ω).spectralMeasure (hJt N ω) : Measure ℝ)
        (Set.Icc 0 (eigenvalueStream t R₁))ᶜ = 0 := fun R₁ hR₁ hle ↦
    hsupp.mono fun ω hω ↦ (hω.and hd_ub).mono fun N ⟨hN, hdN⟩ ↦ by
      rw [hJt_map N ω]; exact map_eigenvalueStream_compl_Icc_eq_zero hR₁ ht
        (map_affine_compl_Icc_eq_zero hc (hd_nn N) ((add_le_add_right hdN _).trans hle) hN)
  refine ⟨⟨eigenvalueStream t (c * R₀ + D), eigenvalueStream_nonneg ht (by positivity),
    hseq_supp _ (by positivity) le_rfl⟩, fun {f} hf {μlim} hcoe hTend ↦ ?_⟩
  set R₁ := max (c * R₀ + D) (max δ (mpBulkEdgePlus α c δ))
  have hR₁ : 0 ≤ R₁ := (by positivity : 0 ≤ c * R₀ + D).trans (le_max_left _ _)
  have hLimSupp : (μlim : Measure ℝ) (Set.Icc 0 (eigenvalueStream t R₁))ᶜ = 0 := by
    rw [hcoe, limitingDreamingMeasure_def]
    exact map_eigenvalueStream_compl_Icc_eq_zero hR₁ ht
      (measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc_right (le_max_right _ _)))
        (limitingHebbianMeasure_compl_Icc_eq_zero α hc hδ hδ))
  have hdom : Set.Icc 0 (eigenvalueStream t R₁) ⊆ {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} := by
    intro lam ⟨h0, hle⟩
    have hpos : 0 < 1 + t * (1 - eigenvalueStream t R₁) := by
      rw [one_add_mul_one_sub_eigenvalueStream ht hR₁]; positivity
    exact ⟨h0, by nlinarith⟩
  rw [← hcoe]
  filter_upwards [hTend, hseq_supp R₁ hR₁ (le_max_left _ _)] with ω hω hω_s
  exact tendsto_integral_of_tendsto_probMeasure_of_compl_Icc_eq_zero
    (eigenvalueStream_nonneg ht hR₁) hω hω_s hLimSupp (hf.mono hdom)

private lemma basicCoupling_spectralMeasure_eq {P : ℕ} (N : ℕ+) (X : Matrix (Fin P) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ((basicCouplingMatrix X t).spectralMeasure (isHermitian_basicCouplingMatrix X t) : Measure ℝ) =
      ((basicHebbianMatrix X).spectralMeasure
        (isHermitian_basicHebbianMatrix X) : Measure ℝ).map (eigenvalueStream t) := by
  rw [spectralMeasure_congr_eq (basicCouplingMatrix_def X t) _
      (isHermitian_dreamingCouplingMatrix (N : ℝ) X t),
    spectralMeasure_dreamingCouplingMatrix (Nat.cast_pos.mpr N.pos) ht X,
    spectralMeasure_congr_eq (basicHebbianMatrix_def X).symm _ (isHermitian_basicHebbianMatrix X)]
private lemma supervisedLimitCoupling_spectralMeasure_eq {P : ℕ} (N : ℕ+) (r : ℝ)
    (X : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((supervisedLimitCouplingMatrix r X t).spectralMeasure
      (isHermitian_supervisedLimitCouplingMatrix r X t) : Measure ℝ) =
      ((supervisedLimitHebbianMatrix r X).spectralMeasure
        (by rw [← supervisedLimitCouplingMatrix_zero];
            exact isHermitian_supervisedLimitCouplingMatrix r X 0) : Measure ℝ).map
        (eigenvalueStream t) := by
  have h0_eq : hebbianCouplingMatrix (N : ℝ) (r • X) = supervisedLimitHebbianMatrix r X := by
    rw [← dreamingCouplingMatrix_zero, ← supervisedLimitCouplingMatrix_def,
      supervisedLimitCouplingMatrix_zero]
  rw [spectralMeasure_congr_eq (supervisedLimitCouplingMatrix_def r X t) _
      (isHermitian_dreamingCouplingMatrix (N : ℝ) (r • X) t),
    spectralMeasure_dreamingCouplingMatrix (Nat.cast_pos.mpr N.pos) ht (r • X),
    spectralMeasure_congr_eq h0_eq _ _]
private lemma basicCoupling_map_affine_eq {P : ℕ} (N : ℕ+) (X : Matrix (Fin P) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ((basicCouplingMatrix X t).spectralMeasure (isHermitian_basicCouplingMatrix X t) : Measure ℝ) =
      (((basicHebbianMatrix X).spectralMeasure (isHermitian_basicHebbianMatrix X) : Measure ℝ).map
        (fun x ↦ (1 : ℝ) * x + 0)).map (eigenvalueStream t) := by
  rw [basicCoupling_spectralMeasure_eq N X ht]; simp
private lemma supervisedLimitCoupling_map_affine_eq {P : ℕ} (N : ℕ+) (r : ℝ)
    (X : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((supervisedLimitCouplingMatrix r X t).spectralMeasure
      (isHermitian_supervisedLimitCouplingMatrix r X t) : Measure ℝ) =
      (((basicHebbianMatrix X).spectralMeasure (isHermitian_basicHebbianMatrix X) : Measure ℝ).map
        (fun x ↦ r ^ 2 * x + 0)).map (eigenvalueStream t) := by
  have heq : supervisedLimitHebbianMatrix r X = (0 : ℝ) • 1 + (r ^ 2) • basicHebbianMatrix X := by
    rw [zero_smul, zero_add, supervisedLimitHebbianMatrix_def]
  have hH : ((0 : ℝ) • 1 + (r ^ 2) • basicHebbianMatrix X).IsHermitian :=
    heq ▸ (by rw [← supervisedLimitCouplingMatrix_zero];
              exact isHermitian_supervisedLimitCouplingMatrix r X 0)
  rw [supervisedLimitCoupling_spectralMeasure_eq N r X ht, spectralMeasure_congr_eq heq _ hH,
    spectralMeasure_smul_one_add_smul (isHermitian_basicHebbianMatrix X) (sq_nonneg r) 0 hH,
    ProbabilityMeasure.toMeasure_map]
private lemma unsupervisedLimitCoupling_map_affine_eq {P : ℕ} (N : ℕ+) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (X : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((unsupervisedLimitCouplingMatrix r X t).spectralMeasure
      (isHermitian_unsupervisedLimitCouplingMatrix hr X ht) : Measure ℝ) =
      (((basicHebbianMatrix X).spectralMeasure (isHermitian_basicHebbianMatrix X) : Measure ℝ).map
        (fun x ↦ r ^ 2 * x + (P : ℝ) / (N : ℝ) * (1 - r ^ 2))).map (eigenvalueStream t) := by
  have hHu : (((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (r ^ 2) • basicHebbianMatrix X).IsHermitian :=
    unsupervisedLimitHebbianMatrix_def r X ▸ isHermitian_unsupervisedLimitHebbianMatrix r X
  rw [spectralMeasure_unsupervisedLimitCouplingMatrix hr X ht,
    spectralMeasure_congr_eq (unsupervisedLimitHebbianMatrix_def r X) _ hHu,
    spectralMeasure_smul_one_add_smul (isHermitian_basicHebbianMatrix X) (sq_nonneg r) _ hHu,
    ProbabilityMeasure.toMeasure_map]

/-- Uniform eventual compact-support bound for `basicCouplingMatrix` (`0 ≤ t`). -/
theorem exists_ae_eventually_basicCoupling_compl_Icc_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_basicCouplingMatrix _ t) : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 :=
  (streamed_affine_compl_Icc_and_integral hTDL hξ (δ := 0) zero_le_one le_rfl le_rfl ht
    (fun _ ↦ le_rfl) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ isHermitian_basicCouplingMatrix _ t)
    (fun N ω ↦ basicCoupling_map_affine_eq N (patternSlice (ξ · ω) (P N) N) ht)).1
/-- Uniform eventual compact-support bound for `supervisedLimitCouplingMatrix r` (`0 ≤ t`). -/
theorem exists_ae_eventually_supervisedLimitCoupling_compl_Icc_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((supervisedLimitCouplingMatrix r (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_supervisedLimitCouplingMatrix r _ t) : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 :=
  (streamed_affine_compl_Icc_and_integral hTDL hξ (δ := 0) (sq_nonneg r) le_rfl le_rfl ht
    (fun _ ↦ le_rfl) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ isHermitian_supervisedLimitCouplingMatrix r _ t)
    (fun N ω ↦ supervisedLimitCoupling_map_affine_eq N r (patternSlice (ξ · ω) (P N) N) ht)).1
/-- Uniform eventual compact-support bound for `unsupervisedLimitCouplingMatrix r` (`r ∈ [-1, 1]`,
`0 ≤ t`). -/
theorem exists_ae_eventually_unsupervisedLimitCoupling_compl_Icc_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {r t : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((unsupervisedLimitCouplingMatrix r (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_unsupervisedLimitCouplingMatrix hr _ ht) : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hev : ∀ᶠ N : ℕ+ in atTop, (P N : ℝ) / (N : ℝ) * (1 - r ^ 2) ≤ 2 * (1 - r ^ 2) :=
    (tendsto_pnat_val_atTop.eventually (hTDL.tendsto_ratio.eventually
      (Iio_mem_nhds (show α < 2 by linarith [hTDL.alpha_le_one])))).mono
      fun _ h ↦ mul_le_mul_of_nonneg_right h.le hr2
  exact (streamed_affine_compl_Icc_and_integral hTDL hξ (sq_nonneg r)
    (mul_nonneg hTDL.alpha_pos.le hr2) (mul_nonneg zero_le_two hr2) ht
    (fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr2) hev
    (fun _ _ ↦ isHermitian_unsupervisedLimitCouplingMatrix hr _ ht)
    (fun N ω ↦ unsupervisedLimitCoupling_map_affine_eq N hr (patternSlice (ξ · ω) (P N) N) ht)).1

/-- Almost-sure weak convergence of the empirical spectral measure of `basicCouplingMatrix` to
`basicLimitingProbMeasure _ _ t` in the thermodynamic limit for all `0 ≤ t`. -/
theorem ae_tendsto_spectralMeasure_basicCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ (basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_basicCouplingMatrix _ t))
      atTop (𝓝 (basicLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one t)) :=
  ae_tendsto_streamed_affine_basicHebbian hTDL hξ zero_le_one le_rfl ht (fun _ ↦ le_rfl)
    (tendsto_const_nhds (x := (0 : ℝ))) (fun _ _ ↦ isHermitian_basicHebbianMatrix _)
    (fun _ _ ↦ isHermitian_basicCouplingMatrix _ t) (fun _ _ ↦ by simp)
    (fun N ω ↦ basicCoupling_spectralMeasure_eq N (patternSlice (ξ · ω) (P N) N) ht)
    ((basicLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one t).trans
      (basicLimitingMeasure_def α t))
/-- Almost-sure weak convergence of the empirical spectral measure of
`supervisedLimitHebbianMatrix r` to `supervisedLimitingProbMeasure _ _ r 0` in the thermodynamic
limit. -/
theorem ae_tendsto_spectralMeasure_supervisedLimitHebbianMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (r : ℝ) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦
        (supervisedLimitHebbianMatrix r (patternSlice (ξ · ω) (P N) N)).spectralMeasure
          (by rw [← supervisedLimitCouplingMatrix_zero];
              exact isHermitian_supervisedLimitCouplingMatrix r _ 0))
      atTop (𝓝 (supervisedLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r 0)) :=
  ae_tendsto_affine_basicHebbian hTDL hξ (sq_nonneg r) (tendsto_const_nhds (x := (0 : ℝ))) _
    (fun _ _ ↦ by simp [supervisedLimitHebbianMatrix_def])
    (by rw [supervisedLimitingProbMeasure_toMeasure, supervisedLimitingMeasure_def,
          limitingDreamingMeasure_zero])
/-- Almost-sure weak convergence of the empirical spectral measure of
`supervisedLimitCouplingMatrix r` to `supervisedLimitingProbMeasure _ _ r t` in the thermodynamic
limit for all `0 ≤ t`. -/
theorem ae_tendsto_spectralMeasure_supervisedLimitCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦
        (supervisedLimitCouplingMatrix r (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
          (isHermitian_supervisedLimitCouplingMatrix r _ t))
      atTop (𝓝 (supervisedLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t)) :=
  ae_tendsto_streamed_affine_basicHebbian hTDL hξ (sq_nonneg r) le_rfl ht (fun _ ↦ le_rfl)
    (tendsto_const_nhds (x := (0 : ℝ)))
    (fun _ _ ↦ by rw [← supervisedLimitCouplingMatrix_zero];
                  exact isHermitian_supervisedLimitCouplingMatrix r _ 0)
    (fun _ _ ↦ isHermitian_supervisedLimitCouplingMatrix r _ t)
    (fun _ _ ↦ by simp [supervisedLimitHebbianMatrix_def])
    (fun N ω ↦ supervisedLimitCoupling_spectralMeasure_eq N r (patternSlice (ξ · ω) (P N) N) ht)
    ((supervisedLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t).trans
      (supervisedLimitingMeasure_def α r t))
/-- Almost-sure weak convergence of the empirical spectral measure of
`unsupervisedLimitHebbianMatrix r` to `unsupervisedLimitingProbMeasure _ _ r 0` in the
thermodynamic limit. -/
theorem ae_tendsto_spectralMeasure_unsupervisedLimitHebbianMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (r : ℝ) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦
        (unsupervisedLimitHebbianMatrix r (patternSlice (ξ · ω) (P N) N)).spectralMeasure
          (isHermitian_unsupervisedLimitHebbianMatrix r _))
      atTop (𝓝 (unsupervisedLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r 0)) :=
  ae_tendsto_affine_basicHebbian hTDL hξ (sq_nonneg r)
    ((hTDL.tendsto_ratio.comp tendsto_pnat_val_atTop).mul_const (1 - r ^ 2)) _
    (fun _ _ ↦ unsupervisedLimitHebbianMatrix_def r _)
    (by rw [unsupervisedLimitingProbMeasure_toMeasure, unsupervisedLimitingMeasure_def,
          limitingDreamingMeasure_zero])
/-- Almost-sure weak convergence of the empirical spectral measure of
`unsupervisedLimitCouplingMatrix r` to `unsupervisedLimitingProbMeasure _ _ r t` in the
thermodynamic limit (`r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem ae_tendsto_spectralMeasure_unsupervisedLimitCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {r t : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦
        (unsupervisedLimitCouplingMatrix r (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
          (isHermitian_unsupervisedLimitCouplingMatrix hr _ ht))
      atTop (𝓝 (unsupervisedLimitingProbMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t)) := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact ae_tendsto_streamed_affine_basicHebbian hTDL hξ (sq_nonneg r)
    (mul_nonneg hTDL.alpha_pos.le hr2) ht
    (fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr2)
    ((hTDL.tendsto_ratio.comp tendsto_pnat_val_atTop).mul_const (1 - r ^ 2))
    (fun _ _ ↦ isHermitian_unsupervisedLimitHebbianMatrix r _)
    (fun _ _ ↦ isHermitian_unsupervisedLimitCouplingMatrix hr _ ht)
    (fun _ _ ↦ unsupervisedLimitHebbianMatrix_def r _)
    (fun _ _ ↦ spectralMeasure_unsupervisedLimitCouplingMatrix hr _ ht)
    ((unsupervisedLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t).trans
      (unsupervisedLimitingMeasure_def α r t))

/-- Almost-sure convergence of spectral integrals `∫ lam, f lam ∂L_{J^ξ(t)}` to
`∫ lam, f lam ∂basicLimitingMeasure α t` in the thermodynamic limit (`0 ≤ t`) for every `f`
continuous on `{lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}`. -/
theorem ae_tendsto_integral_spectralMeasure_basicCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ ∫ lam, f lam ∂((basicCouplingMatrix (patternSlice (ξ · ω) (P N) N) t
        ).spectralMeasure (isHermitian_basicCouplingMatrix _ t) : Measure ℝ))
      atTop (𝓝 (∫ lam, f lam ∂basicLimitingMeasure α t)) := by
  rw [basicLimitingMeasure_def]
  exact (streamed_affine_compl_Icc_and_integral hTDL hξ (δ := 0) zero_le_one le_rfl le_rfl ht
    (fun _ ↦ le_rfl) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ isHermitian_basicCouplingMatrix _ t)
    (fun N ω ↦ basicCoupling_map_affine_eq N (patternSlice (ξ · ω) (P N) N) ht)).2 hf
    ((basicLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one t).trans
      (basicLimitingMeasure_def α t))
    (ae_tendsto_spectralMeasure_basicCouplingMatrix hTDL hξ ht)
/-- Almost-sure convergence of spectral integrals for `supervisedLimitCouplingMatrix r` to
`∫ lam, f lam ∂supervisedLimitingMeasure α r t` (`0 ≤ t`) for every `f` continuous on
`{lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}`. -/
theorem ae_tendsto_integral_spectralMeasure_supervisedLimitCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ ∫ lam, f lam ∂((supervisedLimitCouplingMatrix r
        (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_supervisedLimitCouplingMatrix r _ t) : Measure ℝ))
      atTop (𝓝 (∫ lam, f lam ∂supervisedLimitingMeasure α r t)) := by
  rw [supervisedLimitingMeasure_def]
  exact (streamed_affine_compl_Icc_and_integral hTDL hξ (δ := 0) (sq_nonneg r) le_rfl le_rfl ht
    (fun _ ↦ le_rfl) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ isHermitian_supervisedLimitCouplingMatrix r _ t)
    (fun N ω ↦ supervisedLimitCoupling_map_affine_eq N r (patternSlice (ξ · ω) (P N) N) ht)).2 hf
    ((supervisedLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t).trans
      (supervisedLimitingMeasure_def α r t))
    (ae_tendsto_spectralMeasure_supervisedLimitCouplingMatrix hTDL hξ r ht)
/-- Almost-sure convergence of spectral integrals for `unsupervisedLimitCouplingMatrix r` to
`∫ lam, f lam ∂unsupervisedLimitingMeasure α r t` (`r ∈ [-1, 1]`, `0 ≤ t`) for every `f`
continuous on `{lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}`. -/
theorem ae_tendsto_integral_spectralMeasure_unsupervisedLimitCouplingMatrix
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ξ : ℕ × ℕ → Ω → ℝ} (hξ : IsIIDStandardRademacher ξ ν)
    {r t : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ ∫ lam, f lam ∂((unsupervisedLimitCouplingMatrix r
        (patternSlice (ξ · ω) (P N) N) t).spectralMeasure
        (isHermitian_unsupervisedLimitCouplingMatrix hr _ ht) : Measure ℝ))
      atTop (𝓝 (∫ lam, f lam ∂unsupervisedLimitingMeasure α r t)) := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hev : ∀ᶠ N : ℕ+ in atTop, (P N : ℝ) / (N : ℝ) * (1 - r ^ 2) ≤ 2 * (1 - r ^ 2) :=
    (tendsto_pnat_val_atTop.eventually (hTDL.tendsto_ratio.eventually
      (Iio_mem_nhds (show α < 2 by linarith [hTDL.alpha_le_one])))).mono
      fun _ h ↦ mul_le_mul_of_nonneg_right h.le hr2
  rw [unsupervisedLimitingMeasure_def]
  exact (streamed_affine_compl_Icc_and_integral hTDL hξ (sq_nonneg r)
    (mul_nonneg hTDL.alpha_pos.le hr2) (mul_nonneg zero_le_two hr2) ht
    (fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr2) hev
    (fun _ _ ↦ isHermitian_unsupervisedLimitCouplingMatrix hr _ ht)
    (fun N ω ↦ unsupervisedLimitCoupling_map_affine_eq N hr (patternSlice (ξ · ω) (P N) N) ht)).2 hf
    ((unsupervisedLimitingProbMeasure_toMeasure hTDL.alpha_pos.le hTDL.alpha_le_one r t).trans
      (unsupervisedLimitingMeasure_def α r t))
    (ae_tendsto_spectralMeasure_unsupervisedLimitCouplingMatrix hTDL hξ hr ht)

end Papers.arxiv_2401_16114
