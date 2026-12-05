module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2407_01098.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conditional Uniform Row Sampling and Matrix Expectations (`arXiv:2407.01098`)

Stochastic row-sampling model and single-step matrix expectation identities for straggler-tolerant
stationary methods (`arXiv:2407.01098`):
1. Matrix Bochner integration helpers (`matrixEntryCLM`, `matrixMulVecCLM`, `matrixTransposeCLM`).
2. The conditional-uniform subset sampling model `IsCondUniformSubset`, consecutive-sample
   collision probability $\binom{N}{t}^{-m}$, the Law of Total Expectation computation of
   $\mathbb{E}[E_{\mathcal{T}}]$ (`lem1`), and the unbiased iteration-matrix identity
   $\mathbb{E}[I - \widehat{\omega} D_{\mathcal{T}} A] = I - \omega A$ (`pro121`).

## Main declarations

- `Papers.arxiv_2407_01098.matrixEntryCLM`, `Papers.arxiv_2407_01098.integral_matrix_apply`,
  `Papers.arxiv_2407_01098.matrixMulVecCLM`, `Papers.arxiv_2407_01098.integral_matrix_mulVec`,
  `Papers.arxiv_2407_01098.matrixTransposeCLM`,
  `Papers.arxiv_2407_01098.integral_matrix_transpose`.
- `Papers.arxiv_2407_01098.IsCondUniformSubset`,
  `Papers.arxiv_2407_01098.IsCondUniformSubset.integral_rowSelectionMatrix`,
  `Papers.arxiv_2407_01098.IsCondUniformSubset.integral_errMatrix`,
  `Papers.arxiv_2407_01098.IsCondUniformSubset.integral_one_sub_smul_rowSelectionMatrix_mul`,
  `Papers.arxiv_2407_01098.IsCondUniformSubset.integral_one_sub_smul_rowSelectionMatrix_mul_eq`,
  `Papers.arxiv_2407_01098.meas_iInter_eq_subset_of_iIndepFun`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 2
(`\label{def:one}`, lines 180–196) and Section 3 (`\label{lem1}`,
lines 338–446).

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2407_01098

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section MatrixIntegrals

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuous linear functional reading matrix entry `(i, j)`. -/
noncomputable def matrixEntryCLM [Fintype ι] [Fintype κ] [DecidableEq κ] (i : ι) (j : κ) :
    Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

/-- Definitional unfolding of `matrixEntryCLM`. -/
theorem matrixEntryCLM_def [Fintype ι] [Fintype κ] [DecidableEq κ] (i : ι) (j : κ)
    (M : Matrix ι κ ℝ) : matrixEntryCLM i j M = M i j := by
  rfl

@[simp, grind =]
theorem matrixEntryCLM_apply [Fintype ι] [Fintype κ] [DecidableEq κ] (i : ι) (j : κ)
    (M : Matrix ι κ ℝ) : matrixEntryCLM i j M = M i j := by
  rfl

/-- Bochner integration of matrices commutes with entry evaluation. -/
theorem integral_matrix_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Ω → Matrix ι κ ℝ} (hM : Integrable M μ) (i : ι) (j : κ) :
    (∫ ω, M ω ∂μ) i j = ∫ ω, M ω i j ∂μ := by
  exact ((matrixEntryCLM i j).integral_comp_comm hM).symm

/-- Continuous linear map sending a matrix `M` to `M *ᵥ v`. -/
noncomputable def matrixMulVecCLM [Fintype ι] [Fintype κ] [DecidableEq κ] (v : κ → ℝ) :
    Matrix ι κ ℝ →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
    (∑ j : κ, |v j|)
    fun M ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (norm_nonneg M))]
      intro i
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, mul_comm |v j|]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M i j)
        (abs_nonneg _)

/-- Definitional unfolding of `matrixMulVecCLM`. -/
theorem matrixMulVecCLM_def [Fintype ι] [Fintype κ] [DecidableEq κ] (v : κ → ℝ)
    (M : Matrix ι κ ℝ) : matrixMulVecCLM v M = M *ᵥ v := by
  rfl

@[simp, grind =]
theorem matrixMulVecCLM_apply [Fintype ι] [Fintype κ] [DecidableEq κ] (v : κ → ℝ)
    (M : Matrix ι κ ℝ) : matrixMulVecCLM v M = M *ᵥ v := by
  rfl

/-- Bochner integration of matrices commutes with `(*ᵥ v)`. -/
theorem integral_matrix_mulVec [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Ω → Matrix ι κ ℝ} (hM : Integrable M μ) (v : κ → ℝ) :
    (∫ ω, M ω ∂μ) *ᵥ v = ∫ ω, M ω *ᵥ v ∂μ := by
  exact ((matrixMulVecCLM v).integral_comp_comm hM).symm

/-- Continuous linear map sending a square matrix `M` to its transpose `Mᵀ`. -/
noncomputable def matrixTransposeCLM [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1
    fun M ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Definitional unfolding of `matrixTransposeCLM`. -/
theorem matrixTransposeCLM_def [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    matrixTransposeCLM M = Mᵀ := by
  rfl

@[simp, grind =]
theorem matrixTransposeCLM_apply [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    matrixTransposeCLM M = Mᵀ := by
  rfl

/-- Bochner integration of square matrices commutes with transposition. -/
theorem integral_matrix_transpose [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} (hM : Integrable M μ) :
    (∫ ω, M ω ∂μ)ᵀ = ∫ ω, (M ω)ᵀ ∂μ := by
  exact (matrixTransposeCLM.integral_comp_comm hM).symm

end MatrixIntegrals

section CondUniformSubset

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Stochastic row-sampling model: `T` takes integer values in `[1, N]` almost surely, `S` has
cardinality `T` almost surely, and conditionally on `T = t`, each `t`-element subset `U` of `ι`
has conditional probability $\binom{N}{t}^{-1}$. -/
def IsCondUniformSubset (μ : Measure Ω) (T : Ω → ℕ) (S : Ω → Finset ι) : Prop :=
  Measurable T ∧ Measurable S ∧ (∀ᵐ ω ∂μ, 1 ≤ T ω ∧ T ω ≤ Fintype.card ι) ∧
    (∀ᵐ ω ∂μ, (S ω).card = T ω) ∧
    ∀ (t : ℕ) (U : Finset ι), U.card = t →
      μ (T ⁻¹' {t} ∩ S ⁻¹' {U}) = ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ * μ (T ⁻¹' {t})

/-- Definitional unfolding of `IsCondUniformSubset`. -/
theorem isCondUniformSubset_def (μ : Measure Ω) (T : Ω → ℕ) (S : Ω → Finset ι) :
    IsCondUniformSubset μ T S ↔
      Measurable T ∧ Measurable S ∧ (∀ᵐ ω ∂μ, 1 ≤ T ω ∧ T ω ≤ Fintype.card ι) ∧
        (∀ᵐ ω ∂μ, (S ω).card = T ω) ∧
        ∀ (t : ℕ) (U : Finset ι), U.card = t →
          μ (T ⁻¹' {t} ∩ S ⁻¹' {U}) = ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ * μ (T ⁻¹' {t}) := by
  rfl

@[simp, grind =]
theorem isCondUniformSubset_iff {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι} :
    IsCondUniformSubset μ T S ↔
      Measurable T ∧ Measurable S ∧ (∀ᵐ ω ∂μ, 1 ≤ T ω ∧ T ω ≤ Fintype.card ι) ∧
        (∀ᵐ ω ∂μ, (S ω).card = T ω) ∧
        ∀ (t : ℕ) (U : Finset ι), U.card = t →
          μ (T ⁻¹' {t} ∩ S ⁻¹' {U}) = ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ * μ (T ⁻¹' {t}) := by
  rfl

theorem IsCondUniformSubset.measurable_T {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) : Measurable T := by
  exact h.1

theorem IsCondUniformSubset.measurable_S {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) : Measurable S := by
  exact h.2.1

theorem IsCondUniformSubset.ae_range_T {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) : ∀ᵐ ω ∂μ, 1 ≤ T ω ∧ T ω ≤ Fintype.card ι := by
  exact h.2.2.1

theorem IsCondUniformSubset.ae_card_S {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) : ∀ᵐ ω ∂μ, (S ω).card = T ω := by
  exact h.2.2.2.1

theorem IsCondUniformSubset.cond_uniform {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) {t : ℕ} {U : Finset ι} (hU : U.card = t) :
    μ (T ⁻¹' {t} ∩ S ⁻¹' {U}) = ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ * μ (T ⁻¹' {t}) := by
  exact h.2.2.2.2 t U hU

/-- On any probability space admitting `IsCondUniformSubset`, the index type `ι` is nonempty. -/
theorem IsCondUniformSubset.nonempty {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) : Nonempty ι := by
  by_contra hEmpty
  have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hEmpty)
  have hfalse : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h.ae_range_T] with ω hω
    omega
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ, one_ne_zero] at hfalse

/-- Under `IsCondUniformSubset`, `(T · : ℝ)` is integrable on any probability space. -/
theorem IsCondUniformSubset.integrable_T {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    Integrable (fun ω ↦ (T ω : ℝ)) μ := by
  refine Integrable.of_bound
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp h.measurable_T).aestronglyMeasurable
    (Fintype.card ι : ℝ) ?_
  filter_upwards [h.ae_range_T] with ω hω
  rw [Real.norm_natCast]
  exact_mod_cast hω.2

/-- Lower bound $1 \le \mathbb{E}[T]$. -/
theorem IsCondUniformSubset.one_le_integral_T {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    1 ≤ ∫ ω, (T ω : ℝ) ∂μ := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ ω, (T ω : ℝ) ∂μ := by
      refine integral_mono_ae h1 h.integrable_T ?_
      filter_upwards [h.ae_range_T] with ω hω
      exact_mod_cast hω.1

/-- Strict positivity $0 < \mathbb{E}[T]$. -/
theorem IsCondUniformSubset.integral_T_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    0 < ∫ ω, (T ω : ℝ) ∂μ :=
  lt_of_lt_of_le zero_lt_one h.one_le_integral_T

/-- Upper bound $\mathbb{E}[T] \le N$. -/
theorem IsCondUniformSubset.integral_T_le_card {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    ∫ ω, (T ω : ℝ) ∂μ ≤ (Fintype.card ι : ℝ) := by
  have hc : Integrable (fun _ : Ω ↦ (Fintype.card ι : ℝ)) μ := integrable_const _
  calc ∫ ω, (T ω : ℝ) ∂μ ≤ ∫ _ : Ω, (Fintype.card ι : ℝ) ∂μ := by
        refine integral_mono_ae h.integrable_T hc ?_
        filter_upwards [h.ae_range_T] with ω hω
        exact_mod_cast hω.2
    _ = (Fintype.card ι : ℝ) := by simp

/-- Marginal probability of observing a specific row subset `U`:
$\mu(S = U) = \binom{N}{|U|}^{-1} \mu(T = |U|)$. -/
theorem IsCondUniformSubset.meas_subset_eq_const {μ : Measure Ω}
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) (U : Finset ι) :
    μ (S ⁻¹' {U}) = ((Fintype.card ι).choose U.card : ℝ≥0∞)⁻¹ * μ (T ⁻¹' {U.card}) := by
  have hae : (S ⁻¹' {U} : Set Ω) =ᵐ[μ] (T ⁻¹' {U.card} ∩ S ⁻¹' {U} : Set Ω) := by
    filter_upwards [h.ae_card_S] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hSU ↦ ⟨by rw [← hSU, hω], hSU⟩, fun hmem ↦ hmem.2⟩
  rw [measure_congr hae, h.cond_uniform rfl]

/-- Across `m` mutually independent row-subset draws `S 0, ..., S (m - 1)` from models with fixed
cardinality `t` (`μ (T i ⁻¹' {t}) = 1`), the probability that all `m` draws select the same
`t`-element subset `U` is $\binom{N}{t}^{-m}$ (equal to $N^{-m}$ when $t = N - 1$). -/
theorem meas_iInter_eq_subset_of_iIndepFun {μ : Measure Ω}
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι} (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    (hIndep : iIndepFun S μ) {t : ℕ} (hT_const : ∀ i, μ (T i ⁻¹' {t}) = 1)
    {U : Finset ι} (hU : U.card = t) (m : ℕ) :
    μ (⋂ i ∈ Finset.range m, S i ⁻¹' {U}) = (((Fintype.card ι).choose t : ℝ≥0∞)⁻¹) ^ m := by
  rw [hIndep.meas_biInter (S := Finset.range m) fun _ _ ↦ ⟨{U}, MeasurableSet.singleton U, rfl⟩]
  trans ∏ _i ∈ Finset.range m, (((Fintype.card ι).choose t : ℝ≥0∞)⁻¹)
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(hModel i).meas_subset_eq_const U, hU, hT_const i, mul_one]
  · simp

/-- When $T_i = N - 1$ with probability `1`, the probability of observing the same
$(N - 1)$-element row subset `U` across `m` independent draws equals $N^{-m}$. -/
theorem meas_iInter_eq_subset_card_sub_one {μ : Measure Ω}
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι} (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    (hIndep : iIndepFun S μ)
    (hT_const : ∀ i, μ (T i ⁻¹' {Fintype.card ι - 1}) = 1)
    {U : Finset ι} (hU : U.card = Fintype.card ι - 1) (m : ℕ) :
    μ (⋂ i ∈ Finset.range m, S i ⁻¹' {U}) = (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ m) := by
  have hcard : 1 ≤ Fintype.card ι := by
    by_contra hlt
    have h0 : Fintype.card ι = 0 := by omega
    have hsub : T 0 ⁻¹' {Fintype.card ι - 1} ⊆
        {ω | ¬ (1 ≤ T 0 ω ∧ T 0 ω ≤ Fintype.card ι)} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, h0] at hω
      simp [hω]
    have hzero : μ (T 0 ⁻¹' {Fintype.card ι - 1}) = 0 :=
      measure_mono_null hsub (ae_iff.mp (hModel 0).ae_range_T)
    exact one_ne_zero (hT_const 0 ▸ hzero)
  have hch : (Fintype.card ι).choose (Fintype.card ι - 1) = Fintype.card ι := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard
    rw [hk, add_comm 1 k, Nat.add_sub_cancel, Nat.choose_succ_self_right]
  rw [meas_iInter_eq_subset_of_iIndepFun hModel hIndep hT_const hU m, hch]

private lemma choose_pred_div_choose_real {N t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ N) :
    (((N - 1).choose (t - 1) : ℕ) : ℝ) / ((N.choose t : ℕ) : ℝ) = (t : ℝ) / (N : ℝ) := by
  have hnat : t * N.choose t = N * (N - 1).choose (t - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq n k).symm
  have hchoose_pos : 0 < N.choose t := Nat.choose_pos ht₂
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose_ne : ((N.choose t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hreal : (t : ℝ) * ((N.choose t : ℕ) : ℝ) = (N : ℝ) * (((N - 1).choose (t - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  field_simp
  linarith

private lemma isCondUniformSubset_ae_indicator_rowSelection [DecidableEq ι]
    {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    (fun ω ↦ rowSelectionMatrix (R := ℝ) (S ω)) =ᵐ[μ]
      fun ω ↦ ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ U ∈ (Finset.univ : Finset ι).powersetCard t,
          (T ⁻¹' {t} ∩ S ⁻¹' {U}).indicator (fun _ ↦ rowSelectionMatrix (R := ℝ) U) ω := by
  filter_upwards [h.ae_range_T, h.ae_card_S] with ω hT hS
  have ht_mem : T ω ∈ Finset.Icc 1 (Fintype.card ι) := Finset.mem_Icc.mpr hT
  have hU_mem : S ω ∈ (Finset.univ : Finset ι).powersetCard (T ω) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  symm
  rw [Finset.sum_eq_single (T ω)]
  · rw [Finset.sum_eq_single (S ω)]
    · simp
    · intro U _ hU
      have hnot : ω ∉ T ⁻¹' {T ω} ∩ S ⁻¹' {U} := fun hmem ↦ hU hmem.2.symm
      simp [Set.indicator_of_notMem hnot]
    · intro habs; exact (habs hU_mem).elim
  · intro t _ ht
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    have hnot : ω ∉ T ⁻¹' {t} ∩ S ⁻¹' {U} := fun hmem ↦ ht hmem.1.symm
    simp [Set.indicator_of_notMem hnot]
  · intro habs; exact (habs ht_mem).elim

private lemma isCondUniformSubset_ae_indicator_T {μ : Measure Ω} {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) :
    (fun ω ↦ (T ω : ℝ)) =ᵐ[μ]
      fun ω ↦ ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        (T ⁻¹' {t}).indicator (fun _ ↦ (t : ℝ)) ω := by
  filter_upwards [h.ae_range_T] with ω hT
  symm
  rw [Finset.sum_eq_single (T ω)]
  · simp
  · intro t _ ht
    have hnot : ω ∉ T ⁻¹' {t} := fun hmem ↦ ht hmem.symm
    simp [Set.indicator_of_notMem hnot]
  · intro habs; exact (habs (Finset.mem_Icc.mpr hT)).elim

private lemma isCondUniformSubset_integral_T_eq_sum {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℕ} {S : Ω → Finset ι} (h : IsCondUniformSubset μ T S) :
    ∫ ω, (T ω : ℝ) ∂μ = ∑ t ∈ Finset.Icc 1 (Fintype.card ι), μ.real (T ⁻¹' {t}) * (t : ℝ) := by
  rw [integral_congr_ae (isCondUniformSubset_ae_indicator_T h)]
  have hint : ∀ t ∈ Finset.Icc 1 (Fintype.card ι),
      Integrable (fun ω ↦ (T ⁻¹' {t}).indicator (fun _ ↦ (t : ℝ)) ω) μ := fun t _ ↦
    Integrable.indicator (integrable_const _) (h.measurable_T (MeasurableSet.singleton t))
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator (h.measurable_T (MeasurableSet.singleton t)),
    setIntegral_const, smul_eq_mul]

/-- Integrability of the random row-selection matrix $D_{S(\omega)}$. -/
theorem IsCondUniformSubset.integrable_rowSelectionMatrix [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) :
    Integrable (fun ω ↦ rowSelectionMatrix (R := ℝ) (S ω)) μ := by
  have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
      ∑ U ∈ (Finset.univ : Finset ι).powersetCard t,
        (T ⁻¹' {t} ∩ S ⁻¹' {U}).indicator
          (fun _ ↦ rowSelectionMatrix (R := ℝ) U) ω) μ := by
    refine integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun U _ ↦ ?_
    exact Integrable.indicator (integrable_const _)
      ((h.measurable_T (MeasurableSet.singleton t)).inter
        (h.measurable_S (MeasurableSet.singleton U)))
  exact hint_sum.congr (isCondUniformSubset_ae_indicator_rowSelection h).symm

/-- Expected row-selection matrix identity: $\mathbb{E}[D_S] = (\mathbb{E}[T] / N) I$. -/
theorem IsCondUniformSubset.integral_rowSelectionMatrix [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) :
    ∫ ω, rowSelectionMatrix (R := ℝ) (S ω) ∂μ =
      ((∫ ω, (T ω : ℝ) ∂μ) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  have hint : ∀ t ∈ Finset.Icc 1 (Fintype.card ι),
      ∀ U ∈ (Finset.univ : Finset ι).powersetCard t,
        Integrable (fun ω ↦ (T ⁻¹' {t} ∩ S ⁻¹' {U}).indicator
          (fun _ ↦ rowSelectionMatrix (R := ℝ) U) ω) μ := fun t _ U _ ↦
    Integrable.indicator (integrable_const _)
      ((h.measurable_T (MeasurableSet.singleton t)).inter
        (h.measurable_S (MeasurableSet.singleton U)))
  rw [integral_congr_ae (isCondUniformSubset_ae_indicator_rowSelection h),
    integral_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun U hU ↦ hint t ht U hU]
  have hsum :
      (∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ∫ ω, ∑ U ∈ (Finset.univ : Finset ι).powersetCard t,
          (T ⁻¹' {t} ∩ S ⁻¹' {U}).indicator
            (fun _ ↦ rowSelectionMatrix (R := ℝ) U) ω ∂μ) =
      ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        (μ.real (T ⁻¹' {t}) * ((t : ℝ) / (Fintype.card ι : ℝ))) • (1 : Matrix ι ι ℝ) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_bounds := Finset.mem_Icc.mp ht
    rw [integral_finsetSum _ fun U hU ↦ hint t ht U hU]
    have hinner :
        (∑ U ∈ (Finset.univ : Finset ι).powersetCard t,
          ∫ ω, (T ⁻¹' {t} ∩ S ⁻¹' {U}).indicator
            (fun _ ↦ rowSelectionMatrix (R := ℝ) U) ω ∂μ) =
        ∑ U ∈ (Finset.univ : Finset ι).powersetCard t,
          (μ.real (T ⁻¹' {t}) * (((Fintype.card ι).choose t : ℕ) : ℝ)⁻¹) •
            rowSelectionMatrix (R := ℝ) U := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hcardU : U.card = t := (Finset.mem_powersetCard.mp hU).2
      rw [integral_indicator ((h.measurable_T (MeasurableSet.singleton t)).inter
          (h.measurable_S (MeasurableSet.singleton U))),
        setIntegral_const]
      congr 1
      rw [Measure.real_def, h.cond_uniform hcardU, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
      rfl
    rw [hinner, ← Finset.smul_sum,
      sum_powersetCard_rowSelectionMatrix ht_bounds.1, smul_smul]
    congr 1
    rw [mul_assoc, ← div_eq_inv_mul,
      choose_pred_div_choose_real ht_bounds.1 ht_bounds.2]
  rw [hsum, ← Finset.sum_smul, isCondUniformSubset_integral_T_eq_sum h, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Integrability of the perturbation matrix
$E_{S(\omega)} = \widehat{\omega}(I - D_{S(\omega)})A$. -/
theorem IsCondUniformSubset.integrable_errMatrix [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    Integrable (fun ω ↦ errMatrix A ω_hat (S ω)) μ := by
  have heq : (fun ω ↦ errMatrix A ω_hat (S ω)) =
      fun ω ↦ ω_hat • (((1 : Matrix ι ι ℝ) - rowSelectionMatrix (R := ℝ) (S ω)) * A) :=
    funext fun ω ↦ errMatrix_def A ω_hat (S ω)
  rw [heq]
  exact (((integrable_const (1 : Matrix ι ι ℝ)).sub
    h.integrable_rowSelectionMatrix).mul_const A).smul ω_hat

/-- Under conditional-uniform row sampling, the expectation of the perturbation matrix is
$\mathbb{E}[E_S] = \frac{N - \mathbb{E}[T]}{N} \widehat{\omega} A$. -/
theorem IsCondUniformSubset.integral_errMatrix [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    ∫ ω, errMatrix A ω_hat (S ω) ∂μ =
      (((Fintype.card ι : ℝ) - ∫ ω, (T ω : ℝ) ∂μ) / (Fintype.card ι : ℝ) * ω_hat) • A := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by
    have := h.nonempty
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (fun ω ↦ errMatrix A ω_hat (S ω)) =
      fun ω ↦ ω_hat • (((1 : Matrix ι ι ℝ) - rowSelectionMatrix (R := ℝ) (S ω)) * A) :=
    funext fun ω ↦ errMatrix_def A ω_hat (S ω)
  have hmul : ∫ ω, ((1 : Matrix ι ι ℝ) - rowSelectionMatrix (R := ℝ) (S ω)) * A ∂μ =
      (∫ ω, (1 : Matrix ι ι ℝ) - rowSelectionMatrix (R := ℝ) (S ω) ∂μ) * A := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Pi.sub_apply] using
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip A).integral_comp_comm
        ((integrable_const (1 : Matrix ι ι ℝ)).sub h.integrable_rowSelectionMatrix)
  rw [heq, integral_smul, hmul]
  have hint_diff : ∫ ω, (1 : Matrix ι ι ℝ) - rowSelectionMatrix (R := ℝ) (S ω) ∂μ =
      (1 : Matrix ι ι ℝ) - ∫ ω, rowSelectionMatrix (R := ℝ) (S ω) ∂μ := by
    simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using
      integral_sub (integrable_const (1 : Matrix ι ι ℝ)) h.integrable_rowSelectionMatrix
  rw [hint_diff, h.integral_rowSelectionMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.one_mul, smul_sub, smul_smul]
  nth_rw 1 [← one_smul ℝ A]
  rw [smul_smul, mul_one, ← sub_smul]
  congr 1
  field_simp

/-- When $\mathbb{E}[T] = N - 1$, $\mathbb{E}[E_S] = (\widehat{\omega} / N) A$. -/
theorem IsCondUniformSubset.integral_errMatrix_of_integral_T_eq_card_sub_one [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S)
    (hET : ∫ ω, (T ω : ℝ) ∂μ = (Fintype.card ι : ℝ) - 1)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    ∫ ω, errMatrix A ω_hat (S ω) ∂μ = (ω_hat / (Fintype.card ι : ℝ)) • A := by
  rw [h.integral_errMatrix, hET]; congr 1; ring

/-- When $\mathbb{E}[T] = 1$, $\mathbb{E}[E_S] = ((N - 1) \widehat{\omega} / N) A$. -/
theorem IsCondUniformSubset.integral_errMatrix_of_integral_T_eq_one [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (hET : ∫ ω, (T ω : ℝ) ∂μ = 1)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    ∫ ω, errMatrix A ω_hat (S ω) ∂μ =
      (((Fintype.card ι : ℝ) - 1) * ω_hat / (Fintype.card ι : ℝ)) • A := by
  rw [h.integral_errMatrix, hET, div_mul_eq_mul_div]

/-- Integrability of the random Richardson iteration matrix
$I - \widehat{\omega} D_{S(\omega)} A$. -/
theorem IsCondUniformSubset.integrable_one_sub_smul_rowSelectionMatrix_mul [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    Integrable (fun ω ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S ω) * A)) μ := by
  exact (integrable_const (1 : Matrix ι ι ℝ)).sub
    ((h.integrable_rowSelectionMatrix.mul_const A).smul ω_hat)

/-- Expected random Richardson iteration matrix for arbitrary $\widehat{\omega}$:
$\mathbb{E}[I - \widehat{\omega} D_S A] = I - \frac{\mathbb{E}[T]}{N} \widehat{\omega} A$. -/
theorem IsCondUniformSubset.integral_one_sub_smul_rowSelectionMatrix_mul [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    ∫ ω, (1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S ω) * A)) ∂μ =
      1 - (((∫ ω, (T ω : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A := by
  have hmul : ∫ ω, rowSelectionMatrix (R := ℝ) (S ω) * A ∂μ =
      (∫ ω, rowSelectionMatrix (R := ℝ) (S ω) ∂μ) * A := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip A).integral_comp_comm
        h.integrable_rowSelectionMatrix
  have hsub := integral_sub (f := fun _ ↦ (1 : Matrix ι ι ℝ))
    (g := fun ω ↦ ω_hat • (rowSelectionMatrix (R := ℝ) (S ω) * A))
    (integrable_const (1 : Matrix ι ι ℝ))
    ((h.integrable_rowSelectionMatrix.mul_const A).smul ω_hat)
  simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul, integral_smul, hmul,
    h.integral_rowSelectionMatrix, smul_mul_assoc, Matrix.one_mul, smul_smul, mul_comm ω_hat]
    using hsub

/-- Unbiased iteration-matrix identity: when $\widehat{\omega} = \frac{N}{\mathbb{E}[T]} \omega$,
$\mathbb{E}[I - \widehat{\omega} D_S A] = I - \omega A$. -/
theorem IsCondUniformSubset.integral_one_sub_smul_rowSelectionMatrix_mul_eq [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (A : Matrix ι ι ℝ) (ω : ℝ) :
    ∫ ω₀, (1 - (((Fintype.card ι : ℝ) / ∫ ω', (T ω' : ℝ) ∂μ) * ω) •
        (rowSelectionMatrix (R := ℝ) (S ω₀) * A)) ∂μ =
      1 - ω • A := by
  have hne_N : (Fintype.card ι : ℝ) ≠ 0 := by
    have := h.nonempty
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne_T : ∫ ω', (T ω' : ℝ) ∂μ ≠ 0 := h.integral_T_pos.ne'
  rw [h.integral_one_sub_smul_rowSelectionMatrix_mul]
  congr 2
  field_simp

end CondUniformSubset

end Papers.arxiv_2407_01098
