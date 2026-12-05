module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Kowal, "Facilitating
   heterogeneous effect estimation via statistically efficient categorical modifiers",
   arXiv:2408.00618 (v1), https://arxiv.org/abs/2408.00618, DOI:
   https://doi.org/10.1080/01621459.2026.2635078. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Statistics.LinearModel.FrischWaughLovell
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Papers.arxiv_2408_00618.ConstrainedEstimation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
# Continuous-Covariate Estimation Invariance under Abundance-Based Constraints
Section 3.1 (Theorems 3--5) and Appendix A FWL proofs of Daniel R. Kowal, *Facilitating
heterogeneous effect estimation via statistically efficient categorical modifiers*
(`arXiv:2408.00618v1`), formalized under standard Lean axioms.
## Main declarations
`indicatorMatrix`, `ctsCatMatrix`, `groupSampleVar`, `groupSampleCov`, `globalMeanGroupCov`,
`thm_cts_slope_invariant`, `ancova_abc_covFactor_slope_eq`, `thm_int_full_slopes_invariant`,
`multivar_full_abc_covFactor_slopes_eq`, `globalMeanGroupCov_not_invariant_counterexample`,
`auxCovariateDesign`, `auxFitted`, `auxResidual`, `thm_int_local_slope_invariant`,
`multivar_local_abc_covFactor_slope_eq`, `multivar_abc_nonvacuity_witness`.
## Source correspondence (`arXiv:2408.00618v1`)
`\label{eq-v}`, `\label{thm-cts}`, `\label{thm-int-full}`, `\label{thm-int-local}`.
## Formalization notes
Line 1013 (`arXiv:2408.00618v1`) writes `globalMeanGroupCov` before Theorem 4 vs. `groupSampleCov`
on line 1746 (`globalMeanGroupCov_not_invariant_counterexample`,
`groupSampleCov_auxResidual_eq_globalMeanGroupCov`). -/
@[expose] public section
namespace Papers.arxiv_2408_00618
open ProbabilityTheory
open scoped Matrix
open Matrix (fromCols fromBlocks mulVec mulVec_mulVec zero_mulVec mulVec_zero fromBlocks_mulVec
  fromCols_mulVec fromCols_mulVec_sumElim diagonal vecMul dotProduct_mulVec vecMul_transpose
  mulVec_sub det_diagonal)
private abbrev grp {ι R : Type*} [Fintype ι] [DecidableEq R] (r : ι → R) (ℓ : R) : Finset ι :=
    Finset.univ.filter fun i ↦ r i = ℓ
private lemma fromBlocks_zero_mulVec_eq_zero_iff {M₁ Θ₁ M₂ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂]
    [IsEmpty M₁] (A₂ : Matrix M₂ Θ₂ ℝ) (θ : Θ₁ ⊕ Θ₂ → ℝ) : fromBlocks (0 : Matrix M₁ Θ₁ ℝ) 0 0 A₂ *ᵥ
    θ = 0 ↔ A₂ *ᵥ (θ ∘ Sum.inr) = 0 := by
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  refine ⟨fun h ↦ funext fun m ↦ by simpa using congrFun h (.inr m), fun h ↦ funext ?_⟩
  rintro (m | m); exacts [isEmptyElim m, by simpa using congrFun h m]
private lemma fromBlocks_diag_mulVec_eq_zero_iff {M₁ Θ₁ M₂ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] (A₁
    : Matrix M₁ Θ₁ ℝ) (A₂ : Matrix M₂ Θ₂ ℝ) (θ : Θ₁ ⊕ Θ₂ → ℝ) : fromBlocks A₁ 0 0 A₂ *ᵥ θ = 0 ↔ A₁
    *ᵥ (θ ∘ Sum.inl) = 0 ∧ A₂ *ᵥ (θ ∘ Sum.inr) = 0 := by
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  refine ⟨fun h ↦ ⟨funext fun m ↦ by simpa using congrFun h (.inl m),
    funext fun m ↦ by simpa using congrFun h (.inr m)⟩, fun ⟨h₁, h₂⟩ ↦ funext ?_⟩
  rintro (m | m); exacts [congrFun h₁ m, congrFun h₂ m]
private lemma card_filter_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq R] {r : ι → R} {ℓ : R}
    (h : ∃ i, r i = ℓ) : ((grp r ℓ).card : ℝ) ≠ 0 := let ⟨i, hi⟩ := h
  Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩)
private lemma nonempty_of_surj {ι R : Type*} [Nonempty R] {r : ι → R} (h : ∀ ℓ, ∃ i, r i = ℓ) :
    Nonempty ι := let ⟨ℓ⟩ := ‹Nonempty R›; let ⟨i, _⟩ := h ℓ; ⟨i⟩
section IndicatorAndMoments
variable {ι R : Type*} [DecidableEq R]
/-- Categorical dummy-variable matrix $Z \in \mathbb{R}^{\iota \times R}$. -/
def indicatorMatrix (r : ι → R) : Matrix ι R ℝ := Matrix.of fun i ℓ ↦ if r i = ℓ then 1 else 0
lemma indicatorMatrix_def (r : ι → R) : indicatorMatrix r = Matrix.of fun i ℓ ↦ if r i = ℓ then 1
    else 0 := rfl
@[simp, grind =] lemma indicatorMatrix_apply (r : ι → R) (i : ι) (ℓ : R) : indicatorMatrix r i ℓ =
    if r i = ℓ then 1 else 0 := rfl
@[simp] lemma indicatorMatrix_mulVec [Fintype R] (r : ι → R) (β : R → ℝ) (i : ι) :
    (indicatorMatrix r *ᵥ β) i = β (r i) := by simp [mulVec, dotProduct]
/-- Continuous-by-categorical interaction matrix $Z_x = \mathrm{diag}(x) Z$. -/
def ctsCatMatrix [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (r : ι → R) : Matrix ι R ℝ := diagonal x *
    indicatorMatrix r
lemma ctsCatMatrix_def [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (r : ι → R) : ctsCatMatrix x r =
    diagonal x * indicatorMatrix r := rfl
@[simp, grind =] lemma ctsCatMatrix_apply [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (r : ι → R)
    (i : ι) (ℓ : R) : ctsCatMatrix x r i ℓ = if r i = ℓ then x i else 0 := by simp [ctsCatMatrix]
@[simp] lemma ctsCatMatrix_mulVec [Fintype ι] [DecidableEq ι] [Fintype R] (x : ι → ℝ) (r : ι → R) (γ
    : R → ℝ) (i : ι) : (ctsCatMatrix x r *ᵥ γ) i = x i * γ (r i) := by
  simp [mulVec, dotProduct]
/-- Intercept plus categorical indicator matrix `[1  Z]` on `Unit ⊕ R`. -/
def catInterceptDesign (r : ι → R) : Matrix ι (Unit ⊕ R) ℝ := fromCols (Matrix.of fun _ _ ↦ 1)
    (indicatorMatrix r)
@[simp] theorem catInterceptDesign_mulVec [Fintype R] (r : ι → R) (θ₀ : Unit ⊕ R → ℝ) (i : ι) :
    (catInterceptDesign r *ᵥ θ₀) i = θ₀ (.inl ()) + θ₀ (.inr (r i)) := by
  simp [catInterceptDesign, mulVec, dotProduct]
variable [Fintype ι]
/-- Within-group empirical variance $\hat{\sigma}_{x[\ell]}^2$. -/
noncomputable def groupSampleVar (r : ι → R) (x : ι → ℝ) (ℓ : R) : ℝ := (∑ i ∈ Finset.univ.filter
    (fun i ↦ r i = ℓ), (x i - groupMean r x ℓ) ^ 2) / (Finset.univ.filter fun i ↦ r i = ℓ).card
lemma groupSampleVar_def (r : ι → R) (x : ι → ℝ) : groupSampleVar r x = fun ℓ ↦ (∑ i ∈
    Finset.univ.filter (fun i ↦ r i = ℓ), (x i - groupMean r x ℓ) ^ 2) / (Finset.univ.filter fun i ↦
    r i = ℓ).card := rfl
@[simp, grind =] lemma groupSampleVar_apply (r : ι → R) (x : ι → ℝ) (ℓ : R) : groupSampleVar r x ℓ =
    (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), (x i - groupMean r x ℓ) ^ 2) / ((Finset.univ.filter
    (fun i ↦ r i = ℓ)).card : ℝ) := rfl
lemma groupSampleVar_nonneg (r : ι → R) (x : ι → ℝ) (ℓ : R) : 0 ≤ groupSampleVar r x ℓ := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
/-- Within-group empirical covariance around `groupMean`. -/
noncomputable def groupSampleCov (r : ι → R) (u v : ι → ℝ) (ℓ : R) : ℝ := (∑ i ∈ Finset.univ.filter
    (fun i ↦ r i = ℓ), (u i - groupMean r u ℓ) * (v i - groupMean r v ℓ)) / ((Finset.univ.filter
    (fun i ↦ r i = ℓ)).card : ℝ)
lemma groupSampleCov_def (r : ι → R) (u v : ι → ℝ) : groupSampleCov r u v = fun ℓ ↦ (∑ i ∈
    Finset.univ.filter (fun i ↦ r i = ℓ), (u i - groupMean r u ℓ) * (v i - groupMean r v ℓ)) /
    ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) := rfl
@[simp, grind =] lemma groupSampleCov_apply (r : ι → R) (u v : ι → ℝ) (ℓ : R) : groupSampleCov r u v
    ℓ = (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), (u i - groupMean r u ℓ) * (v i - groupMean r v
    ℓ)) / ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) := rfl
/-- Within-group empirical covariance of a covariate with itself equals `groupSampleVar`. -/
theorem groupSampleCov_self (r : ι → R) (x : ι → ℝ) (ℓ : R) :
    groupSampleCov r x x ℓ = groupSampleVar r x ℓ := by simp [sq]
theorem groupSampleCov_comm (r : ι → R) (u v : ι → ℝ) (ℓ : R) : groupSampleCov r u v ℓ =
    groupSampleCov r v u ℓ := by
  simp only [groupSampleCov_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma sum_filter_demean_mul (r : ι → R) (u v : ι → ℝ) (ℓ : R) : (∑ i ∈ grp r ℓ, (u i -
    groupMean r u ℓ) * (v i - groupMean r v ℓ)) = ∑ i ∈ grp r ℓ, (u i - groupMean r u ℓ) * v i := by
  have h0 : ∑ i ∈ grp r ℓ, (u i - groupMean r u ℓ) * groupMean r v ℓ = 0 := by
    rw [← Finset.sum_mul, show (∑ i ∈ grp r ℓ, (u i - groupMean r u ℓ)) = ∑ i ∈ grp r ℓ,
      withinGroupDemean r u i from Finset.sum_congr rfl fun i hi ↦ by
        rw [withinGroupDemean_apply, (Finset.mem_filter.mp hi).2],
      sum_withinGroupDemean_filter, zero_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
theorem groupSampleCov_eq_mul_sub (r : ι → R) (u v : ι → ℝ) {ℓ : R} (hℓ : ∃ i : ι, r i = ℓ) :
    groupSampleCov r u v ℓ = (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), u i * v i) /
    ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) - groupMean r u ℓ * groupMean r v ℓ := by
  have hc := card_filter_ne_zero hℓ; apply mul_right_cancel₀ hc
  rw [groupSampleCov_apply, sum_filter_demean_mul, sub_mul, div_mul_cancel₀ _ hc,
    div_mul_cancel₀ _ hc, mul_assoc, groupMean_apply r v ℓ, div_mul_cancel₀ _ hc]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
/-- Within-group sample variance on a nonempty group `ℓ` equals mean square minus squared mean. -/
theorem groupSampleVar_eq_sq_sub (r : ι → R) (x : ι → ℝ) {ℓ : R} (hℓ : ∃ i : ι, r i = ℓ) :
    groupSampleVar r x ℓ = (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), x i ^ 2) /
    ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) - groupMean r x ℓ ^ 2 := by
  simpa only [groupSampleCov_self, sq] using groupSampleCov_eq_mul_sub r x x hℓ
/-- Average cross-product within group `ℓ` centered around the global sample means `sampleMean u`
and `sampleMean v`. -/
noncomputable def globalMeanGroupCov (r : ι → R) (u v : ι → ℝ) (ℓ : R) : ℝ := (∑ i ∈
    Finset.univ.filter (fun i ↦ r i = ℓ), (u i - sampleMean u) * (v i - sampleMean v)) /
    ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ)
@[simp, grind =] lemma globalMeanGroupCov_apply (r : ι → R) (u v : ι → ℝ) (ℓ : R) :
    globalMeanGroupCov r u v ℓ = (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), (u i - sampleMean u) *
    (v i - sampleMean v)) / ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) := rfl
/-- Decomposition of `globalMeanGroupCov` on a nonempty group `ℓ` into `groupSampleCov` plus the
product of group-mean deviations from global means. -/
theorem globalMeanGroupCov_eq_groupSampleCov_add (r : ι → R) (u v : ι → ℝ) {ℓ : R} (hℓ : ∃ i : ι, r
    i = ℓ) : globalMeanGroupCov r u v ℓ = groupSampleCov r u v ℓ + (groupMean r u ℓ - sampleMean u)
    * (groupMean r v ℓ - sampleMean v) := by
  rw [globalMeanGroupCov_apply, groupSampleCov_eq_mul_sub r u v hℓ]
  have hpt (i : ι) : (u i - sampleMean u) * (v i - sampleMean v) =
      u i * v i - sampleMean u * v i - sampleMean v * u i + sampleMean u * sampleMean v := by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]; rw [add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, mul_div_assoc,
    mul_div_cancel_left₀ _ (card_filter_ne_zero hℓ)]; change _ - sampleMean u * groupMean r v ℓ -
    sampleMean v * groupMean r u ℓ + _ = _; ring
theorem gramMatrix_indicatorMatrix (r : ι → R) : gramMatrix (indicatorMatrix r) = diagonal fun ℓ ↦
    ((Finset.univ.filter fun i ↦ r i = ℓ).card : ℝ) := by
  ext ℓ₁ ℓ₂; by_cases h : ℓ₁ = ℓ₂
  · subst h; simp [gramMatrix_apply, indicatorMatrix_apply,
      show ∀ i, (if r i = ℓ₁ then (1 : ℝ) else 0) * (if r i = ℓ₁ then 1 else 0) =
        if r i = ℓ₁ then 1 else 0 from fun i ↦ by by_cases hi : r i = ℓ₁ <;> simp [hi]]
  · simp only [gramMatrix_apply, indicatorMatrix_apply, Matrix.diagonal_apply_ne _ h]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : r i = ℓ₁ <;> simp [hi, h]
/-- Single-row abundance-based constraint matrix $[\hat{\pi}_\ell]_{\ell \in R}$. -/
noncomputable def catAbcRow (r : ι → R) : Matrix Unit R ℝ := Matrix.of fun _ ℓ ↦ levelProp r ℓ
@[simp, grind =] lemma catAbcRow_apply (r : ι → R) (u : Unit) (ℓ : R) : catAbcRow r u ℓ = levelProp
    r ℓ := rfl
/-- Constraint matrix on `Unit ⊕ R` enforcing `catAbcRow r` on `R`. -/
noncomputable def catInterceptAbc (r : ι → R) : Matrix (Fin 0 ⊕ Unit) (Unit ⊕ R) ℝ := fromBlocks (0
    : Matrix (Fin 0) Unit ℝ) 0 0 (catAbcRow r)
private lemma sum_mul_residualMaker_ctsCatMatrix {κ : Type*} [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (Z : Matrix ι κ ℝ) (u v : ι → ℝ) (r : ι → R) (ℓ : R) : ∑ i : ι, u i *
    (residualMaker Z * ctsCatMatrix v r) i ℓ = ∑ i ∈ grp r ℓ, multipleOlsResidual Z u i * v i := by
  let col : ι → ℝ := fun i ↦ ctsCatMatrix v r i ℓ
  rw [congrArg (fun f : ι → ℝ ↦ ∑ i, u i * f i) (show (fun i ↦ (residualMaker Z *
    ctsCatMatrix v r) i ℓ) = residualMaker Z *ᵥ col from funext fun i ↦ by
      simp [Matrix.mul_apply, mulVec, dotProduct, col])]
  change u ⬝ᵥ (residualMaker Z *ᵥ col) = _; conv_lhs => rw [dotProduct_mulVec,
    ← residualMaker_transpose Z, vecMul_transpose, residualMaker_mulVec]
  simp only [dotProduct, col, ctsCatMatrix_apply, mul_ite, mul_zero, ← Finset.sum_filter, grp]
variable [Fintype R] {r : ι → R}
private lemma eq_zero_of_abc_const [Nonempty ι] {c : ℝ} {g : R → ℝ} (hg : ∀ ℓ, g ℓ = -c) (h : ∑ ℓ,
    levelProp r ℓ * g ℓ = 0) : c = 0 := by
  simp_rw [hg, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_levelProp r, one_mul,
    neg_eq_zero] at h; exact h
theorem isUnit_det_gramMatrix_indicatorMatrix (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) : IsUnit (gramMatrix
    (indicatorMatrix r)).det := by
  rw [gramMatrix_indicatorMatrix, det_diagonal, isUnit_iff_ne_zero]; exact
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ card_filter_ne_zero (hne ℓ)
private lemma multipleOlsEstimate_indicatorMatrix (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) (u : ι → ℝ) :
    multipleOlsEstimate (indicatorMatrix r) u = groupMean r u := by
  symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate (isUnit_det_gramMatrix_indicatorMatrix
    hne), isMinOn_olsObjective_iff_normalEq, gramMatrix_indicatorMatrix]; ext ℓ; rw
    [Matrix.mulVec_diagonal, groupMean_apply, mul_div_cancel₀ _ (card_filter_ne_zero (hne ℓ))]; simp
    [mulVec, dotProduct, indicatorMatrix_apply, Finset.sum_filter]
theorem olsHatMatrix_indicatorMatrix_mulVec (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) (u : ι → ℝ) (i : ι) :
    (olsHatMatrix (indicatorMatrix r) *ᵥ u) i = groupMean r u (r i) := by
  rw [olsHatMatrix_mulVec, multipleOlsEstimate_indicatorMatrix hne, indicatorMatrix_mulVec]
theorem residualMaker_indicatorMatrix_mulVec [DecidableEq ι] (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) (u :
    ι → ℝ) (i : ι) : (residualMaker (indicatorMatrix r) *ᵥ u) i = withinGroupDemean r u i := by
  rw [residualMaker_mulVec, multipleOlsResidual_apply, multipleOlsEstimate_indicatorMatrix hne,
    indicatorMatrix_mulVec, withinGroupDemean_apply]
theorem dotProduct_multipleOlsResidual_indicatorMatrix (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) (x : ι → ℝ)
    : x ⬝ᵥ multipleOlsResidual (indicatorMatrix r) x = ∑ i : ι, withinGroupDemean r x i ^ 2 := by
  classical
  rw [← residualMaker_mulVec, ← residualMaker_mul_self (isUnit_det_gramMatrix_indicatorMatrix hne),
    ← mulVec_mulVec, dotProduct_mulVec, ← residualMaker_transpose (indicatorMatrix r),
    vecMul_transpose, residualMaker_transpose]
  simp [dotProduct, residualMaker_indicatorMatrix_mulVec hne, sq]
theorem sum_mul_residualMaker_indicatorMatrix_ctsCatMatrix [DecidableEq ι] (hne : ∀ ℓ : R, ∃ i : ι,
    r i = ℓ) (u v : ι → ℝ) (ℓ : R) : ∑ i : ι, u i * (residualMaker (indicatorMatrix r) *
    ctsCatMatrix v r) i ℓ = (Fintype.card ι : ℝ) * levelProp r ℓ * groupSampleCov r u v ℓ := by
  obtain ⟨i₀, _⟩ := hne ℓ; have : Nonempty ι := ⟨i₀⟩
  rw [sum_mul_residualMaker_ctsCatMatrix, show (∑ i ∈ grp r ℓ,
    multipleOlsResidual (indicatorMatrix r) u i * v i) = ∑ i ∈ grp r ℓ, (u i - groupMean r u ℓ) *
      v i from Finset.sum_congr rfl fun i hi ↦ by
        rw [← residualMaker_mulVec, residualMaker_indicatorMatrix_mulVec hne,
          withinGroupDemean_apply, (Finset.mem_filter.mp hi).2],
    ← sum_filter_demean_mul, levelProp_apply, groupSampleCov_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    mul_div_cancel₀ _ (card_filter_ne_zero (hne ℓ))]
theorem catAbcRow_mulVec_eq_zero_iff (r : ι → R) (β : R → ℝ) : catAbcRow r *ᵥ β = 0 ↔
    ∑ ℓ : R, levelProp r ℓ * β ℓ = 0 := by simp [funext_iff, mulVec, dotProduct]
theorem catInterceptAbc_mulVec_eq_zero_iff (r : ι → R) (θ₀ : Unit ⊕ R → ℝ) : catInterceptAbc r *ᵥ θ₀
    = 0 ↔ ∑ ℓ : R, levelProp r ℓ * θ₀ (.inr ℓ) = 0 := by
  rw [catInterceptAbc, fromBlocks_zero_mulVec_eq_zero_iff, catAbcRow_mulVec_eq_zero_iff]; rfl
private lemma image_catInterceptDesign_ker_eq_range [Nonempty ι] (r : ι → R) : (catInterceptDesign
    r).mulVec '' {θ₀ | catInterceptAbc r *ᵥ θ₀ = 0} = Set.range (indicatorMatrix r).mulVec := by
  ext v; refine ⟨fun ⟨θ₀, _, h⟩ ↦ ⟨fun ℓ ↦ θ₀ (.inl ()) + θ₀ (.inr ℓ), h ▸ by ext i; simp⟩, ?_⟩
  rintro ⟨g, rfl⟩; let c : ℝ := ∑ ℓ : R, levelProp r ℓ * g ℓ
  refine ⟨Sum.elim (fun _ ↦ c) (fun ℓ ↦ g ℓ - c), ?_, by ext i; simp⟩
  rw [Set.mem_ofPred_eq, catInterceptAbc_mulVec_eq_zero_iff]; dsimp only [Sum.elim_inr]; simp_rw
    [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_levelProp r, one_mul]; exact sub_self c
theorem range_catInterceptDesign_nullspaceBasis_mulVec [Nonempty ι] (r : ι → R) : Set.range
    (catInterceptDesign r * nullspaceBasisMatrix (catInterceptAbc r)).mulVec = Set.range
    (indicatorMatrix r).mulVec := (range_mul_nullspaceBasis_mulVec (catInterceptDesign r)
    (isNullspaceBasis_nullspaceBasisMatrix (catInterceptAbc r))).trans
    (image_catInterceptDesign_ker_eq_range r)
theorem catInterceptDesign_isConstrainedIdentifiable [Nonempty R] (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ)
    : IsConstrainedIdentifiable (catInterceptDesign r) (catInterceptAbc r) := by
  have := nonempty_of_surj hne; intro θ₀ hX hA; rw [catInterceptAbc_mulVec_eq_zero_iff] at hA
  have hβ (ℓ : R) : θ₀ (.inr ℓ) = -θ₀ (.inl ()) := by
    obtain ⟨i, hi⟩ := hne ℓ; have h0 := congrFun hX i
    rw [catInterceptDesign_mulVec, hi, Pi.zero_apply] at h0; linarith
  have hα₀ := eq_zero_of_abc_const hβ hA; ext (⟨⟩ | ℓ) <;> simp [hα₀, hβ]
end IndicatorAndMoments
theorem isConstrainedIdentifiable_threeBlock_drop {ι κ_star M_star M₀ Θ₀ M₁ Θ₁ : Type*} [Fintype
    κ_star] [Fintype Θ₀] [Fintype Θ₁] {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ} {A₀ : Matrix
    M₀ Θ₀ ℝ} {X₁ : Matrix ι Θ₁ ℝ} {A₁ : Matrix M₁ Θ₁ ℝ} (hId : IsConstrainedIdentifiable (fromCols
    X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁))) :
    IsConstrainedIdentifiable (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀)
    := fun θ hX hA ↦ by
  have hA₀ : A₀ *ᵥ (θ ∘ Sum.inr) = 0 := funext fun m ↦ by
    simpa [fromBlocks_mulVec] using congrFun hA (.inr m)
  have h0 := hId (Sum.elim (θ ∘ Sum.inl) (Sum.elim (θ ∘ Sum.inr) 0))
    (by rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, mulVec_zero, add_zero,
      ← fromCols_mulVec, hX]) (by rw [fromBlocks_mulVec, fromBlocks_mulVec]; simp [hA₀])
  ext (j | j); exacts [congrFun h0 (.inl j), congrFun h0 (.inr (.inl j))]
private lemma matrix_unit_inv_apply (G : Matrix Unit Unit ℝ) : G⁻¹ () () = (G () ())⁻¹ := by
  by_cases h : G () () = 0; · rw [show G = 0 by ext ⟨⟩ ⟨⟩; exact h]; simp
  have hu : IsUnit G.det := by simpa [Matrix.det_unique, isUnit_iff_ne_zero] using h
  have hm : G * Matrix.of (fun _ _ ↦ (G () ())⁻¹) = 1 := by
    ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ h]
  rw [← mul_one G⁻¹, ← hm, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]; rfl
private lemma exists_eq_of_threeBlock_ctsCat {ι κ_star M_star M₀ Θ₀ R : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ_star] [Fintype Θ₀] [Fintype R] [DecidableEq R] {X_star : Matrix ι
    κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ} {A₀ : Matrix M₀ Θ₀ ℝ} {v : ι → ℝ} {r : ι → R} (hId :
    IsConstrainedIdentifiable (fromCols X_star (fromCols X₀ (ctsCatMatrix v r))) (fromBlocks (0 :
    Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 (catAbcRow r)))) (ℓ : R) : ∃ i : ι, r i = ℓ := by
  by_contra hno; simp only [not_exists] at hno; have hf := Finset.filter_eq_empty_iff.mpr fun i (_ :
    i ∈ Finset.univ) ↦ hno i
  let θ : κ_star ⊕ (Θ₀ ⊕ R) → ℝ := Sum.elim 0 (Sum.elim 0 fun ℓ' ↦ if ℓ' = ℓ then 1 else 0)
  have h0 : catAbcRow r *ᵥ (fun ℓ' ↦ if ℓ' = ℓ then (1 : ℝ) else 0) = 0 := by
    rw [catAbcRow_mulVec_eq_zero_iff]; simp [levelProp_apply, hf]
  simpa [θ] using congrFun (hId θ (by ext i; simp [θ, hno i])
    (by rw [fromBlocks_mulVec, fromBlocks_mulVec]; simp [θ, h0])) (.inr (.inr ℓ))
private lemma singleCol_ctsCat_partialOrthog {ι Θ₀ M₀ κ_Z R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Θ₀] [DecidableEq Θ₀] [Fintype κ_Z] [DecidableEq κ_Z] [Fintype R] [DecidableEq R] {X₀ :
    Matrix ι Θ₀ ℝ} {A₀ : Matrix M₀ Θ₀ ℝ} {Z : Matrix ι κ_Z ℝ} {v : ι → ℝ} {r : ι → R} (hX₀ :
    IsConstrainedIdentifiable X₀ A₀) (hZ : IsUnit (gramMatrix Z).det) (hrange : X₀.mulVec '' {θ₀ |
    A₀ *ᵥ θ₀ = 0} = Set.range Z.mulVec) {c : ℝ} (hcov : ∀ ℓ : R, ∑ i ∈ grp r ℓ, multipleOlsResidual
    Z v i * v i = c * levelProp r ℓ) : ∀ γ : R → ℝ, catAbcRow r *ᵥ γ = 0 →
    (Matrix.of fun i (_ : Unit) ↦ v i)ᵀ *ᵥ
      (residualMaker (X₀ * nullspaceBasisMatrix A₀) *ᵥ (ctsCatMatrix v r *ᵥ γ)) = 0 := by
  refine constrained_partialOrthog_of_range_eq_and_row_vecMul
    ((isConstrainedIdentifiable_iff_isUnit_det (isNullspaceBasis_nullspaceBasisMatrix A₀)).mp hX₀)
    hZ hrange fun _ ↦ ⟨fun _ ↦ c, funext fun ℓ ↦ ?_⟩
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [sum_mul_residualMaker_ctsCatMatrix, hcov ℓ]; simp [vecMul, dotProduct]
/-- Parameter coordinate type `Unit ⊕ (Unit ⊕ R)` for the main-only ANCOVA model. -/
abbrev AncovaMainCoord (R : Type*) := Unit ⊕ (Unit ⊕ R)
/-- Parameter coordinate type `Unit ⊕ ((Unit ⊕ R) ⊕ R)` for the cat-modified ANCOVA model. -/
abbrev AncovaCatModCoord (R : Type*) := Unit ⊕ ((Unit ⊕ R) ⊕ R)
section Ancova
variable {ι R : Type*} [DecidableEq R]
/-- Main-only ANCOVA design matrix `[x  1  Z]` on `AncovaMainCoord R`. -/
def ancovaMainDesign (x : ι → ℝ) (r : ι → R) : Matrix ι (AncovaMainCoord R) ℝ := fromCols (Matrix.of
    fun i _ ↦ x i) (catInterceptDesign r)
@[simp] theorem ancovaMainDesign_mulVec [Fintype R] (x : ι → ℝ) (r : ι → R) (θ : AncovaMainCoord R →
    ℝ) (i : ι) : (ancovaMainDesign x r *ᵥ θ) i = ancovaMainReg (θ (.inr (.inl ()))) (θ (.inl ()))
    (fun ℓ ↦ θ (.inr (.inr ℓ))) (x i) (r i) := by
  simp [ancovaMainDesign, catInterceptDesign, mulVec, dotProduct, ancovaMainReg_apply]; ring
/-- Empirical ABC constraint matrix for the main-only ANCOVA model. -/
noncomputable def ancovaMainAbc [Fintype ι] (r : ι → R) : Matrix (Fin 0 ⊕ (Fin 0 ⊕ Unit))
    (AncovaMainCoord R) ℝ := fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (catInterceptAbc r)
/-- Cat-modified ANCOVA design matrix `[x  1  Z  Z_x]` on `AncovaCatModCoord R`. -/
def ancovaCatModDesign [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (r : ι → R) : Matrix ι
    (AncovaCatModCoord R) ℝ := fromCols (Matrix.of fun i _ ↦ x i) (fromCols (catInterceptDesign r)
    (ctsCatMatrix x r))
@[simp] theorem ancovaCatModDesign_mulVec [Fintype ι] [DecidableEq ι] [Fintype R] (x : ι → ℝ) (r : ι
    → R) (θ : AncovaCatModCoord R → ℝ) (i : ι) : (ancovaCatModDesign x r *ᵥ θ) i = ancovaCatModReg
    (θ (.inr (.inl (.inl ())))) (θ (.inl ())) (fun ℓ ↦ θ (.inr (.inl (.inr ℓ)))) (fun ℓ ↦ θ (.inr
    (.inr ℓ))) (x i) (r i) := by
  simp [ancovaCatModDesign, catInterceptDesign, mulVec, dotProduct, ancovaCatModReg_apply]; ring
/-- Empirical ABC constraint matrix for the cat-modified ANCOVA model. -/
noncomputable def ancovaCatModAbc [Fintype ι] (r : ι → R) : Matrix (Fin 0 ⊕ ((Fin 0 ⊕ Unit) ⊕ Unit))
    (AncovaCatModCoord R) ℝ := fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (fromBlocks
    (catInterceptAbc r) 0 0 (catAbcRow r))
theorem ancovaCatModAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype R] (r : ι → R) (θ :
    AncovaCatModCoord R → ℝ) : ancovaCatModAbc r *ᵥ θ = 0 ↔ (∑ ℓ : R, levelProp r ℓ * θ (.inr (.inl
    (.inr ℓ))) = 0) ∧ ∑ ℓ : R, levelProp r ℓ * θ (.inr (.inr ℓ)) = 0 := by
  rw [ancovaCatModAbc, fromBlocks_zero_mulVec_eq_zero_iff, fromBlocks_diag_mulVec_eq_zero_iff,
    catInterceptAbc_mulVec_eq_zero_iff, catAbcRow_mulVec_eq_zero_iff]; rfl
variable [Fintype ι] {x : ι → ℝ} {r : ι → R}
private lemma exists_eq_of_groupSampleVar_pos {ℓ : R} (hvar : 0 < groupSampleVar r x ℓ) : ∃ i : ι, r
    i = ℓ := by
  by_contra hno; simp only [not_exists] at hno; simp [groupSampleVar_apply,
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno i] at hvar
private lemma eq_zero_of_affine_on_group {ℓ : R} (hvar : 0 < groupSampleVar r x ℓ) {a b : ℝ} (hzero
    : ∀ i : ι, r i = ℓ → a + b * x i = 0) : a = 0 ∧ b = 0 := by
  have hℓ := exists_eq_of_groupSampleVar_pos hvar
  have hmean : a + b * groupMean r x ℓ = 0 := by
    have hs := Finset.sum_eq_zero fun i (hi : i ∈ grp r ℓ) ↦ hzero i (Finset.mem_filter.mp hi).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    simpa [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (card_filter_ne_zero hℓ), groupMean_apply,
      grp] using congrArg (· / ((grp r ℓ).card : ℝ)) hs
  have hsq : b ^ 2 * groupSampleVar r x ℓ = 0 := by
    rw [groupSampleVar_apply, ← mul_div_assoc, div_eq_zero_iff]; left; rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hd : b * (x i - groupMean r x ℓ) = 0 := by linarith [hzero i (Finset.mem_filter.mp hi).2]
    rw [show b ^ 2 * (x i - groupMean r x ℓ) ^ 2 = (b * (x i - groupMean r x ℓ)) ^ 2 by ring,
      hd, zero_pow two_ne_zero]
  have hb : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hvar.ne')
  exact ⟨by linarith [hb ▸ hmean], hb⟩
variable [Fintype R]
theorem ancovaMain_covFactor_slope_eq [Nonempty R] (hne : ∀ ℓ : R, ∃ i : ι, r i = ℓ) (hId_M :
    IsConstrainedIdentifiable (ancovaMainDesign x r) (ancovaMainAbc r)) : constrainedOlsCovFactor
    (ancovaMainDesign x r) (ancovaMainAbc r) (Sum.inl ()) (Sum.inl ()) = (x ⬝ᵥ multipleOlsResidual
    (indicatorMatrix r) x)⁻¹ := by
  classical
  have := nonempty_of_surj hne
  have hM := residualMaker_eq_of_range_mulVec_eq ((isConstrainedIdentifiable_iff_isUnit_det
    (isNullspaceBasis_nullspaceBasisMatrix (catInterceptAbc r))).mp
    (catInterceptDesign_isConstrainedIdentifiable hne)) (isUnit_det_gramMatrix_indicatorMatrix hne)
    (range_catInterceptDesign_nullspaceBasis_mulVec r); have hblk := congrFun (congrFun
    (constrainedOlsCovFactor_twoBlock_unconstrained_toBlocks₁₁ hId_M) ()) (); simp only
    [Matrix.toBlocks₁₁, Matrix.of_apply] at hblk; rw [ancovaMainDesign, ancovaMainAbc, hblk, hM,
    matrix_unit_inv_apply, gramMatrix_residualMaker_mul (isUnit_det_gramMatrix_indicatorMatrix hne),
    ← residualMaker_mulVec]; rfl
variable [DecidableEq ι]
theorem exists_eq_of_ancovaCatMod_identifiable (hId : IsConstrainedIdentifiable (ancovaCatModDesign
    x r) (ancovaCatModAbc r)) (ℓ : R) : ∃ i : ι, r i = ℓ := exists_eq_of_threeBlock_ctsCat hId ℓ
theorem ancovaMain_identifiable_of_catMod (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) : IsConstrainedIdentifiable (ancovaMainDesign x r) (ancovaMainAbc r) :=
    isConstrainedIdentifiable_threeBlock_drop hId
theorem ancovaCatMod_isConstrainedIdentifiable [Nonempty R] (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar
    r x ℓ) : IsConstrainedIdentifiable (ancovaCatModDesign x r) (ancovaCatModAbc r) := by
  have := nonempty_of_surj fun ℓ ↦ exists_eq_of_groupSampleVar_pos (hvar_pos ℓ); intro θ hX hA;
    obtain ⟨hβ_abc, hγ_abc⟩ := (ancovaCatModAbc_mulVec_eq_zero_iff r θ).mp hA
  have hgrp (ℓ : R) : θ (.inr (.inl (.inl ()))) + θ (.inr (.inl (.inr ℓ))) = 0 ∧
      θ (.inl ()) + θ (.inr (.inr ℓ)) = 0 := eq_zero_of_affine_on_group (hvar_pos ℓ) fun i hi ↦ by
    have h0 := congrFun hX i
    rw [ancovaCatModDesign_mulVec, hi, ancovaCatModReg_apply, Pi.zero_apply] at h0; linarith
  have hβ (ℓ) : θ (.inr (.inl (.inr ℓ))) = -θ (.inr (.inl (.inl ()))) := eq_neg_of_add_eq_zero_right
    (hgrp ℓ).1; have hγ (ℓ) : θ (.inr (.inr ℓ)) = -θ (.inl ()) := eq_neg_of_add_eq_zero_right (hgrp
    ℓ).2; have hα₀ := eq_zero_of_abc_const hβ hβ_abc; have hα₁ := eq_zero_of_abc_const hγ hγ_abc;
    ext (⟨⟩ | ((⟨⟩ | ℓ) | ℓ)) <;> simp [hα₁, hα₀, hβ, hγ]
private lemma ancova_partialOrthog [Nonempty R] (hId : IsConstrainedIdentifiable (ancovaCatModDesign
    x r) (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂) :
    ∀ γ : R → ℝ, catAbcRow r *ᵥ γ = 0 → (Matrix.of fun i (_ : Unit) ↦ x i)ᵀ *ᵥ (residualMaker
    (catInterceptDesign r * nullspaceBasisMatrix (catInterceptAbc r)) *ᵥ (ctsCatMatrix x r *ᵥ γ)) =
    0 := by
  have hne := exists_eq_of_ancovaCatMod_identifiable hId; obtain ⟨ℓ₀⟩ := ‹Nonempty R›; have :=
    nonempty_of_surj hne; refine singleCol_ctsCat_partialOrthog
    (catInterceptDesign_isConstrainedIdentifiable hne) (isUnit_det_gramMatrix_indicatorMatrix hne)
    (image_catInterceptDesign_ker_eq_range r) (c := (Fintype.card ι : ℝ) * groupSampleVar r x ℓ₀)
    fun ℓ ↦ ?_; rw [← sum_mul_residualMaker_ctsCatMatrix,
    sum_mul_residualMaker_indicatorMatrix_ctsCatMatrix hne, groupSampleCov_self, heqv ℓ ℓ₀]; ring
/-- ANCOVA OLS main-slope invariance under abundance-based constraints and equal within-group
predictor variances. -/
theorem thm_cts_slope_invariant [Nonempty R] (hId : IsConstrainedIdentifiable (ancovaCatModDesign x
    r) (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂) (y :
    ι → ℝ) : constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (Sum.inl ()) =
    constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainAbc r) y (Sum.inl ()) := congrFun
    (constrainedOlsEstimate_threeBlock_partialOrthog_inl hId (ancova_partialOrthog hId heqv) y) ()
/-- ANCOVA main-slope variance-factor invariance under abundance-based constraints and equal
within-group predictor variances. -/
theorem ancova_abc_covFactor_slope_eq [Nonempty R] (hId : IsConstrainedIdentifiable
    (ancovaCatModDesign x r) (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ =
    groupSampleVar r x ℓ₂) : constrainedOlsCovFactor (ancovaCatModDesign x r) (ancovaCatModAbc r)
    (Sum.inl ()) (Sum.inl ()) = constrainedOlsCovFactor (ancovaMainDesign x r) (ancovaMainAbc r)
    (Sum.inl ()) (Sum.inl ()) := congrFun (congrFun
    (constrainedOlsCovFactor_threeBlock_partialOrthog_toBlocks₁₁ hId (ancova_partialOrthog hId
    heqv)) ()) ()
/-- Closed-form inverse residualized dot-product formula for the cat-modified ANCOVA slope variance
factor under equal within-group variances. -/
theorem ancovaCatMod_covFactor_slope_eq_inv_dotProduct [Nonempty R] (hId : IsConstrainedIdentifiable
    (ancovaCatModDesign x r) (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ =
    groupSampleVar r x ℓ₂) : constrainedOlsCovFactor (ancovaCatModDesign x r) (ancovaCatModAbc r)
    (Sum.inl ()) (Sum.inl ()) = (x ⬝ᵥ multipleOlsResidual (indicatorMatrix r) x)⁻¹ :=
    (ancova_abc_covFactor_slope_eq hId heqv).trans (ancovaMain_covFactor_slope_eq
    (exists_eq_of_ancovaCatMod_identifiable hId) (ancovaMain_identifiable_of_catMod hId))
end Ancova
/-- Constrained identifiability of the main-only ANCOVA model under positive within-group predictor
variances. -/
theorem ancovaMain_isConstrainedIdentifiable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
    [Nonempty R] {x : ι → ℝ} {r : ι → R} (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) :
    IsConstrainedIdentifiable (ancovaMainDesign x r) (ancovaMainAbc r) := by
  classical
  exact ancovaMain_identifiable_of_catMod (ancovaCatMod_isConstrainedIdentifiable hvar_pos)
/-- Parameter coordinate type `J ⊕ (Unit ⊕ R)` for the multivariable main-only model ($K = 1$). -/
abbrev MultivarMainCoord (J R : Type*) := J ⊕ (Unit ⊕ R)
/-- Parameter coordinate type `J ⊕ ((Unit ⊕ R) ⊕ (J × R))` for the full cat-modified model. -/
abbrev MultivarFullCoord (J R : Type*) := J ⊕ ((Unit ⊕ R) ⊕ (J × R))
section MultivarFull
variable {ι J R : Type*} [DecidableEq R]
/-- Multivariable main-only design matrix `[X  1  Z]` on `MultivarMainCoord J R`. -/
def multivarMainDesign (X : Matrix ι J ℝ) (r : ι → R) : Matrix ι (MultivarMainCoord J R) ℝ :=
    fromCols X (catInterceptDesign r)
@[simp] theorem multivarMainDesign_mulVec [Fintype J] [Fintype R] (X : Matrix ι J ℝ) (r : ι → R) (θ
    : MultivarMainCoord J R → ℝ) (i : ι) : (multivarMainDesign X r *ᵥ θ) i = θ (.inr (.inl ())) + (∑
    j : J, X i j * θ (.inl j)) + θ (.inr (.inr (r i))) := by
  simp [multivarMainDesign, catInterceptDesign, mulVec, dotProduct]; ring
/-- Empirical ABC constraint matrix for the multivariable main-only model. -/
noncomputable def multivarMainAbc [Fintype ι] (r : ι → R) : Matrix (Fin 0 ⊕ (Fin 0 ⊕ Unit))
    (MultivarMainCoord J R) ℝ := fromBlocks (0 : Matrix (Fin 0) J ℝ) 0 0 (catInterceptAbc r)
theorem multivarMainAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype J] [Fintype R] (r : ι → R) (θ :
    MultivarMainCoord J R → ℝ) : multivarMainAbc r *ᵥ θ = 0 ↔ ∑ ℓ : R, levelProp r ℓ * θ (.inr (.inr
    ℓ)) = 0 := by
  rw [multivarMainAbc, fromBlocks_zero_mulVec_eq_zero_iff, catInterceptAbc_mulVec_eq_zero_iff]; rfl
/-- Multivariable continuous-by-categorical interaction block $[Z_{X_1} \dots Z_{X_p}]$. -/
def multivarCtsCatMatrix [Fintype ι] [DecidableEq ι] (X : Matrix ι J ℝ) (r : ι → R) : Matrix ι (J ×
    R) ℝ := Matrix.of fun i p ↦ ctsCatMatrix (fun i' ↦ X i' p.1) r i p.2
@[simp] lemma multivarCtsCatMatrix_apply [Fintype ι] [DecidableEq ι] (X : Matrix ι J ℝ) (r : ι → R)
    (i : ι) (p : J × R) : multivarCtsCatMatrix X r i p = if r i = p.2 then X i p.1 else 0 := by
  simp [multivarCtsCatMatrix]
/-- Empirical ABC constraint matrix on `J × R`. -/
noncomputable def multivarCtsIntAbc [Fintype ι] [DecidableEq J] (r : ι → R) : Matrix J (J × R) ℝ :=
    Matrix.of fun j p ↦ if p.1 = j then levelProp r p.2 else 0
/-- Multivariable full cat-modified design matrix `[X  1  Z  Z_X]` on `MultivarFullCoord J R`. -/
def multivarFullDesign [Fintype ι] [DecidableEq ι] (X : Matrix ι J ℝ) (r : ι → R) : Matrix ι
    (MultivarFullCoord J R) ℝ := fromCols X (fromCols (catInterceptDesign r) (multivarCtsCatMatrix X
    r))
@[simp] theorem multivarFullDesign_mulVec [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype R] (X :
    Matrix ι J ℝ) (r : ι → R) (θ : MultivarFullCoord J R → ℝ) (i : ι) : (multivarFullDesign X r *ᵥ
    θ) i = θ (.inr (.inl (.inl ()))) + (∑ j : J, X i j * θ (.inl j)) + θ (.inr (.inl (.inr (r i))))
    + ∑ j : J, X i j * θ (.inr (.inr (j, r i))) := by
  simp [multivarFullDesign, catInterceptDesign, mulVec, dotProduct, Fintype.sum_prod_type]; ring
/-- Empirical ABC constraint matrix for the multivariable full cat-modified model. -/
noncomputable def multivarFullAbc [Fintype ι] [DecidableEq J] (r : ι → R) : Matrix (Fin 0 ⊕ ((Fin 0
    ⊕ Unit) ⊕ J)) (MultivarFullCoord J R) ℝ := fromBlocks (0 : Matrix (Fin 0) J ℝ) 0 0 (fromBlocks
    (catInterceptAbc r) 0 0 (multivarCtsIntAbc r))
theorem multivarFullAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype J] [DecidableEq J] [Fintype R] (r :
    ι → R) (θ : MultivarFullCoord J R → ℝ) : multivarFullAbc r *ᵥ θ = 0 ↔ (∑ ℓ, levelProp r ℓ *
    θ (.inr (.inl (.inr ℓ))) = 0) ∧ ∀ j, ∑ ℓ, levelProp r ℓ * θ (.inr (.inr (j, ℓ))) = 0 := by
  rw [multivarFullAbc, fromBlocks_zero_mulVec_eq_zero_iff, fromBlocks_diag_mulVec_eq_zero_iff,
    catInterceptAbc_mulVec_eq_zero_iff]
  exact and_congr_right' (by
    rw [funext_iff]; exact forall_congr' fun j ↦ by
      simp [multivarCtsIntAbc, mulVec, dotProduct, Fintype.sum_prod_type])
variable [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype R] {X : Matrix ι J ℝ}
  {r : ι → R}
theorem multivarMain_identifiable_of_full (hId : IsConstrainedIdentifiable (multivarFullDesign X r)
    (multivarFullAbc r)) : IsConstrainedIdentifiable (multivarMainDesign X r) (multivarMainAbc r) :=
    isConstrainedIdentifiable_threeBlock_drop hId
theorem exists_eq_of_multivarFull_identifiable [Nonempty J] (hId : IsConstrainedIdentifiable
    (multivarFullDesign X r) (multivarFullAbc r)) (ℓ : R) : ∃ i : ι, r i = ℓ := by
  obtain ⟨j₀⟩ := ‹Nonempty J›; by_contra hno; simp only [not_exists] at hno; have hfilt :=
    Finset.filter_eq_empty_iff.mpr fun i (_ : i ∈ Finset.univ) ↦ hno i
  let θ : MultivarFullCoord J R → ℝ := Sum.elim 0 (Sum.elim 0 fun p ↦ if p = (j₀, ℓ) then 1 else 0)
  have hX : multivarFullDesign X r *ᵥ θ = 0 := funext fun i ↦ by
    simp [θ, show ∀ j : J, (j, r i) ≠ (j₀, ℓ) from fun j hp ↦ hno i (Prod.ext_iff.mp hp).2]
  have hA : multivarFullAbc r *ᵥ θ = 0 := (multivarFullAbc_mulVec_eq_zero_iff r θ).mpr
    ⟨by simp [θ], fun j ↦ Finset.sum_eq_zero fun ℓ' _ ↦ by
      by_cases hj : j = j₀ <;> by_cases hℓ : ℓ' = ℓ <;> simp [θ, hj, hℓ, levelProp_apply, hfilt]⟩
  simpa [θ] using congrFun (hId θ hX hA) (.inr (.inr (j₀, ℓ)))
private lemma multivarFull_partialOrthog [Nonempty J] [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarFullDesign X r) (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov
    r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) : ∀
    γ : J × R → ℝ, multivarCtsIntAbc r *ᵥ γ = 0 → Xᵀ *ᵥ (residualMaker (catInterceptDesign r *
    nullspaceBasisMatrix (catInterceptAbc r)) *ᵥ (multivarCtsCatMatrix X r *ᵥ γ)) = 0 := by
  have hne := exists_eq_of_multivarFull_identifiable hId; obtain ⟨ℓ₀⟩ := ‹Nonempty R›; have :=
    nonempty_of_surj hne; refine constrained_partialOrthog_of_range_eq_and_row_vecMul
    ((isConstrainedIdentifiable_iff_isUnit_det (isNullspaceBasis_nullspaceBasisMatrix
    (catInterceptAbc r))).mp (catInterceptDesign_isConstrainedIdentifiable hne))
    (isUnit_det_gramMatrix_indicatorMatrix hne) (image_catInterceptDesign_ker_eq_range r) fun h ↦
    ⟨fun j ↦ (Fintype.card ι : ℝ) * groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₀, funext fun
    ⟨j, ℓ⟩ ↦ ?_⟩; have hcross := sum_mul_residualMaker_indicatorMatrix_ctsCatMatrix hne (fun i ↦ X i
    h) (fun i ↦ X i j) ℓ; rw [groupSampleCov_comm, heqcov ℓ ℓ₀ j h, mul_right_comm] at hcross
  rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, show ∀ i, (residualMaker
    (indicatorMatrix r) * multivarCtsCatMatrix X r) i (j, ℓ) = (residualMaker (indicatorMatrix r) *
    ctsCatMatrix (fun i' ↦ X i' j) r) i ℓ from fun i ↦ by simp [Matrix.mul_apply]]; rw [hcross]
  simp [vecMul, dotProduct, multivarCtsIntAbc]
/-- Multivariable OLS main-slope invariance under abundance-based constraints and equal within-group
sample covariances across groups. -/
theorem thm_int_full_slopes_invariant [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarFullDesign X r) (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov
    r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) (y :
    ι → ℝ) : constrainedOlsEstimate (multivarFullDesign X r) (multivarFullAbc r) y ∘ Sum.inl =
    constrainedOlsEstimate (multivarMainDesign X r) (multivarMainAbc r) y ∘ Sum.inl := by
  by_cases hJ : Nonempty J
  · exact constrainedOlsEstimate_threeBlock_partialOrthog_inl hId
      (multivarFull_partialOrthog hId heqcov) y
  · exact funext fun j ↦ (hJ ⟨j⟩).elim
/-- Multivariable main-slope covariance-factor block invariance under abundance-based constraints
and equal within-group sample covariances. -/
theorem multivar_full_abc_covFactor_slopes_eq [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarFullDesign X r) (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov
    r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) :
    (constrainedOlsCovFactor (multivarFullDesign X r) (multivarFullAbc r)).toBlocks₁₁ =
    (constrainedOlsCovFactor (multivarMainDesign X r) (multivarMainAbc r)).toBlocks₁₁ := by
  by_cases hJ : Nonempty J
  · exact constrainedOlsCovFactor_threeBlock_partialOrthog_toBlocks₁₁ hId
      (multivarFull_partialOrthog hId heqcov)
  · exact Matrix.ext fun j _ ↦ (hJ ⟨j⟩).elim
end MultivarFull
/-- Six-observation full-rank two-group counterexample showing that equality across groups of
`globalMeanGroupCov` (centered around global rather than within-group sample means) does not imply
OLS main-slope invariance between the cat-modified and main-only models under ABCs. -/
theorem globalMeanGroupCov_not_invariant_counterexample :
    let r : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 1]
    let X : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![1, 3, -3, -3, 1, 1] : Fin 6 → ℝ) i
    let y : Fin 6 → ℝ := ![0, 2, 0, 0, 0, 0]
    sampleMean (fun i ↦ X i 0) = 0 ∧ 0 < groupSampleVar r (fun i ↦ X i 0) 0 ∧
      0 < groupSampleVar r (fun i ↦ X i 0) 1 ∧ IsConstrainedIdentifiable (multivarFullDesign X r)
        (multivarFullAbc r) ∧ IsConstrainedIdentifiable (multivarMainDesign X r) (multivarMainAbc r)
      ∧ (∀ (ℓ₁ ℓ₂ : Fin 2) (j h : Fin 1), globalMeanGroupCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ =
        globalMeanGroupCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) ∧ constrainedOlsEstimate
        (multivarFullDesign X r) (multivarFullAbc r) y (Sum.inl 0) ≠ constrainedOlsEstimate
        (multivarMainDesign X r) (multivarMainAbc r) y (Sum.inl 0) := by
  intro r X y; have hf : Finset.univ.filter (fun i ↦ r i = 0) = {0, 1} ∧
      Finset.univ.filter (fun i ↦ r i = 1) = {2, 3, 4, 5} := by decide
  have hmean : sampleMean (fun i ↦ X i 0) = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_six]; norm_num [X]
  have hpi : levelProp r 0 = 1 / 3 ∧ levelProp r 1 = 2 / 3 := by
    simp only [levelProp_apply, hf.1, hf.2]; norm_num
  have hId_full : IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r) := by
    intro θ hXθ hAθ; obtain ⟨hβ, hγ⟩ := (multivarFullAbc_mulVec_eq_zero_iff r θ).mp hAθ
    have hγ0 := hγ 0; rw [Fin.sum_univ_two, hpi.1, hpi.2] at hβ hγ0; have r0 := congrFun hXθ 0
    have r1 := congrFun hXθ 1; have r2 := congrFun hXθ 2; have r4 := congrFun hXθ 4
    simp only [multivarFullDesign_mulVec, Fintype.sum_unique, Fin.default_eq_zero, X, r,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply] at r0 r1 r2 r4
    ext k; simp only [Pi.zero_apply]; rcases k with j | ((⟨⟩ | ℓ) | ⟨j, ℓ⟩)
    · rw [Subsingleton.elim j 0]; linarith
    · linarith
    · fin_cases ℓ <;> (simp only [Fin.zero_eta, Fin.mk_one]; linarith)
    · rw [Subsingleton.elim j 0]; fin_cases ℓ <;> (simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  have hId_main := multivarMain_identifiable_of_full hId_full
  have hg (ℓ : Fin 2) : globalMeanGroupCov r (fun i ↦ X i 0) (fun i ↦ X i 0) ℓ = 5 := by
    fin_cases ℓ <;> simp only [Fin.zero_eta, Fin.mk_one, globalMeanGroupCov_apply, hmean, hf.1,
      hf.2] <;> norm_num [X]
  let θ_full : MultivarFullCoord (Fin 1) (Fin 2) → ℝ := Sum.elim (fun _ ↦ 1 / 3)
    (Sum.elim (Sum.elim (fun _ ↦ -(1 / 3)) ![-2 / 3, 1 / 3]) fun p ↦ ![2 / 3, -(1 / 3)] p.2)
  have hnorm_full : gramMatrix (multivarFullDesign X r) *ᵥ θ_full =
      (multivarFullDesign X r)ᵀ *ᵥ y := by rw [gramMatrix_def, ← mulVec_mulVec,
    show multivarFullDesign X r *ᵥ θ_full = y by
      ext i; fin_cases i <;> simp [multivarFullDesign_mulVec, θ_full, X, y, r] <;> norm_num]
  have hfull_eq : θ_full = constrainedOlsEstimate (multivarFullDesign X r) (multivarFullAbc r) y :=
    (isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId_full y θ_full).mp ⟨by
      rw [multivarFullAbc_mulVec_eq_zero_iff]; refine ⟨?_, fun _ ↦ ?_⟩ <;>
        rw [Fin.sum_univ_two, hpi.1, hpi.2] <;> norm_num [θ_full],
      fun ϑ _ ↦ (isMinOn_olsObjective_iff_normalEq _ y θ_full).mpr hnorm_full (Set.mem_univ ϑ)⟩
  let θ_main : MultivarMainCoord (Fin 1) (Fin 2) → ℝ :=
    Sum.elim (fun _ ↦ 1 / 9) (Sum.elim (fun _ ↦ 1 / 3) ![4 / 9, -(2 / 9)])
  have hnorm_main : gramMatrix (multivarMainDesign X r) *ᵥ θ_main =
      (multivarMainDesign X r)ᵀ *ᵥ y := by
    rw [gramMatrix_def, ← mulVec_mulVec, show multivarMainDesign X r *ᵥ θ_main =
      ![8 / 9, 10 / 9, -(2 / 9), -(2 / 9), 2 / 9, 2 / 9] by
      ext i; fin_cases i <;> simp [multivarMainDesign_mulVec, θ_main, X, r] <;> norm_num]
    ext (j | (⟨⟩ | ℓ))
    · fin_cases j; norm_num [mulVec, dotProduct, Fin.sum_univ_six, multivarMainDesign, X, y]
    · norm_num [mulVec, dotProduct, Fin.sum_univ_six, multivarMainDesign, catInterceptDesign, y]
    · fin_cases ℓ <;> norm_num [mulVec, dotProduct, Fin.sum_univ_six, multivarMainDesign,
        catInterceptDesign, indicatorMatrix, r, y]
  have hmain_eq : θ_main = constrainedOlsEstimate (multivarMainDesign X r) (multivarMainAbc r) y :=
    (isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId_main y θ_main).mp ⟨by
      rw [multivarMainAbc_mulVec_eq_zero_iff, Fin.sum_univ_two, hpi.1, hpi.2]; norm_num [θ_main],
      fun ϑ _ ↦ (isMinOn_olsObjective_iff_normalEq _ y θ_main).mpr hnorm_main (Set.mem_univ ϑ)⟩
  refine ⟨hmean, by simp only [groupSampleVar_apply, groupMean_apply, hf.1]; norm_num [X],
    by simp only [groupSampleVar_apply, groupMean_apply, hf.2]; norm_num [X], hId_full, hId_main,
    fun ℓ₁ ℓ₂ j h ↦ by rw [Subsingleton.elim j 0, Subsingleton.elim h 0, hg ℓ₁, hg ℓ₂], ?_⟩
  rw [← hfull_eq, ← hmain_eq]; norm_num [θ_full, θ_main]
/-- Parameter coordinate type for the local cat-modified multivariable model at `j₀ : J`. -/
abbrev MultivarLocalCoord (J : Type*) (j₀ : J) (R : Type*) := Unit ⊕ (({j : J // j ≠ j₀} ⊕ (Unit ⊕
    R)) ⊕ R)
section MultivarLocal
variable {ι J R : Type*} [DecidableEq R]
/-- Auxiliary design `[X_{-j₀}  Z]` for regressing $x_{j_0}$ on remaining covariates and `Z`. -/
def auxCovariateDesign (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) : Matrix ι ({j : J // j ≠ j₀} ⊕ R) ℝ
    := fromCols (Matrix.of fun i (j : {j : J // j ≠ j₀}) ↦ X i j.1) (indicatorMatrix r)
/-- Nuisance design `[X_{-j₀}  1  Z]` on `{j : J // j ≠ j₀} ⊕ (Unit ⊕ R)`. -/
def auxInterceptDesign (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) : Matrix ι ({j : J // j ≠ j₀} ⊕ (Unit
    ⊕ R)) ℝ := fromCols (Matrix.of fun i (j : {j : J // j ≠ j₀}) ↦ X i j.1) (catInterceptDesign r)
/-- Empirical ABC constraint matrix on `{j : J // j ≠ j₀} ⊕ (Unit ⊕ R)`. -/
noncomputable def auxInterceptAbc [Fintype ι] (j₀ : J) (r : ι → R) : Matrix (Fin 0 ⊕ (Fin 0 ⊕ Unit))
    ({j : J // j ≠ j₀} ⊕ (Unit ⊕ R)) ℝ := fromBlocks (0 : Matrix (Fin 0) {j : J // j ≠ j₀} ℝ) 0 0
    (catInterceptAbc r)
/-- Local cat-modified design matrix `[x_{j₀}  X_{-j₀}  1  Z  Z_{x_{j₀}}]`. -/
def multivarLocalDesign [Fintype ι] [DecidableEq ι] (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) : Matrix
    ι (MultivarLocalCoord J j₀ R) ℝ := fromCols (Matrix.of fun i _ ↦ X i j₀) (fromCols
    (auxInterceptDesign X j₀ r) (ctsCatMatrix (fun i ↦ X i j₀) r))
/-- Empirical ABC constraint matrix for `multivarLocalDesign X j₀ r`. -/
noncomputable def multivarLocalAbc [Fintype ι] (j₀ : J) (r : ι → R) : Matrix (Fin 0 ⊕ ((Fin 0 ⊕ (Fin
    0 ⊕ Unit)) ⊕ Unit)) (MultivarLocalCoord J j₀ R) ℝ := fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0
    (fromBlocks (auxInterceptAbc j₀ r) 0 0 (catAbcRow r))
variable [DecidableEq J]
/-- Coordinate bijection between the reduced local space and `MultivarMainCoord J R`. -/
def multivarLocalRedEquiv (j₀ : J) :
    (Unit ⊕ ({j : J // j ≠ j₀} ⊕ (Unit ⊕ R))) ≃ MultivarMainCoord J R where
  toFun | .inl () => .inl j₀ | .inr (.inl j) => .inl j.1 | .inr (.inr c) => .inr c
  invFun | .inl j => if h : j = j₀ then .inl () else .inr (.inl ⟨j, h⟩) | .inr c => .inr (.inr c)
  left_inv | .inl () => by simp | .inr (.inl ⟨j, hj⟩) => by simp [hj] | .inr (.inr _) => rfl
  right_inv | .inl j => by by_cases h : j = j₀ <;> simp [h] | .inr _ => rfl
variable [Fintype ι] [Fintype J] [Fintype R]
/-- Fitted vector $\hat{x}_{j_0} = H(X_{-j_0}, Z) x_{j_0}$ from the auxiliary regression. -/
noncomputable def auxFitted (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) : ι → ℝ := olsHatMatrix
    (auxCovariateDesign X j₀ r) *ᵥ fun i ↦ X i j₀
@[simp, grind =] lemma auxFitted_apply (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) (i : ι) : auxFitted X
    j₀ r i = (olsHatMatrix (auxCovariateDesign X j₀ r) *ᵥ fun i' ↦ X i' j₀) i := rfl
/-- Residual vector $\hat{e}_{j_0}$ from regressing $x_{j_0}$ on `auxCovariateDesign X j₀ r`. -/
noncomputable def auxResidual (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) : ι → ℝ := multipleOlsResidual
    (auxCovariateDesign X j₀ r) fun i ↦ X i j₀
@[simp, grind =] lemma auxResidual_apply (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) (i : ι) :
    auxResidual X j₀ r i = multipleOlsResidual (auxCovariateDesign X j₀ r) (fun k ↦ X k j₀) i := rfl
variable {X : Matrix ι J ℝ} {j₀ : J} {r : ι → R}
theorem sum_auxResidual_filter_eq_zero (hAux : IsUnit (gramMatrix (auxCovariateDesign X j₀ r)).det)
    (ℓ : R) : ∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), auxResidual X j₀ r i = 0 := by
  simpa [auxCovariateDesign, auxResidual_apply, mulVec, dotProduct, ← Finset.sum_filter] using
    congrFun (transpose_mulVec_multipleOlsResidual hAux (fun i ↦ X i j₀)) (.inr ℓ)
theorem groupMean_auxResidual_eq_zero (hAux : IsUnit (gramMatrix (auxCovariateDesign X j₀ r)).det)
    (ℓ : R) : groupMean r (auxResidual X j₀ r) ℓ = 0 := by
  rw [groupMean_apply, sum_auxResidual_filter_eq_zero hAux, zero_div]
theorem sampleMean_auxResidual_eq_zero (hAux : IsUnit (gramMatrix (auxCovariateDesign X j₀ r)).det)
    : sampleMean (auxResidual X j₀ r) = 0 := by
  rw [sampleMean_apply, ← Finset.sum_fiberwise_of_maps_to (g := r) fun _ _ ↦ Finset.mem_univ _]
  simp only [sum_auxResidual_filter_eq_zero hAux, Finset.sum_const_zero, zero_div]
private lemma sum_filter_sub_mul_auxResidual (hAux : IsUnit (gramMatrix (auxCovariateDesign X j₀
    r)).det) (c : ℝ) (ℓ : R) : (∑ i ∈ grp r ℓ, (X i j₀ - c) * auxResidual X j₀ r i) = ∑ i ∈ grp r ℓ,
    X i j₀ * auxResidual X j₀ r i := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, grp, sum_auxResidual_filter_eq_zero
    hAux, mul_zero, sub_zero]
theorem groupSampleCov_auxResidual_eq_globalMeanGroupCov (hAux : IsUnit (gramMatrix
    (auxCovariateDesign X j₀ r)).det) (ℓ : R) : groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀
    r) ℓ = globalMeanGroupCov r (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ := by
  rw [groupSampleCov_apply, globalMeanGroupCov_apply, groupMean_auxResidual_eq_zero hAux,
    sampleMean_auxResidual_eq_zero hAux]; simp only [sub_zero]; change (∑ i ∈ grp r ℓ, _) / _ = (∑ i
    ∈ grp r ℓ, _) / _; rw [sum_filter_sub_mul_auxResidual hAux, sum_filter_sub_mul_auxResidual hAux]
theorem groupSampleCov_auxResidual_eq_var_sub_cov (hAux : IsUnit (gramMatrix (auxCovariateDesign X
    j₀ r)).det) {ℓ : R} (hℓ : ∃ i : ι, r i = ℓ) : groupSampleCov r (fun i ↦ X i j₀) (auxResidual X
    j₀ r) ℓ = (∑ i ∈ Finset.univ.filter (fun i ↦ r i = ℓ), (X i j₀ ^ 2 - X i j₀ * auxFitted X j₀ r
    i)) / ((Finset.univ.filter (fun i ↦ r i = ℓ)).card : ℝ) ∧ groupSampleCov r (fun i ↦ X i j₀)
    (auxResidual X j₀ r) ℓ = groupSampleVar r (fun i ↦ X i j₀) ℓ - groupSampleCov r (auxFitted X j₀
    r) (fun i ↦ X i j₀) ℓ := by
  have hsum : groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ =
      (∑ i ∈ grp r ℓ, (X i j₀ ^ 2 - X i j₀ * auxFitted X j₀ r i)) / ((grp r ℓ).card : ℝ) := by
    rw [groupSampleCov_apply, groupMean_auxResidual_eq_zero hAux]; simp only [sub_zero]
    change (∑ i ∈ grp r ℓ, _) / _ = _; rw [sum_filter_sub_mul_auxResidual hAux]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ by
      rw [auxResidual_apply, multipleOlsResidual_apply, auxFitted_apply, olsHatMatrix_mulVec]; ring)
  have h0 := sum_auxResidual_filter_eq_zero hAux ℓ; simp_rw [auxResidual_apply,
    multipleOlsResidual_apply, ← olsHatMatrix_mulVec, ← auxFitted_apply, Finset.sum_sub_distrib,
    sub_eq_zero] at h0
  refine ⟨hsum, ?_⟩; have hmf : groupMean r (auxFitted X j₀ r) ℓ = groupMean r (fun i ↦ X i j₀) ℓ :=
    by rw [groupMean_apply, groupMean_apply, h0]
  rw [hsum, groupSampleVar_eq_sq_sub r _ hℓ, groupSampleCov_eq_mul_sub r _ _ hℓ, hmf, sq,
    sub_sub_sub_cancel_right, ← sub_div, ← Finset.sum_sub_distrib]; congr 2; ext i; ring
private lemma multivarLocalRed_ols (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) :
    let X₁ := fromCols (Matrix.of fun i _ ↦ X i j₀) (auxInterceptDesign X j₀ r)
    let A₁ := fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (auxInterceptAbc j₀ r)
    (IsConstrainedIdentifiable X₁ A₁ ↔ IsConstrainedIdentifiable (multivarMainDesign X r)
      (multivarMainAbc r)) ∧ (IsConstrainedIdentifiable X₁ A₁ →
      (∀ y, constrainedOlsEstimate X₁ A₁ y (.inl ()) =
        constrainedOlsEstimate (multivarMainDesign X r) (multivarMainAbc r) y (.inl j₀)) ∧
      constrainedOlsCovFactor X₁ A₁ (.inl ()) (.inl ()) = constrainedOlsCovFactor
        (multivarMainDesign X r) (multivarMainAbc r) (.inl j₀) (.inl j₀)) := by
  classical
  intro X₁ A₁; let e := multivarLocalRedEquiv (R := R) j₀
  let X₂ := multivarMainDesign X r; let A₂ := multivarMainAbc (J := J) r
  have hfit (θ) : X₂ *ᵥ θ = X₁ *ᵥ (θ ∘ e) := funext fun i ↦ by
    rw [mulVec, mulVec, dotProduct, dotProduct, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun
      k _ ↦ by rcases k with ⟨⟩ | ⟨_, _⟩ | _ <;> rfl
  have hker (θ) : A₁ *ᵥ (θ ∘ e) = 0 ↔ A₂ *ᵥ θ = 0 := by
    simp only [A₁, A₂, auxInterceptAbc, multivarMainAbc, fromBlocks_zero_mulVec_eq_zero_iff]; rfl
  have hcs (θ₁ : _ → ℝ) : (θ₁ ∘ e.symm) ∘ e = θ₁ := funext fun k ↦
    congrArg θ₁ (e.symm_apply_apply k)
  have hId_iff : IsConstrainedIdentifiable X₁ A₁ ↔ IsConstrainedIdentifiable X₂ A₂ :=
    ⟨fun h₁ θ hX hA ↦ funext fun k ↦ (congrArg θ (e.apply_symm_apply k)).symm.trans
      (congrFun (h₁ (θ ∘ e) (hfit θ ▸ hX) ((hker θ).mpr hA)) (e.symm k)),
     fun h₂ θ₁ hX hA ↦ funext fun k ↦ (congrArg θ₁ (e.symm_apply_apply k)).symm.trans
      (congrFun (h₂ (θ₁ ∘ e.symm) (by rw [hfit, hcs, hX]) ((hker _).mp (by rwa [hcs]))) (e k))⟩
  refine ⟨hId_iff, fun hId₁ ↦ ?_⟩; have hId₂ := hId_iff.mp hId₁
  have hest (y k) : constrainedOlsEstimate X₁ A₁ y k = constrainedOlsEstimate X₂ A₂ y (e k) := by
    let θ₂ := constrainedOlsEstimate X₂ A₂ y; obtain ⟨hA₂, hmin₂⟩ :=
      (isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId₂ y θ₂).mpr rfl
    refine (congrFun ((isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId₁ y (θ₂ ∘ e)).mp
      ⟨(hker _).mpr hA₂, fun θ₁ hθ₁ ↦ ?_⟩) k).symm
    have hle : olsObjective X₂ y θ₂ ≤ olsObjective X₂ y (θ₁ ∘ e.symm) :=
      hmin₂ (by rw [Set.mem_ofPred_eq] at hθ₁ ⊢; rwa [← hker, hcs])
    change olsObjective X₁ y (θ₂ ∘ e) ≤ olsObjective X₁ y θ₁
    simpa only [olsObjective_def, hfit, hcs] using hle
  refine ⟨fun y ↦ hest y (.inl ()), ?_⟩; have hc₁ := constrainedOlsEstimatorMatrix_homoskedastic_cov
    hId₁ 1; have hc₂ := constrainedOlsEstimatorMatrix_homoskedastic_cov hId₂ 1; simp only [one_pow,
    one_smul] at hc₁ hc₂
  have hL (m i) : constrainedOlsEstimatorMatrix X₁ A₁ m i =
      constrainedOlsEstimatorMatrix X₂ A₂ (e m) i := by
    simpa only [constrainedOlsEstimate_eq_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] using
      hest (Pi.single i 1) m
  change _ = constrainedOlsCovFactor X₂ A₂ (e (.inl ())) (e (.inl ())); rw [← hc₁, ← hc₂,
    Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hL _ i]
private lemma lift_auxCovariate [Nonempty ι] (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R) (w : {j : J //
    j ≠ j₀} ⊕ R → ℝ) : ∃ θ_cat, catInterceptAbc r *ᵥ θ_cat = 0 ∧ auxInterceptDesign X j₀ r *ᵥ
    Sum.elim (w ∘ Sum.inl) θ_cat = auxCovariateDesign X j₀ r *ᵥ w ∧ catInterceptDesign r *ᵥ θ_cat =
    indicatorMatrix r *ᵥ (w ∘ Sum.inr) := by
  obtain ⟨θ_cat, hker, hfit⟩ := (Set.ext_iff.mp (image_catInterceptDesign_ker_eq_range r) _).mpr ⟨w
    ∘ Sum.inr, rfl⟩; exact ⟨θ_cat, hker, by rw [auxInterceptDesign, fromCols_mulVec_sumElim, hfit,
    auxCovariateDesign, fromCols_mulVec], hfit⟩
private lemma image_auxInterceptDesign_ker_eq_range [Nonempty ι] (X : Matrix ι J ℝ) (j₀ : J) (r : ι
    → R) : (auxInterceptDesign X j₀ r).mulVec '' {θ₀ | auxInterceptAbc j₀ r *ᵥ θ₀ = 0} = Set.range
    (auxCovariateDesign X j₀ r).mulVec := by
  ext v; refine ⟨fun ⟨θ₀, _, h⟩ ↦ ⟨Sum.elim (θ₀ ∘ Sum.inl) (fun ℓ ↦ θ₀ (.inr (.inl ())) +
    θ₀ (.inr (.inr ℓ))), h ▸ by ext i; simp [auxCovariateDesign, auxInterceptDesign,
      fromCols_mulVec]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨θ_cat, hker, hfit, -⟩ := lift_auxCovariate X j₀ r w; exact ⟨Sum.elim (w ∘ Sum.inl) θ_cat,
    by rwa [Set.mem_ofPred_eq, auxInterceptAbc, fromBlocks_zero_mulVec_eq_zero_iff], hfit.trans hw⟩
variable [DecidableEq ι]
theorem multivarMain_identifiable_of_local (hId : IsConstrainedIdentifiable (multivarLocalDesign X
    j₀ r) (multivarLocalAbc j₀ r)) : IsConstrainedIdentifiable (multivarMainDesign X r)
    (multivarMainAbc r) := (multivarLocalRed_ols X j₀ r).1.mp
    (isConstrainedIdentifiable_threeBlock_drop hId)
theorem exists_eq_of_multivarLocal_identifiable (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (ℓ : R) : ∃ i : ι, r i = ℓ :=
    exists_eq_of_threeBlock_ctsCat hId ℓ
private lemma auxIntercept_identifiable_of_local (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) :
    IsConstrainedIdentifiable (auxInterceptDesign X j₀ r) (auxInterceptAbc j₀ r) := fun θ₀ hX₀ hA₀ ↦
  funext fun k ↦ congrFun (hId (Sum.elim 0 (Sum.elim θ₀ 0)) (by rw [multivarLocalDesign,
    fromCols_mulVec_sumElim, mulVec_zero, zero_add, fromCols_mulVec_sumElim, hX₀, mulVec_zero,
    add_zero]) (by rw [multivarLocalAbc, fromBlocks_zero_mulVec_eq_zero_iff,
      fromBlocks_diag_mulVec_eq_zero_iff]; exact ⟨hA₀, mulVec_zero _⟩)) (.inr (.inl k))
theorem isUnit_det_gramMatrix_auxCovariateDesign_of_local [Nonempty R] (hId :
    IsConstrainedIdentifiable (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) : IsUnit
    (gramMatrix (auxCovariateDesign X j₀ r)).det := by
  have hne := exists_eq_of_multivarLocal_identifiable hId; have := nonempty_of_surj hne; rw
    [isUnit_det_gramMatrix_iff_injective]; intro u v huv; obtain ⟨θ_cat, hker, hfit, hcat_fit⟩ :=
    lift_auxCovariate X j₀ r (u - v); rw [mulVec_sub, huv, sub_self] at hfit
  have h0 := auxIntercept_identifiable_of_local hId (Sum.elim ((u - v) ∘ Sum.inl) θ_cat) hfit
    (by rwa [auxInterceptAbc, fromBlocks_zero_mulVec_eq_zero_iff])
  rw [show θ_cat = 0 from funext fun k ↦ congrFun h0 (.inr k), mulVec_zero] at hcat_fit
  refine sub_eq_zero.mp (funext fun | .inl j => congrFun h0 (.inl j) | .inr ℓ => ?_)
  obtain ⟨i, hi⟩ := hne ℓ; simpa [hi] using (congrFun hcat_fit i).symm
private lemma multivarLocal_partialOrthog [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r
    (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀
    r) ℓ₂) : ∀ γ : R → ℝ, catAbcRow r *ᵥ γ = 0 → (Matrix.of fun i (_ : Unit) ↦ X i j₀)ᵀ *ᵥ
    (residualMaker (auxInterceptDesign X j₀ r * nullspaceBasisMatrix (auxInterceptAbc j₀ r)) *ᵥ
    (ctsCatMatrix (fun i ↦ X i j₀) r *ᵥ γ)) = 0 := by
  have hne := exists_eq_of_multivarLocal_identifiable hId; obtain ⟨ℓ₀⟩ := ‹Nonempty R›; have :=
    nonempty_of_surj hne; have hAux := isUnit_det_gramMatrix_auxCovariateDesign_of_local hId; refine
    singleCol_ctsCat_partialOrthog (auxIntercept_identifiable_of_local hId) hAux
    (image_auxInterceptDesign_ker_eq_range X j₀ r) (c := (Fintype.card ι : ℝ) * groupSampleCov r
    (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₀) fun ℓ ↦ ?_; rw [← heqcov ℓ ℓ₀, mul_right_comm,
    levelProp_apply, groupSampleCov_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero), mul_div_cancel₀ _ (card_filter_ne_zero (hne ℓ)),
    groupMean_auxResidual_eq_zero hAux]; simp only [sub_zero]; exact (Finset.sum_congr rfl fun i _ ↦
    mul_comm _ _).trans (sum_filter_sub_mul_auxResidual hAux _ ℓ).symm
/-- Single-covariate cat-modified multivariable OLS slope invariance under abundance-based
constraints and equal within-group residual covariances across groups. -/
theorem thm_int_local_slope_invariant [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r
    (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀
    r) ℓ₂) (y : ι → ℝ) : constrainedOlsEstimate (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)
    y (Sum.inl ()) = constrainedOlsEstimate (multivarMainDesign X r) (multivarMainAbc r) y (Sum.inl
    j₀) := by
  have horth := multivarLocal_partialOrthog hId heqcov; exact (congrFun
    (constrainedOlsEstimate_threeBlock_partialOrthog_inl hId horth y) ()).trans
    (((multivarLocalRed_ols X j₀ r).2 (isConstrainedIdentifiable_threeBlock_reduced hId horth)).1 y)
/-- Variance-factor invariance for the cat-modified continuous covariate `j₀` under abundance-based
constraints and equal within-group residual covariances across groups. -/
theorem multivar_local_abc_covFactor_slope_eq [Nonempty R] (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r
    (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀
    r) ℓ₂) : constrainedOlsCovFactor (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) (Sum.inl
    ()) (Sum.inl ()) = constrainedOlsCovFactor (multivarMainDesign X r) (multivarMainAbc r) (Sum.inl
    j₀) (Sum.inl j₀) := by
  have horth := multivarLocal_partialOrthog hId heqcov; have hblk := congrFun (congrFun
    (constrainedOlsCovFactor_threeBlock_partialOrthog_toBlocks₁₁ hId horth) ()) (); simp only
    [Matrix.toBlocks₁₁, Matrix.of_apply] at hblk; exact hblk.trans ((multivarLocalRed_ols X j₀ r).2
    (isConstrainedIdentifiable_threeBlock_reduced hId horth)).2
private lemma multivarLocalDesign_mulVec (X : Matrix ι J ℝ) (j₀ : J) (r : ι → R)
    (θ : MultivarLocalCoord J j₀ R → ℝ) (i : ι) :
    (multivarLocalDesign X j₀ r *ᵥ θ) i = θ (.inr (.inl (.inr (.inl ())))) +
      (X i j₀ * θ (.inl ()) + ∑ j : {j : J // j ≠ j₀}, X i j.1 * θ (.inr (.inl (.inl j)))) +
      θ (.inr (.inl (.inr (.inr (r i))))) + X i j₀ * θ (.inr (.inr (r i))) := by
  rw [multivarLocalDesign, fromCols_mulVec, auxInterceptDesign, fromCols_mulVec, fromCols_mulVec]
  simp [catInterceptDesign, mulVec, dotProduct]
  ring
private lemma multivarLocal_identifiable_of_full
    (hId : IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r)) :
    IsConstrainedIdentifiable (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) := by
  intro θ hX hA
  let eJ : Unit ⊕ {j : J // j ≠ j₀} ≃ J :=
    { toFun := Sum.elim (fun _ ↦ j₀) Subtype.val
      invFun := fun j ↦ if h : j = j₀ then .inl () else .inr ⟨j, h⟩
      left_inv := fun | .inl () => by simp | .inr ⟨j, hj⟩ => by simp [hj]
      right_inv := fun j ↦ by by_cases h : j = j₀ <;> simp [h] }
  let θ_full : MultivarFullCoord J R → ℝ :=
    Sum.elim (fun j ↦ if h : j = j₀ then θ (.inl ()) else θ (.inr (.inl (.inl ⟨j, h⟩))))
      (Sum.elim (θ ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr)
        fun p ↦ if p.1 = j₀ then θ (.inr (.inr p.2)) else 0)
  have hX_full : multivarFullDesign X r *ᵥ θ_full = 0 := by
    ext i
    have hi := congrFun hX i
    simp only [multivarFullDesign_mulVec, θ_full, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Pi.zero_apply]
    rw [multivarLocalDesign_mulVec, Pi.zero_apply] at hi
    have hsum1 : (∑ j : J, X i j *
        (if h : j = j₀ then θ (.inl ()) else θ (.inr (.inl (.inl ⟨j, h⟩))))) =
        X i j₀ * θ (.inl ()) + ∑ j : {j : J // j ≠ j₀}, X i j.1 * θ (.inr (.inl (.inl j))) := by
      rw [← Equiv.sum_comp eJ, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [eJ, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2]
    have hsum2 : (∑ j : J, X i j * (if j = j₀ then θ (.inr (.inr (r i))) else 0)) =
        X i j₀ * θ (.inr (.inr (r i))) := by
      simp
    rw [hsum1, hsum2]
    exact hi
  have hA_full : multivarFullAbc r *ᵥ θ_full = 0 := by
    rw [multivarLocalAbc, fromBlocks_zero_mulVec_eq_zero_iff, fromBlocks_diag_mulVec_eq_zero_iff,
      auxInterceptAbc, fromBlocks_zero_mulVec_eq_zero_iff, catInterceptAbc_mulVec_eq_zero_iff,
      catAbcRow_mulVec_eq_zero_iff] at hA
    rw [multivarFullAbc_mulVec_eq_zero_iff]
    refine ⟨hA.1, fun j ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj; simpa [θ_full] using hA.2
    · simp [θ_full, hj]
  have h0 := hId θ_full hX_full hA_full
  ext (⟨⟩ | (⟨j, hj⟩ | (⟨⟩ | ℓ)) | ℓ)
  · simpa [θ_full] using congrFun h0 (.inl j₀)
  · simpa [θ_full, hj] using congrFun h0 (.inl j)
  · simpa [θ_full] using congrFun h0 (.inr (.inl (.inl ())))
  · simpa [θ_full] using congrFun h0 (.inr (.inl (.inr ℓ)))
  · simpa [θ_full] using congrFun h0 (.inr (.inr (j₀, ℓ)))
/-- Unbalanced 12-observation two-predictor multivariable dataset (`Fin 12`, `Fin 2`, `Fin 2`)
witnessing simultaneous full and local constrained identifiability, unequal group proportions
(`1 / 3 ≠ 2 / 3`) and predictor group means (`2 ≠ -1`), equal within-group predictor covariances,
equal within-group auxiliary-residual covariances, and exact recovery of the common slope `1` by
both `multivarFullDesign` and `multivarLocalDesign` under abundance-based constraints. -/
theorem multivar_abc_nonvacuity_witness :
    ∃ (X : Matrix (Fin 12) (Fin 2) ℝ) (r : Fin 12 → Fin 2) (y : Fin 12 → ℝ),
      IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r) ∧
      IsConstrainedIdentifiable (multivarLocalDesign X 0 r) (multivarLocalAbc 0 r) ∧
      levelProp r 0 ≠ levelProp r 1 ∧
      groupMean r (fun i ↦ X i 0) 0 ≠ groupMean r (fun i ↦ X i 0) 1 ∧
      (∀ (ℓ₁ ℓ₂ : Fin 2) (j h : Fin 2),
        groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ =
        groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) ∧
      (∀ ℓ₁ ℓ₂ : Fin 2,
        groupSampleCov r (fun i ↦ X i 0) (auxResidual X 0 r) ℓ₁ =
        groupSampleCov r (fun i ↦ X i 0) (auxResidual X 0 r) ℓ₂) ∧
      constrainedOlsEstimate (multivarFullDesign X r) (multivarFullAbc r) y (Sum.inl 0) = 1 ∧
      constrainedOlsEstimate (multivarLocalDesign X 0 r) (multivarLocalAbc 0 r) y (Sum.inl ()) =
        1 := by
  let r : Fin 12 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
  let x₀ : Fin 12 → ℝ := ![1, 3, 1, 3, -2, 0, -2, 0, -2, 0, -2, 0]
  let x₁ : Fin 12 → ℝ := ![0, 0, 2, 2, -1, -1, 1, 1, -1, -1, 1, 1]
  let X : Matrix (Fin 12) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then x₀ i else x₁ i
  let y : Fin 12 → ℝ := ![3, 5, 5, 7, -2, 0, 0, 2, -2, 0, 0, 2]
  have hf : Finset.univ.filter (fun i ↦ r i = 0) = {0, 1, 2, 3} ∧
      Finset.univ.filter (fun i ↦ r i = 1) = {4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have hpi : levelProp r 0 = 1 / 3 ∧ levelProp r 1 = 2 / 3 := by
    simp only [levelProp_apply, hf.1, hf.2]; norm_num
  have hmean0 : groupMean r (fun i ↦ X i 0) 0 = 2 ∧
      groupMean r (fun i ↦ X i 0) 1 = -1 := by
    simp only [groupMean_apply, hf.1, hf.2, X]; norm_num [x₀]
  have hmean1 : groupMean r (fun i ↦ X i 1) 0 = 1 ∧
      groupMean r (fun i ↦ X i 1) 1 = 0 := by
    simp only [groupMean_apply, hf.1, hf.2, X]; norm_num [x₁]
  have hcovX (j h ℓ : Fin 2) :
      groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ = if j = h then 1 else 0 := by
    fin_cases j <;> fin_cases h <;> fin_cases ℓ <;>
      simp only [Fin.zero_eta, Fin.mk_one, groupSampleCov_apply, hmean0.1, hmean0.2,
        hmean1.1, hmean1.2, hf.1, hf.2, X] <;> norm_num [x₀, x₁]
  have heqcovX : ∀ (ℓ₁ ℓ₂ : Fin 2) (j h : Fin 2),
      groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₁ =
      groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂ :=
    fun ℓ₁ ℓ₂ j h ↦ by rw [hcovX j h ℓ₁, hcovX j h ℓ₂]
  have hId_full : IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r) := by
    intro θ hXθ hAθ
    obtain ⟨hβ, hγ⟩ := (multivarFullAbc_mulVec_eq_zero_iff r θ).mp hAθ
    have hγ0 := hγ 0; have hγ1 := hγ 1
    rw [Fin.sum_univ_two, hpi.1, hpi.2] at hβ hγ0 hγ1
    have r0 := congrFun hXθ 0; have r1 := congrFun hXθ 1; have r2 := congrFun hXθ 2
    have r4 := congrFun hXθ 4; have r5 := congrFun hXθ 5; have r6 := congrFun hXθ 6
    simp only [multivarFullDesign_mulVec, Fin.sum_univ_two, X, r, x₀, x₁, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at r0 r1 r2 r4 r5 r6
    norm_num at r0 r1 r2 r4 r5 r6
    ext (j | ((⟨⟩ | ℓ) | ⟨j, ℓ⟩))
    · fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith)
    · simp only [Pi.zero_apply]; linarith
    · fin_cases ℓ <;> (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith)
    · fin_cases j <;> fin_cases ℓ <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith)
  have hId_local : IsConstrainedIdentifiable (multivarLocalDesign X 0 r) (multivarLocalAbc 0 r) :=
    multivarLocal_identifiable_of_full hId_full
  have hAux : IsUnit (gramMatrix (auxCovariateDesign X 0 r)).det :=
    isUnit_det_gramMatrix_auxCovariateDesign_of_local hId_local
  let β_aux : {j : Fin 2 // j ≠ 0} ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) ![2, -1]
  have haux_fit : auxCovariateDesign X 0 r *ᵥ β_aux = fun i ↦ if r i = 0 then 2 else -1 := by
    ext i
    rw [auxCovariateDesign, fromCols_mulVec_sumElim]
    have hleft : (Matrix.of fun i' (j : {j : Fin 2 // j ≠ 0}) ↦ X i' j.1) *ᵥ (fun _ ↦ (0 : ℝ)) =
        0 := mulVec_zero _
    rw [hleft, zero_add, indicatorMatrix_mulVec]
    by_cases hri : r i = 0
    · simp [hri]
    · have hri1 : r i = 1 := Fin.ext (by omega)
      simp [hri1]
  have hnorm_aux :
      gramMatrix (auxCovariateDesign X 0 r) *ᵥ β_aux =
      (auxCovariateDesign X 0 r)ᵀ *ᵥ fun i ↦ X i 0 := by
    rw [gramMatrix_def, ← mulVec_mulVec, haux_fit]
    ext (j | ℓ)
    · have hj1 : j.1 = 1 := by
        rcases j with ⟨j, hj⟩
        fin_cases j
        · exact absurd rfl hj
        · rfl
      simp only [mulVec, dotProduct, Matrix.transpose_apply, auxCovariateDesign,
        Matrix.fromCols_apply_inl, Matrix.of_apply, hj1]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, X, r]
      norm_num [x₀, x₁]
    · fin_cases ℓ
      · simp only [Fin.zero_eta, mulVec, dotProduct, Matrix.transpose_apply, auxCovariateDesign,
          Matrix.fromCols_apply_inr, indicatorMatrix_apply]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, X, r]
        norm_num [x₀]
      · simp only [Fin.mk_one, mulVec, dotProduct, Matrix.transpose_apply, auxCovariateDesign,
          Matrix.fromCols_apply_inr, indicatorMatrix_apply]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, X, r]
        norm_num [x₀]
  have hβ_aux : β_aux = multipleOlsEstimate (auxCovariateDesign X 0 r) (fun i ↦ X i 0) :=
    (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hAux (fun i ↦ X i 0) β_aux).mp
      ((isMinOn_olsObjective_iff_normalEq (auxCovariateDesign X 0 r) (fun i ↦ X i 0)
        β_aux).mpr hnorm_aux)
  have hres_aux : auxResidual X 0 r = fun i ↦ X i 0 - (if r i = 0 then 2 else -1) := by
    ext i
    rw [auxResidual_apply, multipleOlsResidual_apply, ← hβ_aux, haux_fit]
  have hcov_aux (ℓ : Fin 2) :
      groupSampleCov r (fun i ↦ X i 0) (auxResidual X 0 r) ℓ = 1 := by
    rw [groupSampleCov_apply, groupMean_auxResidual_eq_zero hAux ℓ, hres_aux]
    fin_cases ℓ
    · simp only [Fin.zero_eta, hmean0.1, hf.1, X, r]; norm_num [x₀]
    · simp only [Fin.mk_one, hmean0.2, hf.2, X, r]; norm_num [x₀]
  have heqcov_aux : ∀ ℓ₁ ℓ₂ : Fin 2,
      groupSampleCov r (fun i ↦ X i 0) (auxResidual X 0 r) ℓ₁ =
      groupSampleCov r (fun i ↦ X i 0) (auxResidual X 0 r) ℓ₂ :=
    fun ℓ₁ ℓ₂ ↦ by rw [hcov_aux ℓ₁, hcov_aux ℓ₂]
  let θ_full : MultivarFullCoord (Fin 2) (Fin 2) → ℝ :=
    Sum.elim ![1, 1] (Sum.elim (Sum.elim (fun _ ↦ 4 / 3) ![2 / 3, -(1 / 3)]) fun _ ↦ 0)
  have hA_full : multivarFullAbc r *ᵥ θ_full = 0 := by
    rw [multivarFullAbc_mulVec_eq_zero_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_two, hpi.1, hpi.2]; norm_num [θ_full]
    · fin_cases j <;> (rw [Fin.sum_univ_two, hpi.1, hpi.2]; norm_num [θ_full])
  have hfit_full : multivarFullDesign X r *ᵥ θ_full = y := by
    ext i
    simp only [multivarFullDesign_mulVec, Fin.sum_univ_two, θ_full, Sum.elim_inl, Sum.elim_inr,
      mul_zero, add_zero, X]
    fin_cases i <;> norm_num [r, x₀, x₁, y]
  have hobj_full : olsObjective (multivarFullDesign X r) y θ_full = 0 := by
    simp only [olsObjective_apply, hfit_full, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
  have hest_full :
      θ_full = constrainedOlsEstimate (multivarFullDesign X r) (multivarFullAbc r) y :=
    (isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId_full y θ_full).mp
      ⟨hA_full, fun ϑ _ ↦ hobj_full ▸ olsObjective_nonneg _ y ϑ⟩
  have hest_full_0 :
      constrainedOlsEstimate (multivarFullDesign X r) (multivarFullAbc r) y (Sum.inl 0) = 1 := by
    rw [← hest_full]; simp [θ_full]
  have hest_local_0 :
      constrainedOlsEstimate (multivarLocalDesign X 0 r) (multivarLocalAbc 0 r) y (Sum.inl ()) =
        1 := by
    have h_inv_full := congrFun (thm_int_full_slopes_invariant hId_full heqcovX y) 0
    dsimp only [Function.comp_apply] at h_inv_full
    rw [thm_int_local_slope_invariant hId_local heqcov_aux y, ← h_inv_full, hest_full_0]
  refine ⟨X, r, y, hId_full, hId_local, by rw [hpi.1, hpi.2]; norm_num,
    by rw [hmean0.1, hmean0.2]; norm_num, heqcovX, heqcov_aux, hest_full_0, hest_local_0⟩
end MultivarLocal
end Papers.arxiv_2408_00618
