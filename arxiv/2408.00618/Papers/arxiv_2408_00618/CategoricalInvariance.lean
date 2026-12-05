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
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Papers.arxiv_2408_00618.ConstrainedEstimation
import Mathlib.Algebra.Order.Star.Real
/-!
# Two-Way ANOVA Estimation Invariance and Standard-Error Dominance under ABCs
Theorem 2 (`\label{thm-cat-cat}`), residual-variance and adjusted-$R^2$ dominance (`\label{rv}`),
Theorem 6 (`\label{thm-cat-cat-se}`), and unbalanced two-way ANOVA non-vacuity and RGE contrast for
Daniel R. Kowal, *Facilitating heterogeneous effect estimation via statistically efficient
categorical modifiers* (`arXiv:2408.00618v1`), formalized under standard Lean axioms.
## Main declarations
- `constrainedRSS`, `mleResidualVar`, `unbiasedResidualVar`, `adjustedR2`,
  `constrainedRSS_twoBlock_le`, `mleResidualVar_twoBlock_le`,
  `unbiasedResidualVar_twoBlock_le_iff_rel_rss_reduction`,
  `unbiasedResidualVar_le_iff_adjustedR2_le`.
- `pairIndicatorMatrix`, `TwoWayMainCoord`, `twoWayMainDesign`, `twoWayMainAbc`,
  `TwoWayCatModCoord`, `twoWayCatModDesign`, `twoWayIntAbc`, `twoWayCatModAbc`,
  `twoWayMainRge`, `twoWayCatModRge`.
- `twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero`, `twoWayMain_isConstrainedIdentifiable`,
  `twoWayCatMod_isConstrainedIdentifiable`, `nullspaceDim_twoWayMainAbc`,
  `nullspaceDim_twoWayIntAbc`, `nullspaceDim_twoWayCatModAbc`.
- `thm_cat_cat_main_effects_invariant`, `twoWay_abc_covFactor_toBlocks₁₁`, `thm_cat_cat_se_le`,
  `thm_cat_cat_se_mle_le`, `thm_cat_cat_se_unbiased_le`, `twoWay_abc_nonvacuity_and_rge_contrast`.
## Source correspondence (`main.tex`, `arXiv:2408.00618v1`)
- `\label{ex:cat}`, `\label{reg-main-cat}`, `\label{reg-cm-cat}`, `\label{thm-cat-cat}`,
  `\label{rv}`, `\label{thm-cat-cat-se}`.
## Formalization notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2408_00618
open ProbabilityTheory
open scoped Matrix
open Matrix (fromCols fromBlocks mulVec_mulVec zero_mulVec fromBlocks_mulVec
  fromCols_mulVec_sumElim)
/-! ### Section 1: Residual Variance Estimators, Nested RSS Monotonicity, and Adjusted-$R^2$ -/
section ResidualVarianceDefs
variable {ι M Θ : Type*} [Fintype ι] [Fintype Θ] [DecidableEq Θ]
/-- Constrained OLS residual sum of squares $\Vert \hat{e} \Vert^2 = \sum_i \hat{e}_i^2$. -/
noncomputable def constrainedRSS (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i : ι, constrainedOlsResidual X A y i ^ 2
lemma constrainedRSS_def (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) :
    constrainedRSS X A = fun y ↦ ∑ i : ι, constrainedOlsResidual X A y i ^ 2 := rfl
@[simp, grind =] lemma constrainedRSS_apply (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    constrainedRSS X A y = ∑ i : ι, constrainedOlsResidual X A y i ^ 2 := rfl
/-- Nonnegativity of `constrainedRSS X A y`. -/
theorem constrainedRSS_nonneg (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    0 ≤ constrainedRSS X A y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Maximum-likelihood residual variance estimator $\Vert \hat{e} \Vert^2 / |\iota|$. -/
noncomputable def mleResidualVar (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) : ℝ :=
  constrainedRSS X A y / (Fintype.card ι : ℝ)
lemma mleResidualVar_def (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) :
    mleResidualVar X A = fun y ↦ constrainedRSS X A y / (Fintype.card ι : ℝ) := rfl
@[simp, grind =] lemma mleResidualVar_apply (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    mleResidualVar X A y = constrainedRSS X A y / (Fintype.card ι : ℝ) := rfl
/-- Nonnegativity of `mleResidualVar X A y`. -/
theorem mleResidualVar_nonneg (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    0 ≤ mleResidualVar X A y := div_nonneg (constrainedRSS_nonneg X A y) (Nat.cast_nonneg _)
/-- Unbiased-df residual variance estimator $\Vert \hat{e} \Vert^2 / (|\iota| - \dim \ker A)$. -/
noncomputable def unbiasedResidualVar (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) : ℝ :=
  constrainedRSS X A y / ((Fintype.card ι : ℝ) - (nullspaceDim A : ℝ))
lemma unbiasedResidualVar_def (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) : unbiasedResidualVar X A =
    fun y ↦ constrainedRSS X A y / ((Fintype.card ι : ℝ) - (nullspaceDim A : ℝ)) := rfl
@[simp, grind =] lemma unbiasedResidualVar_apply (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    unbiasedResidualVar X A y =
      constrainedRSS X A y / ((Fintype.card ι : ℝ) - (nullspaceDim A : ℝ)) := rfl
/-- Nonnegativity of `unbiasedResidualVar X A y` when `nullspaceDim A < Fintype.card ι`. -/
theorem unbiasedResidualVar_nonneg (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ)
    (hdf : nullspaceDim A < Fintype.card ι) (y : ι → ℝ) : 0 ≤ unbiasedResidualVar X A y :=
  div_nonneg (constrainedRSS_nonneg X A y) (sub_pos.mpr (Nat.cast_lt.mpr hdf)).le
/-- Adjusted-$R^2$ statistic $1 - \hat{S}^2 / (\mathrm{TSS}(y) / (|\iota| - 1))$. -/
noncomputable def adjustedR2 (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) : ℝ :=
  1 - unbiasedResidualVar X A y / (olsTSS y / ((Fintype.card ι : ℝ) - 1))
lemma adjustedR2_def (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) : adjustedR2 X A =
    fun y ↦ 1 - unbiasedResidualVar X A y / (olsTSS y / ((Fintype.card ι : ℝ) - 1)) := rfl
@[simp, grind =] lemma adjustedR2_apply (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) (y : ι → ℝ) :
    adjustedR2 X A y =
      1 - unbiasedResidualVar X A y / (olsTSS y / ((Fintype.card ι : ℝ) - 1)) := rfl
/-- Normal-equations characterization of `constrainedOlsEstimate` under identifiability. -/
theorem constrainedOlsEstimate_eq_of_normalEq {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ}
    (hId : IsConstrainedIdentifiable X A) {y : ι → ℝ} {θ : Θ → ℝ} (hA : A *ᵥ θ = 0)
    (hnorm : Xᵀ *ᵥ (y - X *ᵥ θ) = 0) : constrainedOlsEstimate X A y = θ := by
  have hglobal : IsMinOn (olsObjective X y) Set.univ θ := (isMinOn_olsObjective_iff_normalEq X y
    θ).mpr (by rw [gramMatrix_def, ← mulVec_mulVec, ← sub_eq_zero, ← neg_eq_zero]; simpa
      [Matrix.mulVec_sub] using hnorm)
  exact ((isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId y θ).mp
    ⟨hA, fun v _ ↦ hglobal (Set.mem_univ v)⟩).symm
/-- Strict positivity of `constrainedOlsCovFactor X A j j` when the OLS estimate is nonzero. -/
theorem constrainedOlsCovFactor_diag_pos_of_estimate_ne_zero {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ}
    {y : ι → ℝ} {j : Θ} (hest : constrainedOlsEstimate X A y j ≠ 0) :
    0 < constrainedOlsCovFactor X A j j := by
  refine lt_of_le_of_ne (constrainedOlsCovFactor_diag_nonneg X A j) fun hzero ↦ hest ?_
  let Q₀ := nullspaceBasisMatrix A; let G₀ := gramMatrix (X * Q₀)
  by_cases hG₀ : IsUnit G₀.det
  · have hpd : G₀⁻¹.PosDef := Matrix.posDef_inv_iff.mpr
      (((gramMatrix_posSemidef (X * Q₀)).posDef_iff_det_ne_zero).mpr hG₀.ne_zero)
    let w : Fin (nullspaceDim A) → ℝ := fun d ↦ Q₀ j d
    have hw_quad : star w ⬝ᵥ (G₀⁻¹ *ᵥ w) = 0 := (show star w ⬝ᵥ (G₀⁻¹ *ᵥ w) =
        constrainedOlsCovFactor X A j j by
      simp only [w, constrainedOlsCovFactor_def, Q₀, G₀, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm).trans hzero.symm
    have hw0 : w = 0 := by by_contra hne; exact (hpd.dotProduct_mulVec_pos hne).ne' hw_quad
    rw [constrainedOlsEstimate_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun d _ ↦ by
      rw [show nullspaceBasisMatrix A j d = 0 from congrFun hw0 d, zero_mul]
  · simp [constrainedOlsEstimate_apply, multipleOlsEstimate_def, Q₀, G₀,
      Matrix.nonsing_inv_apply_not_isUnit _ hG₀]
end ResidualVarianceDefs
section NestedResidualVariance
variable {ι M_M Θ_M M_I Θ_I M_full Θ_full : Type*} [Fintype ι] [Fintype Θ_M] [DecidableEq Θ_M]
  [Fintype Θ_I] [DecidableEq Θ_I] [Fintype Θ_full] [DecidableEq Θ_full]
/-- Nested constrained RSS monotonicity for a two-block constrained linear model. -/
theorem constrainedRSS_twoBlock_le {X_M : Matrix ι Θ_M ℝ} {A_M : Matrix M_M Θ_M ℝ}
    {X_I : Matrix ι Θ_I ℝ} {A_I : Matrix M_I Θ_I ℝ}
    (hId : IsConstrainedIdentifiable (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I)) (y : ι → ℝ) :
    constrainedRSS (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y ≤ constrainedRSS X_M A_M y :=
  sum_sq_constrainedOlsResidual_twoBlock_le hId y
/-- Unconditional nested maximum-likelihood residual-variance dominance for a two-block constrained
linear model. -/
theorem mleResidualVar_twoBlock_le {X_M : Matrix ι Θ_M ℝ} {A_M : Matrix M_M Θ_M ℝ}
    {X_I : Matrix ι Θ_I ℝ} {A_I : Matrix M_I Θ_I ℝ}
    (hId : IsConstrainedIdentifiable (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I)) (y : ι → ℝ) :
    mleResidualVar (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y ≤ mleResidualVar X_M A_M y :=
  div_le_div_of_nonneg_right (constrainedRSS_twoBlock_le hId y) (Nat.cast_nonneg _)
/-- Equivalence between unbiased residual-variance dominance and relative RSS
reduction $d / (|\iota| - d_M) \le (\mathrm{RSS}_M - \mathrm{RSS}) / \mathrm{RSS}_M$. -/
theorem unbiasedResidualVar_twoBlock_le_iff_rel_rss_reduction (X_M : Matrix ι Θ_M ℝ)
    (A_M : Matrix M_M Θ_M ℝ) (X_I : Matrix ι Θ_I ℝ) (A_I : Matrix M_I Θ_I ℝ) {y : ι → ℝ}
    (hdf : nullspaceDim A_M + nullspaceDim A_I < Fintype.card ι)
    (hrss : 0 < constrainedRSS X_M A_M y) :
    unbiasedResidualVar (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y ≤
        unbiasedResidualVar X_M A_M y ↔
      (nullspaceDim A_I : ℝ) / ((Fintype.card ι : ℝ) - (nullspaceDim A_M : ℝ)) ≤
        (constrainedRSS X_M A_M y -
          constrainedRSS (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y) /
            constrainedRSS X_M A_M y := by
  have hdf' : (nullspaceDim A_M : ℝ) + (nullspaceDim A_I : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast hdf
  have h₁ : (0 : ℝ) < (Fintype.card ι : ℝ) - ((nullspaceDim A_M : ℝ) + (nullspaceDim A_I : ℝ)) := by
    linarith
  have h₂ : (0 : ℝ) < (Fintype.card ι : ℝ) - (nullspaceDim A_M : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (nullspaceDim A_I)]
  rw [unbiasedResidualVar_apply, unbiasedResidualVar_apply, nullspaceDim_fromBlocks, Nat.cast_add,
    div_le_div_iff₀ h₁ h₂, div_le_div_iff₀ h₂ hrss]
  constructor <;> intro h <;> nlinarith
/-- Equivalence between adjusted-$R^2$ improvement and cross-multiplied residual sum of squares
dominance under positive residual degrees of freedom and positive total sum of squares. -/
theorem adjustedR2_le_iff_constrainedRSS_mul_le (X_full : Matrix ι Θ_full ℝ)
    (A_full : Matrix M_full Θ_full ℝ) (X_M : Matrix ι Θ_M ℝ) (A_M : Matrix M_M Θ_M ℝ) {y : ι → ℝ}
    (hdf_full : nullspaceDim A_full < Fintype.card ι) (hdf_M : nullspaceDim A_M < Fintype.card ι)
    (hcard : 1 < Fintype.card ι) (htss : 0 < olsTSS y) :
    adjustedR2 X_M A_M y ≤ adjustedR2 X_full A_full y ↔
      constrainedRSS X_full A_full y * ((Fintype.card ι : ℝ) - (nullspaceDim A_M : ℝ)) ≤
        constrainedRSS X_M A_M y * ((Fintype.card ι : ℝ) - (nullspaceDim A_full : ℝ)) := by
  have hfull : (0 : ℝ) < (Fintype.card ι : ℝ) - (nullspaceDim A_full : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hdf_full)
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) - (nullspaceDim A_M : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hdf_M)
  rw [adjustedR2_apply, adjustedR2_apply, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (div_pos htss (sub_pos.mpr (by exact_mod_cast hcard))),
    unbiasedResidualVar_apply, unbiasedResidualVar_apply, div_le_div_iff₀ hfull hM]
/-- Equivalence between unbiased residual-variance dominance and adjusted-$R^2$ improvement under
positive residual degrees of freedom and positive total sum of squares. -/
theorem unbiasedResidualVar_le_iff_adjustedR2_le (X_full : Matrix ι Θ_full ℝ)
    (A_full : Matrix M_full Θ_full ℝ) (X_M : Matrix ι Θ_M ℝ) (A_M : Matrix M_M Θ_M ℝ) {y : ι → ℝ}
    (hdf_full : nullspaceDim A_full < Fintype.card ι) (hdf_M : nullspaceDim A_M < Fintype.card ι)
    (hcard : 1 < Fintype.card ι) (htss : 0 < olsTSS y) :
    unbiasedResidualVar X_full A_full y ≤ unbiasedResidualVar X_M A_M y ↔
      adjustedR2 X_M A_M y ≤ adjustedR2 X_full A_full y := by
  have hfull : (0 : ℝ) < (Fintype.card ι : ℝ) - (nullspaceDim A_full : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hdf_full)
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) - (nullspaceDim A_M : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hdf_M)
  rw [adjustedR2_le_iff_constrainedRSS_mul_le X_full A_full X_M A_M hdf_full hdf_M hcard htss,
    unbiasedResidualVar_apply, unbiasedResidualVar_apply, div_le_div_iff₀ hfull hM]
/-- Strict two-block orthogonal SE reduction when `0 ≤ S_sq < S_M_sq` and `0 < C_{jj}`. -/
theorem constrainedOlsSE_twoBlock_orthog_inl_lt {X_M : Matrix ι Θ_M ℝ} {A_M : Matrix M_M Θ_M ℝ}
    {X_I : Matrix ι Θ_I ℝ} {A_I : Matrix M_I Θ_I ℝ}
    (hId : IsConstrainedIdentifiable (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I))
    (horth : ∀ θ_I : Θ_I → ℝ, A_I *ᵥ θ_I = 0 → X_Mᵀ *ᵥ (X_I *ᵥ θ_I) = 0) {S_sq S_M_sq : ℝ}
    (hS₀ : 0 ≤ S_sq) (hS : S_sq < S_M_sq) {j : Θ_M}
    (hcov : 0 < constrainedOlsCovFactor X_M A_M j j) :
    constrainedOlsSE (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) S_sq (Sum.inl j) <
      constrainedOlsSE X_M A_M S_M_sq j := by
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, show constrainedOlsCovFactor _ _
      (Sum.inl j) (Sum.inl j) = constrainedOlsCovFactor X_M A_M j j by
    simpa [Matrix.toBlocks₁₁] using
      congrFun (congrFun (constrainedOlsCovFactor_twoBlock_orthog_toBlocks₁₁ hId horth) j) j]
  exact Real.sqrt_lt_sqrt (mul_nonneg hS₀ hcov.le) (mul_lt_mul_of_pos_right hS hcov)
end NestedResidualVariance
/-! ### Section 2: Two-Way ANOVA Design, ABC, and RGE Constraint Matrices -/
/-- Parameter coordinate type `Unit ⊕ (R ⊕ S)` for the main-only two-way ANOVA model. -/
abbrev TwoWayMainCoord (R S : Type*) := Unit ⊕ (R ⊕ S)
/-- Parameter coordinate type `TwoWayMainCoord R S ⊕ (R × S)` for the cat-modified two-way ANOVA
model. -/
abbrev TwoWayCatModCoord (R S : Type*) := TwoWayMainCoord R S ⊕ (R × S)
section TwoWayMatrices
variable {ι R S : Type*} [DecidableEq R] [DecidableEq S]
/-- Pairwise category indicator matrix $Z_{12} \in \mathbb{R}^{\iota \times (R \times S)}$. -/
def pairIndicatorMatrix (r : ι → R) (s : ι → S) : Matrix ι (R × S) ℝ :=
  Matrix.of fun i p ↦ if r i = p.1 ∧ s i = p.2 then 1 else 0
lemma pairIndicatorMatrix_def (r : ι → R) (s : ι → S) :
    pairIndicatorMatrix r s = Matrix.of fun i p ↦ if r i = p.1 ∧ s i = p.2 then 1 else 0 := rfl
@[simp, grind =] lemma pairIndicatorMatrix_apply (r : ι → R) (s : ι → S) (i : ι) (p : R × S) :
    pairIndicatorMatrix r s i p = if r i = p.1 ∧ s i = p.2 then 1 else 0 := rfl
/-- Multiplying `pairIndicatorMatrix r s` by `γ` evaluates `γ (r i, s i)` at observation `i`. -/
@[simp, grind =] theorem pairIndicatorMatrix_mulVec_apply [Fintype R] [Fintype S] (r : ι → R)
    (s : ι → S) (γ : R × S → ℝ) (i : ι) : (pairIndicatorMatrix r s *ᵥ γ) i = γ (r i, s i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp [pairIndicatorMatrix_apply, ite_and]
/-- Main-only two-way ANOVA design matrix `[1  Z₁  Z₂]`. -/
def twoWayMainDesign (r : ι → R) (s : ι → S) : Matrix ι (TwoWayMainCoord R S) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun ℓ₁ ↦ if r i = ℓ₁ then 1 else 0) (fun ℓ₂ ↦ if s i = ℓ₂ then 1 else 0))
@[simp, grind =] lemma twoWayMainDesign_apply (r : ι → R) (s : ι → S) (i : ι)
    (c : TwoWayMainCoord R S) : twoWayMainDesign r s i c = Sum.elim (fun _ ↦ 1)
      (Sum.elim (fun ℓ₁ ↦ if r i = ℓ₁ then 1 else 0) (fun ℓ₂ ↦ if s i = ℓ₂ then 1 else 0)) c := rfl
/-- Multiplying `twoWayMainDesign r s` by `θ` evaluates `twoWayMainReg` at `(r i, s i)`. -/
@[simp, grind =] theorem twoWayMainDesign_mulVec_apply [Fintype R] [Fintype S] (r : ι → R)
    (s : ι → S) (θ : TwoWayMainCoord R S → ℝ) (i : ι) : (twoWayMainDesign r s *ᵥ θ) i =
      twoWayMainReg (θ (Sum.inl ())) (fun ℓ₁ ↦ θ (Sum.inr (Sum.inl ℓ₁)))
        (fun ℓ₂ ↦ θ (Sum.inr (Sum.inr ℓ₂))) (r i) (s i) := by
  simp [Matrix.mulVec, dotProduct, TwoWayMainCoord, Fintype.sum_sum_type, twoWayMainReg_apply,
    add_assoc]
/-- Empirical ABC constraint matrix for the main-only two-way ANOVA model. -/
noncomputable def twoWayMainAbc [Fintype ι] (r : ι → R) (s : ι → S) :
    Matrix (Fin 2) (TwoWayMainCoord R S) ℝ := Matrix.of fun m ↦
  if m = 0 then Sum.elim (fun _ ↦ 0) (Sum.elim (levelProp r) (fun _ ↦ 0))
  else Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (levelProp s))
@[simp, grind =] lemma twoWayMainAbc_apply [Fintype ι] (r : ι → R) (s : ι → S) (m : Fin 2)
    (c : TwoWayMainCoord R S) : twoWayMainAbc r s m c =
      (if m = 0 then Sum.elim (fun _ ↦ 0) (Sum.elim (levelProp r) (fun _ ↦ 0))
      else Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (levelProp s))) c := rfl
/-- Kernel characterization of `twoWayMainAbc r s`. -/
theorem twoWayMainAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype R] [Fintype S] (r : ι → R) (s : ι → S)
    (θ : TwoWayMainCoord R S → ℝ) : twoWayMainAbc r s *ᵥ θ = 0 ↔
      (∑ ℓ₁ : R, levelProp r ℓ₁ * θ (Sum.inr (Sum.inl ℓ₁)) = 0) ∧
        (∑ ℓ₂ : S, levelProp s ℓ₂ * θ (Sum.inr (Sum.inr ℓ₂)) = 0) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, TwoWayMainCoord, Fintype.sum_sum_type, twoWayMainAbc_apply]
/-- Cat-modified two-way ANOVA design matrix adjoining pairwise indicator columns. -/
def twoWayCatModDesign (r : ι → R) (s : ι → S) : Matrix ι (TwoWayCatModCoord R S) ℝ :=
  fromCols (twoWayMainDesign r s) (pairIndicatorMatrix r s)
lemma twoWayCatModDesign_def (r : ι → R) (s : ι → S) :
    twoWayCatModDesign r s = fromCols (twoWayMainDesign r s) (pairIndicatorMatrix r s) := rfl
/-- Multiplying `twoWayCatModDesign r s` by `θ` evaluates `twoWayCatModReg` at `(r i, s i)`. -/
@[simp, grind =] theorem twoWayCatModDesign_mulVec_apply [Fintype R] [Fintype S] (r : ι → R)
    (s : ι → S) (θ : TwoWayCatModCoord R S → ℝ) (i : ι) : (twoWayCatModDesign r s *ᵥ θ) i =
      twoWayCatModReg (θ (Sum.inl (Sum.inl ()))) (fun ℓ₁ ↦ θ (Sum.inl (Sum.inr (Sum.inl ℓ₁))))
        (fun ℓ₂ ↦ θ (Sum.inl (Sum.inr (Sum.inr ℓ₂)))) (fun ℓ₁ ℓ₂ ↦ θ (Sum.inr (ℓ₁, ℓ₂)))
        (r i) (s i) := by
  have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := by ext (c | p) <;> rfl
  conv_lhs => rw [twoWayCatModDesign_def, hθ, fromCols_mulVec_sumElim]
  simp [twoWayMainReg_apply, twoWayCatModReg_apply]
/-- Pairwise interaction empirical ABC constraint matrix on `R × S`. -/
noncomputable def twoWayIntAbc [Fintype ι] (r : ι → R) (s : ι → S) : Matrix (R ⊕ S) (R × S) ℝ :=
  Matrix.of (Sum.elim (fun ℓ₁ p ↦ if p.1 = ℓ₁ then jointLevelProp r s ℓ₁ p.2 else 0)
    (fun ℓ₂ p ↦ if p.2 = ℓ₂ then jointLevelProp r s p.1 ℓ₂ else 0))
@[simp, grind =] lemma twoWayIntAbc_apply [Fintype ι] (r : ι → R) (s : ι → S) (m : R ⊕ S)
    (p : R × S) : twoWayIntAbc r s m p = Sum.elim
      (fun ℓ₁ q ↦ if q.1 = ℓ₁ then jointLevelProp r s ℓ₁ q.2 else 0)
      (fun ℓ₂ q ↦ if q.2 = ℓ₂ then jointLevelProp r s q.1 ℓ₂ else 0) m p := rfl
/-- Explicit joint-proportion sum characterization of `twoWayIntAbc r s *ᵥ γ = 0`. -/
theorem twoWayIntAbc_mulVec_eq_zero_iff_joint [Fintype ι] [Fintype R] [Fintype S] (r : ι → R)
    (s : ι → S) (γ : R × S → ℝ) : twoWayIntAbc r s *ᵥ γ = 0 ↔
      (∀ ℓ₁ : R, ∑ ℓ₂ : S, jointLevelProp r s ℓ₁ ℓ₂ * γ (ℓ₁, ℓ₂) = 0) ∧
        (∀ ℓ₂ : S, ∑ ℓ₁ : R, jointLevelProp r s ℓ₁ ℓ₂ * γ (ℓ₁, ℓ₂) = 0) := by
  have h₁ (ℓ₁ : R) : (twoWayIntAbc r s *ᵥ γ) (Sum.inl ℓ₁) =
      ∑ ℓ₂ : S, jointLevelProp r s ℓ₁ ℓ₂ * γ (ℓ₁, ℓ₂) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp [twoWayIntAbc_apply, ite_mul]
  have h₂ (ℓ₂ : S) : (twoWayIntAbc r s *ᵥ γ) (Sum.inr ℓ₂) =
      ∑ ℓ₁ : R, jointLevelProp r s ℓ₁ ℓ₂ * γ (ℓ₁, ℓ₂) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    simp [twoWayIntAbc_apply, ite_mul]
  rw [funext_iff, Sum.forall]; simp [h₁, h₂]
/-- Exact equivalence between `twoWayIntAbc r s *ᵥ γ = 0` and `IsAbcCatCatPair`. -/
theorem twoWayIntAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype R] [Fintype S] (r : ι → R) (s : ι → S)
    (γ : R × S → ℝ) :
    twoWayIntAbc r s *ᵥ γ = 0 ↔ IsAbcCatCatPair (jointLevelProp r s) (fun ℓ₁ ℓ₂ ↦ γ (ℓ₁, ℓ₂)) := by
  rw [twoWayIntAbc_mulVec_eq_zero_iff_joint, isAbcCatCatPair_iff_joint (jointLevelProp_nonneg r s),
    isAbcCatCatJoint_iff, and_comm]
/-- Full block-diagonal ABC constraint matrix for the categorical-modified two-way ANOVA model. -/
noncomputable def twoWayCatModAbc [Fintype ι] (r : ι → R) (s : ι → S) :
    Matrix (Fin 2 ⊕ (R ⊕ S)) (TwoWayCatModCoord R S) ℝ :=
  fromBlocks (twoWayMainAbc r s) 0 0 (twoWayIntAbc r s)
lemma twoWayCatModAbc_def [Fintype ι] (r : ι → R) (s : ι → S) :
    twoWayCatModAbc r s = fromBlocks (twoWayMainAbc r s) 0 0 (twoWayIntAbc r s) := rfl
/-- Kernel characterization of `twoWayCatModAbc r s`. -/
theorem twoWayCatModAbc_mulVec_eq_zero_iff [Fintype ι] [Fintype R] [Fintype S] (r : ι → R)
    (s : ι → S) (θ : TwoWayCatModCoord R S → ℝ) : twoWayCatModAbc r s *ᵥ θ = 0 ↔
      twoWayMainAbc r s *ᵥ (θ ∘ Sum.inl) = 0 ∧ twoWayIntAbc r s *ᵥ (θ ∘ Sum.inr) = 0 := by
  have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := by ext (c | p) <;> rfl
  conv_lhs => rw [twoWayCatModAbc_def, hθ, fromBlocks_mulVec]
  simp [funext_iff, Sum.forall]
/-- Reference-group-encoding (RGE) constraint matrix for the main-only two-way ANOVA model. -/
def twoWayMainRge (r₀ : R) (s₀ : S) : Matrix (Fin 2) (TwoWayMainCoord R S) ℝ :=
  Matrix.of fun m c ↦ if m = 0 then (if c = Sum.inr (Sum.inl r₀) then 1 else 0)
    else (if c = Sum.inr (Sum.inr s₀) then 1 else 0)
/-- Kernel characterization of `twoWayMainRge r₀ s₀`. -/
theorem twoWayMainRge_mulVec_eq_zero_iff [Fintype R] [Fintype S] (r₀ : R) (s₀ : S)
    (θ : TwoWayMainCoord R S → ℝ) : twoWayMainRge r₀ s₀ *ᵥ θ = 0 ↔
      θ (Sum.inr (Sum.inl r₀)) = 0 ∧ θ (Sum.inr (Sum.inr s₀)) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]; simp [twoWayMainRge, Matrix.mulVec, dotProduct]
/-- Reference-group-encoding (RGE) interaction constraint matrix anchored at `(r₀, s₀)`. -/
def twoWayIntRge (r₀ : R) (s₀ : S) : Matrix (S ⊕ R) (R × S) ℝ :=
  Matrix.of (Sum.elim (fun ℓ₂ p ↦ if p = (r₀, ℓ₂) then 1 else 0)
    (fun ℓ₁ p ↦ if p = (ℓ₁, s₀) then 1 else 0))
/-- Full block-diagonal RGE constraint matrix for the categorical-modified two-way ANOVA model. -/
def twoWayCatModRge (r₀ : R) (s₀ : S) : Matrix (Fin 2 ⊕ (S ⊕ R)) (TwoWayCatModCoord R S) ℝ :=
  fromBlocks (twoWayMainRge r₀ s₀) 0 0 (twoWayIntRge r₀ s₀)
/-- Kernel of `twoWayCatModRge r₀ s₀` coincides with `IsRefGroupTwoWay r₀ s₀`. -/
theorem twoWayCatModRge_mulVec_eq_zero_iff [Fintype R] [Fintype S] (r₀ : R) (s₀ : S)
    (θ : TwoWayCatModCoord R S → ℝ) : twoWayCatModRge r₀ s₀ *ᵥ θ = 0 ↔
      IsRefGroupTwoWay r₀ s₀ (fun ℓ₁ ↦ θ (Sum.inl (Sum.inr (Sum.inl ℓ₁))))
        (fun ℓ₂ ↦ θ (Sum.inl (Sum.inr (Sum.inr ℓ₂)))) (fun ℓ₁ ℓ₂ ↦ θ (Sum.inr (ℓ₁, ℓ₂))) := by
  have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := by ext (c | p) <;> rfl
  have hblock : twoWayCatModRge r₀ s₀ *ᵥ θ = 0 ↔
      twoWayMainRge r₀ s₀ *ᵥ (θ ∘ Sum.inl) = 0 ∧ twoWayIntRge r₀ s₀ *ᵥ (θ ∘ Sum.inr) = 0 := by
    conv_lhs => rw [twoWayCatModRge, hθ, fromBlocks_mulVec]
    simp [funext_iff, Sum.forall]
  have hint : twoWayIntRge r₀ s₀ *ᵥ (θ ∘ Sum.inr) = 0 ↔
      (∀ ℓ₂ : S, θ (Sum.inr (r₀, ℓ₂)) = 0) ∧ (∀ ℓ₁ : R, θ (Sum.inr (ℓ₁, s₀)) = 0) := by
    rw [funext_iff, Sum.forall]; simp [twoWayIntRge, Matrix.mulVec, dotProduct]
  rw [hblock, twoWayMainRge_mulVec_eq_zero_iff, hint, isRefGroupTwoWay_iff]; simp [and_assoc]
end TwoWayMatrices
/-! ### Section 3: Orthogonality, Identifiability, Nullspace Dimensions, Theorems 2 and 6 -/
private lemma mul_eq_zero_of_mulVec {M Θ Δ : Type*} [Fintype Θ] [Fintype Δ] {A : Matrix M Θ ℝ}
    {Q : Matrix Θ Δ ℝ} (h : ∀ u : Δ → ℝ, A *ᵥ (Q *ᵥ u) = 0) : A * Q = 0 := by
  classical
  refine Matrix.ext fun m d ↦ ?_
  have hm := congrFun (h (Pi.single d 1)) m; rw [Matrix.mulVec_single_one] at hm
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hm
private lemma jointLevelProp_pos_of_cells {ι R S : Type*} [Fintype ι] [DecidableEq R]
    [DecidableEq S] {r : ι → R} {s : ι → S}
    (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) (ℓ₁ : R) (ℓ₂ : S) :
    0 < jointLevelProp r s ℓ₁ ℓ₂ := by
  obtain ⟨i, hr, hs⟩ := hcells ℓ₁ ℓ₂; have : Nonempty ι := ⟨i⟩
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr, hs⟩⟩)) (Nat.cast_pos.mpr Fintype.card_pos)
private noncomputable def anchorBasisVec {α : Type*} [DecidableEq α] (w : α → ℝ) (a₀ : α)
    (x : {a : α // a ≠ a₀}) (a : α) : ℝ :=
  if a = a₀ then -w x.1 / w a₀ else if a = x.1 then 1 else 0
private lemma sum_mul_anchorBasisVec {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℝ} {a₀ : α}
    (hw₀ : w a₀ ≠ 0) (x : {a : α // a ≠ a₀}) : ∑ a : α, w a * anchorBasisVec w a₀ x a = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have h0 : w a₀ * anchorBasisVec w a₀ x a₀ = -w x.1 := by
    simp only [anchorBasisVec, ↓reduceIte]; field_simp
  have herase : ∑ a ∈ Finset.univ.erase a₀, w a * anchorBasisVec w a₀ x a = w x.1 := by
    rw [Finset.sum_eq_single x.1 (fun a ha hax ↦ by
      simp [anchorBasisVec, Finset.ne_of_mem_erase ha, hax])
      (fun hx ↦ False.elim (hx (Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)))]
    simp [anchorBasisVec, x.2]
  linarith
private lemma anchorBasisVec_apply_sub {α : Type*} [DecidableEq α] (w : α → ℝ) (a₀ : α)
    (x a : {b : α // b ≠ a₀}) : anchorBasisVec w a₀ x a.1 = if a = x then 1 else 0 := by
  simp [anchorBasisVec, a.2, Subtype.ext_iff]
private lemma eq_of_sum_mul_eq_zero_and_eq_off {α : Type*} [Fintype α] {w : α → ℝ} {a₀ : α}
    (hw₀ : w a₀ ≠ 0) {u v : α → ℝ} (hu : ∑ a : α, w a * u a = 0) (hv : ∑ a : α, w a * v a = 0)
    (hoff : ∀ a : α, a ≠ a₀ → u a = v a) : u = v := by
  classical
  ext a; by_cases ha : a = a₀
  · subst ha; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hu hv
    have heq : ∑ b ∈ Finset.univ.erase a, w b * u b = ∑ b ∈ Finset.univ.erase a, w b * v b :=
      Finset.sum_congr rfl fun b hb ↦ by rw [hoff b (Finset.ne_of_mem_erase hb)]
    exact mul_left_cancel₀ hw₀ (by linarith)
  · exact hoff a ha
private lemma isNullspaceBasis_singleRow {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℝ}
    {a₀ : α} (hw₀ : w a₀ ≠ 0) : IsNullspaceBasis (Matrix.of fun (_ : Unit) a ↦ w a)
      (Matrix.of fun a (x : {b : α // b ≠ a₀}) ↦ anchorBasisVec w a₀ x a) := by
  let A : Matrix Unit α ℝ := Matrix.of fun _ a ↦ w a
  let Q : Matrix α {b : α // b ≠ a₀} ℝ := Matrix.of fun a x ↦ anchorBasisVec w a₀ x a
  have hAQ : A * Q = 0 := Matrix.ext fun _ x ↦ by
    simpa [A, Q, Matrix.mul_apply] using sum_mul_anchorBasisVec hw₀ x
  have heval (u : {b : α // b ≠ a₀} → ℝ) (x : {b : α // b ≠ a₀}) : (Q *ᵥ u) x.1 = u x := by
    simp [Q, Matrix.mulVec, dotProduct, anchorBasisVec_apply_sub]
  refine ⟨fun u v huv ↦ funext fun x ↦ ?_, hAQ,
    fun θ ↦ ⟨fun hθ ↦ ?_, fun ⟨u, hu⟩ ↦ by rw [← hu, mulVec_mulVec, hAQ, zero_mulVec]⟩⟩
  · have hx := congrFun huv x.1; rwa [heval, heval] at hx
  · let u : {b : α // b ≠ a₀} → ℝ := fun x ↦ θ x.1
    have hQu : A *ᵥ (Q *ᵥ u) = 0 := by rw [mulVec_mulVec, hAQ, zero_mulVec]
    have hsum₁ : ∑ a : α, w a * (Q *ᵥ u) a = 0 := by
      simpa only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using
        congrFun hQu ()
    have hsum₂ : ∑ a : α, w a * θ a = 0 := by
      simpa only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using
        congrFun hθ ()
    exact ⟨u, eq_of_sum_mul_eq_zero_and_eq_off hw₀ hsum₁ hsum₂ fun a ha ↦ heval u ⟨a, ha⟩⟩
private lemma sum_joint_div_anchor {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ}
    (hπ : ∀ a, π a ≠ 0) {a₀ : α} (x : {a : α // a ≠ a₀}) (c u : ℝ) :
    ∑ a : α, π a * ((c * anchorBasisVec (fun _ ↦ 1) a₀ x a) / π a * u) = 0 := by
  have h (a : α) : π a * ((c * anchorBasisVec (fun _ ↦ 1) a₀ x a) / π a * u) =
      (u * c) * ((fun _ : α ↦ (1 : ℝ)) a * anchorBasisVec (fun _ ↦ 1) a₀ x a) := by
    have := hπ a; dsimp only; field_simp
  rw [Finset.sum_congr rfl fun a _ ↦ h a, ← Finset.mul_sum,
    sum_mul_anchorBasisVec (w := fun _ ↦ 1) one_ne_zero x, mul_zero]
section TwoWayInvarianceAndSE
variable {ι R S : Type*} [Fintype ι] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
/-- **ABC interaction orthogonality** (`main.tex` lines 1710--1716). -/
theorem twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero (r : ι → R) (s : ι → S)
    {γ : R × S → ℝ} (hγ : twoWayIntAbc r s *ᵥ γ = 0) :
    (twoWayMainDesign r s)ᵀ *ᵥ (pairIndicatorMatrix r s *ᵥ γ) = 0 := by
  have hsum_zero (g : R → S → ℝ) (hg : ∑ a : R, ∑ b : S, jointLevelProp r s a b * g a b = 0) :
      ∑ i : ι, g (r i) (s i) = 0 := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · exact (div_eq_zero_iff.mp ((fiberwise_sum_jointLevelProp r s g).trans hg)).resolve_right
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨h₁, h₂⟩ := (twoWayIntAbc_mulVec_eq_zero_iff_joint r s γ).mp hγ
  ext (⟨⟩ | (ℓ₁ | ℓ₂)) <;> rw [Matrix.mulVec, dotProduct]
  · simpa [twoWayMainDesign_apply] using
      hsum_zero (fun a b ↦ γ (a, b)) (Finset.sum_eq_zero fun a _ ↦ h₁ a)
  · simpa [twoWayMainDesign_apply] using
      hsum_zero (fun a b ↦ (if a = ℓ₁ then (1 : ℝ) else 0) * γ (a, b)) (by
        rw [Fintype.sum_eq_single ℓ₁ fun a ha ↦ by simp [ha]]; simpa using h₁ ℓ₁)
  · simpa [twoWayMainDesign_apply] using
      hsum_zero (fun a b ↦ (if b = ℓ₂ then (1 : ℝ) else 0) * γ (a, b)) (by
        rw [Finset.sum_comm, Fintype.sum_eq_single ℓ₂ fun b hb ↦ by simp [hb]]; simpa using h₂ ℓ₂)
omit [Fintype ι] in
/-- Full-cell identifiability of the categorical-modified two-way ANOVA model under RGE. -/
theorem twoWayCatModRge_isConstrainedIdentifiable {r : ι → R} {s : ι → S} (r₀ : R) (s₀ : S)
    (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    IsConstrainedIdentifiable (twoWayCatModDesign r s) (twoWayCatModRge r₀ s₀) := by
  intro θ hX hA; have hrge := (twoWayCatModRge_mulVec_eq_zero_iff r₀ s₀ θ).mp hA
  have hreg (ℓ₁ : R) (ℓ₂ : S) : twoWayCatModReg (θ (Sum.inl (Sum.inl ())))
      (fun a ↦ θ (Sum.inl (Sum.inr (Sum.inl a)))) (fun b ↦ θ (Sum.inl (Sum.inr (Sum.inr b))))
      (fun a b ↦ θ (Sum.inr (a, b))) ℓ₁ ℓ₂ = 0 := by
    obtain ⟨i, hr, hs⟩ := hcells ℓ₁ ℓ₂; simpa [hr, hs] using congrFun hX i
  have hα₀ : θ (Sum.inl (Sum.inl ())) = 0 := by
    have h := (rge_twoWay_anchor_identities hrge (θ (Sum.inl (Sum.inl ()))) r₀ s₀).1
    rwa [hreg r₀ s₀, eq_comm] at h
  have hβ₁ (ℓ₁ : R) : θ (Sum.inl (Sum.inr (Sum.inl ℓ₁))) = 0 := by
    have h := (rge_twoWay_anchor_identities hrge (θ (Sum.inl (Sum.inl ()))) ℓ₁ s₀).2.1
    rw [hreg ℓ₁ s₀, hreg r₀ s₀, sub_self] at h; exact h.symm
  have hβ₂ (ℓ₂ : S) : θ (Sum.inl (Sum.inr (Sum.inr ℓ₂))) = 0 := by
    have h := (rge_twoWay_anchor_identities hrge (θ (Sum.inl (Sum.inl ()))) r₀ ℓ₂).2.2
    rw [hreg r₀ ℓ₂, hreg r₀ s₀, sub_self] at h; exact h.symm
  refine funext fun
    | Sum.inl (Sum.inl ()) => hα₀
    | Sum.inl (Sum.inr (Sum.inl ℓ₁)) => hβ₁ ℓ₁
    | Sum.inl (Sum.inr (Sum.inr ℓ₂)) => hβ₂ ℓ₂
    | Sum.inr ⟨ℓ₁, ℓ₂⟩ => by
      simpa only [twoWayCatModReg_apply, hα₀, hβ₁ ℓ₁, hβ₂ ℓ₂, Pi.zero_apply, add_zero, zero_add]
        using hreg ℓ₁ ℓ₂
omit [Fintype ι] in
/-- Full-cell identifiability of the main-only two-way ANOVA model under RGE. -/
theorem twoWayMainRge_isConstrainedIdentifiable {r : ι → R} {s : ι → S} (r₀ : R) (s₀ : S)
    (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    IsConstrainedIdentifiable (twoWayMainDesign r s) (twoWayMainRge r₀ s₀) :=
  isConstrainedIdentifiable_twoBlock_left (twoWayCatModRge_isConstrainedIdentifiable r₀ s₀ hcells)
variable [Nonempty R] [Nonempty S] {r : ι → R} {s : ι → S}
/-- Full-cell identifiability of the main-only two-way ANOVA model under ABCs. -/
theorem twoWayMain_isConstrainedIdentifiable
    (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    IsConstrainedIdentifiable (twoWayMainDesign r s) (twoWayMainAbc r s) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›; obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨i₀, -⟩ := hcells r₀ s₀; have : Nonempty ι := ⟨i₀⟩
  intro θ hX hA; obtain ⟨hβ₁, hβ₂⟩ := (twoWayMainAbc_mulVec_eq_zero_iff r s θ).mp hA
  have hcell_eq (ℓ₁ : R) (ℓ₂ : S) :
      θ (Sum.inl ()) + θ (Sum.inr (Sum.inl ℓ₁)) + θ (Sum.inr (Sum.inr ℓ₂)) = 0 := by
    obtain ⟨i, hr, hs⟩ := hcells ℓ₁ ℓ₂; simpa [hr, hs, twoWayMainReg_apply] using congrFun hX i
  have hαβ₁ (ℓ₁ : R) : θ (Sum.inl ()) + θ (Sum.inr (Sum.inl ℓ₁)) = 0 := by
    have hsum : ∑ ℓ₂ : S, levelProp s ℓ₂ *
        (θ (Sum.inl ()) + θ (Sum.inr (Sum.inl ℓ₁)) + θ (Sum.inr (Sum.inr ℓ₂))) = 0 :=
      Finset.sum_eq_zero fun ℓ₂ _ ↦ by rw [hcell_eq ℓ₁ ℓ₂, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    rw [sum_levelProp s, one_mul, one_mul, hβ₂, add_zero] at hsum; exact hsum
  have hα₀ : θ (Sum.inl ()) = 0 := by
    have hsum : ∑ ℓ₁ : R, levelProp r ℓ₁ * (θ (Sum.inl ()) + θ (Sum.inr (Sum.inl ℓ₁))) = 0 :=
      Finset.sum_eq_zero fun ℓ₁ _ ↦ by rw [hαβ₁ ℓ₁, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    rw [sum_levelProp r, one_mul, hβ₁, add_zero] at hsum; exact hsum
  ext (⟨⟩ | (ℓ₁ | ℓ₂)) <;> simp only [Pi.zero_apply]
  · exact hα₀
  · linarith [hαβ₁ ℓ₁]
  · linarith [hcell_eq r₀ ℓ₂, hαβ₁ r₀]
/-- Full-cell identifiability of the categorical-modified two-way ANOVA model under ABCs. -/
theorem twoWayCatMod_isConstrainedIdentifiable
    (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    IsConstrainedIdentifiable (twoWayCatModDesign r s) (twoWayCatModAbc r s) := by
  intro θ hX hA; obtain ⟨hA_M, hA_I⟩ := (twoWayCatModAbc_mulVec_eq_zero_iff r s θ).mp hA
  let u := twoWayMainDesign r s *ᵥ (θ ∘ Sum.inl); let v := pairIndicatorMatrix r s *ᵥ (θ ∘ Sum.inr)
  have huv : u + v = 0 := by
    have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := by ext (c | p) <;> rfl
    rw [twoWayCatModDesign_def, hθ, fromCols_mulVec_sumElim] at hX; exact hX
  have horth : u ⬝ᵥ v = 0 := by
    change (twoWayMainDesign r s *ᵥ (θ ∘ Sum.inl)) ⬝ᵥ v = 0
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero r s hA_I, dotProduct_zero]
  have hu_sq : ∑ i : ι, u i ^ 2 = 0 := by
    have hdot : u ⬝ᵥ (u + v) = 0 := by rw [huv, dotProduct_zero]
    rw [dotProduct_add, horth, add_zero] at hdot; simpa [dotProduct, sq] using hdot
  have hu0 : u = 0 := funext fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u j)).mp hu_sq i (Finset.mem_univ i))
  have hv0 : v = 0 := by simpa [hu0] using huv
  have hθ_M : θ ∘ Sum.inl = 0 := twoWayMain_isConstrainedIdentifiable hcells (θ ∘ Sum.inl) hu0 hA_M
  have hθ_I : θ ∘ Sum.inr = 0 := funext fun ⟨ℓ₁, ℓ₂⟩ ↦ by
    obtain ⟨i, hr, hs⟩ := hcells ℓ₁ ℓ₂; simpa [v, hr, hs] using congrFun hv0 i
  exact funext fun | Sum.inl c => congrFun hθ_M c | Sum.inr p => congrFun hθ_I p
/-- Exact nullspace dimension `|R| + |S| - 1` of `twoWayMainAbc r s` under nonempty cells. -/
theorem nullspaceDim_twoWayMainAbc (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    nullspaceDim (twoWayMainAbc r s) = Fintype.card R + Fintype.card S - 1 := by
  obtain ⟨r₀⟩ := ‹Nonempty R›; obtain ⟨s₀⟩ := ‹Nonempty S›
  have hr₀ : levelProp r r₀ ≠ 0 := ne_of_gt <| by
    rw [← sum_jointLevelProp_right r s r₀]
    exact Finset.sum_pos (fun ℓ₂ _ ↦ jointLevelProp_pos_of_cells hcells r₀ ℓ₂) Finset.univ_nonempty
  have hs₀ : levelProp s s₀ ≠ 0 := ne_of_gt <| by
    rw [← sum_jointLevelProp_left r s s₀]
    exact Finset.sum_pos (fun ℓ₁ _ ↦ jointLevelProp_pos_of_cells hcells ℓ₁ s₀) Finset.univ_nonempty
  let B := fromBlocks (0 : Matrix Empty Unit ℝ) 0 0
    (fromBlocks (Matrix.of fun (_ : Unit) ℓ₁ ↦ levelProp r ℓ₁) 0 0
      (Matrix.of fun (_ : Unit) ℓ₂ ↦ levelProp s ℓ₂))
  let Q_M := fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
    (fromBlocks (Matrix.of fun ℓ₁ (x : {b : R // b ≠ r₀}) ↦ anchorBasisVec (levelProp r) r₀ x ℓ₁)
      0 0 (Matrix.of fun ℓ₂ (y : {b : S // b ≠ s₀}) ↦ anchorBasisVec (levelProp s) s₀ y ℓ₂))
  have hB_basis : IsNullspaceBasis B Q_M :=
    (isNullspaceBasis_zero (M := Empty) (κ := Unit)).fromBlocks
      ((isNullspaceBasis_singleRow hr₀).fromBlocks (isNullspaceBasis_singleRow hs₀))
  have hker_iff (θ : TwoWayMainCoord R S → ℝ) : twoWayMainAbc r s *ᵥ θ = 0 ↔ B *ᵥ θ = 0 := by
    have hθ : θ = Sum.elim (θ ∘ Sum.inl)
        (Sum.elim (θ ∘ Sum.inr ∘ Sum.inl) (θ ∘ Sum.inr ∘ Sum.inr)) := by ext (⟨⟩ | (a | b)) <;> rfl
    rw [twoWayMainAbc_mulVec_eq_zero_iff]; conv_rhs => rw [hθ]
    simp [B, fromBlocks_mulVec, funext_iff, Sum.forall, Matrix.mulVec, dotProduct]
  have hQ : IsNullspaceBasis (twoWayMainAbc r s) Q_M :=
    ⟨hB_basis.1, mul_eq_zero_of_mulVec fun u ↦ (hker_iff _).mpr (hB_basis.mulVec_mulVec_eq_zero u),
      fun θ ↦ (hker_iff θ).trans (hB_basis.2.2 θ)⟩
  have hposR : 1 ≤ Fintype.card R := Fintype.card_pos
  have hposS : 1 ≤ Fintype.card S := Fintype.card_pos
  rw [(card_eq_nullspaceDim_of_isNullspaceBasis hQ).symm]
  simp only [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_unique]; omega
/-- Exact nullspace dimension `(|R| - 1) * (|S| - 1)` of `twoWayIntAbc r s` under nonempty cells. -/
theorem nullspaceDim_twoWayIntAbc (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    nullspaceDim (twoWayIntAbc r s) = (Fintype.card R - 1) * (Fintype.card S - 1) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›; obtain ⟨s₀⟩ := ‹Nonempty S›
  let Δ := {ℓ₁ : R // ℓ₁ ≠ r₀} × {ℓ₂ : S // ℓ₂ ≠ s₀}
  let oneR : R → ℝ := fun _ ↦ 1; let oneS : S → ℝ := fun _ ↦ 1
  let Q : Matrix (R × S) Δ ℝ := Matrix.of fun p q ↦
    (anchorBasisVec oneR r₀ q.1 p.1 * anchorBasisVec oneS s₀ q.2 p.2) / jointLevelProp r s p.1 p.2
  have hπ_ne (a : R) (b : S) : jointLevelProp r s a b ≠ 0 :=
    (jointLevelProp_pos_of_cells hcells a b).ne'
  have hker (u : Δ → ℝ) : twoWayIntAbc r s *ᵥ (Q *ᵥ u) = 0 := by
    rw [twoWayIntAbc_mulVec_eq_zero_iff_joint]; refine ⟨fun ℓ₁ ↦ ?_, fun ℓ₂ ↦ ?_⟩
    · simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun q _ ↦ sum_joint_div_anchor (hπ_ne ℓ₁) q.2 _ (u q)
    · simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      simpa only [mul_comm (anchorBasisVec oneR r₀ q.1 _) (anchorBasisVec oneS s₀ q.2 ℓ₂)] using
        sum_joint_div_anchor (fun ℓ₁ ↦ hπ_ne ℓ₁ ℓ₂) q.1 _ (u q)
  have heval (u : Δ → ℝ) (x : {ℓ₁ : R // ℓ₁ ≠ r₀}) (y : {ℓ₂ : S // ℓ₂ ≠ s₀}) :
      (Q *ᵥ u) (x.1, y.1) = u (x, y) / jointLevelProp r s x.1 y.1 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_eq_single x fun x' hx' ↦ Finset.sum_eq_zero fun y' _ ↦ by
        simp only [Q, Matrix.of_apply, anchorBasisVec_apply_sub, hx'.symm, ↓reduceIte, zero_mul,
          zero_div],
      Fintype.sum_eq_single y fun y' hy' ↦ by
        simp only [Q, Matrix.of_apply, anchorBasisVec_apply_sub, hy'.symm, ↓reduceIte, mul_zero,
          zero_div, zero_mul]]
    simp only [Q, Matrix.of_apply, anchorBasisVec_apply_sub, ↓reduceIte]; ring
  have hQ : IsNullspaceBasis (twoWayIntAbc r s) Q := by
    refine ⟨fun u v huv ↦ funext fun ⟨x, y⟩ ↦ ?_, mul_eq_zero_of_mulVec hker,
      fun γ ↦ ⟨fun hγ ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ hker u⟩⟩
    · have hxy := congrFun huv (x.1, y.1); rwa [heval, heval, div_left_inj₀ (hπ_ne x.1 y.1)] at hxy
    · let u : Δ → ℝ := fun q ↦ jointLevelProp r s q.1.1 q.2.1 * γ (q.1.1, q.2.1)
      obtain ⟨h₁, h₂⟩ := (twoWayIntAbc_mulVec_eq_zero_iff_joint r s γ).mp hγ
      obtain ⟨h₁', h₂'⟩ := (twoWayIntAbc_mulVec_eq_zero_iff_joint r s (Q *ᵥ u)).mp (hker u)
      have hoff (a : R) (b : S) (ha : a ≠ r₀) (hb : b ≠ s₀) : (Q *ᵥ u) (a, b) = γ (a, b) := by
        rw [heval u ⟨a, ha⟩ ⟨b, hb⟩]; exact mul_div_cancel_left₀ _ (hπ_ne a b)
      have hrow_ne (a : R) (ha : a ≠ r₀) (b : S) : (Q *ᵥ u) (a, b) = γ (a, b) :=
        congrFun (eq_of_sum_mul_eq_zero_and_eq_off (hπ_ne a s₀) (h₁' a) (h₁ a)
          fun b' hb' ↦ hoff a b' ha hb') b
      refine ⟨u, funext fun ⟨a, b⟩ ↦ ?_⟩; by_cases ha : a = r₀
      · subst ha; exact congrFun (eq_of_sum_mul_eq_zero_and_eq_off
          (w := fun a' ↦ jointLevelProp r s a' b) (hπ_ne a b) (h₂' b) (h₂ b)
          fun a' ha' ↦ hrow_ne a' ha' b) a
      · exact hrow_ne a ha b
  rw [(card_eq_nullspaceDim_of_isNullspaceBasis hQ).symm]; simp [Δ]
/-- Exact nullspace dimension `|R| * |S|` of `twoWayCatModAbc r s` under nonempty cells. -/
theorem nullspaceDim_twoWayCatModAbc (hcells : ∀ (ℓ₁ : R) (ℓ₂ : S), ∃ i : ι, r i = ℓ₁ ∧ s i = ℓ₂) :
    nullspaceDim (twoWayCatModAbc r s) = Fintype.card R * Fintype.card S := by
  rw [twoWayCatModAbc_def, nullspaceDim_fromBlocks, nullspaceDim_twoWayMainAbc hcells,
    nullspaceDim_twoWayIntAbc hcells]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Fintype.card_pos (α := R))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Fintype.card_pos (α := S))
  rw [ha, hb]; simp only [Nat.add_sub_cancel_left]
  rw [show 1 + a + (1 + b) - 1 = 1 + a + b by omega]; ring
/-- Two-way ANOVA estimation invariance under abundance-based constraints: when all joint cells are
nonempty, every main-effect OLS estimate coincides between the cat-modified and main-only models. -/
theorem thm_cat_cat_main_effects_invariant (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂)
    (y : ι → ℝ) : constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModAbc r s) y ∘
      Sum.inl = constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainAbc r s) y :=
  constrainedOlsEstimate_twoBlock_orthog_inl (twoWayCatMod_isConstrainedIdentifiable hcells)
    (fun _ hγ ↦ twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero r s hγ) y
/-- Two-way ANOVA OLS intercept invariance $\hat{\alpha}_0 = \hat{\alpha}_0^M$ under ABCs. -/
theorem thm_cat_cat_intercept_invariant (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂) (y : ι → ℝ) :
    constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModAbc r s) y (Sum.inl (Sum.inl ())) =
      constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainAbc r s) y (Sum.inl ()) :=
  congrFun (thm_cat_cat_main_effects_invariant hcells y) (Sum.inl ())
/-- First-factor OLS main-effect invariance $\hat{\beta}_{1, \ell_1} = \hat{\beta}_{1, \ell_1}^M$
in two-way ANOVA under ABCs. -/
theorem thm_cat_cat_first_factor_invariant (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂)
    (y : ι → ℝ) (ℓ₁ : R) : constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModAbc r s) y
      (Sum.inl (Sum.inr (Sum.inl ℓ₁))) =
      constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainAbc r s) y (Sum.inr (Sum.inl ℓ₁)) :=
  congrFun (thm_cat_cat_main_effects_invariant hcells y) (Sum.inr (Sum.inl ℓ₁))
/-- Second-factor OLS main-effect invariance $\hat{\beta}_{2, \ell_2} = \hat{\beta}_{2, \ell_2}^M$
in two-way ANOVA under ABCs. -/
theorem thm_cat_cat_second_factor_invariant (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂)
    (y : ι → ℝ) (ℓ₂ : S) : constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModAbc r s) y
      (Sum.inl (Sum.inr (Sum.inr ℓ₂))) =
      constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainAbc r s) y (Sum.inr (Sum.inr ℓ₂)) :=
  congrFun (thm_cat_cat_main_effects_invariant hcells y) (Sum.inr (Sum.inr ℓ₂))
/-- Top-left main-effect covariance-factor block invariance under two-way ANOVA ABCs. -/
theorem twoWay_abc_covFactor_toBlocks₁₁ (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂) :
    (constrainedOlsCovFactor (twoWayCatModDesign r s) (twoWayCatModAbc r s)).toBlocks₁₁ =
      constrainedOlsCovFactor (twoWayMainDesign r s) (twoWayMainAbc r s) :=
  constrainedOlsCovFactor_twoBlock_orthog_toBlocks₁₁ (twoWayCatMod_isConstrainedIdentifiable hcells)
    (fun _ hγ ↦ twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero r s hγ)
/-- Two-way ANOVA main-effect standard-error dominance under abundance-based constraints whenever
the cat-modified residual-variance estimate satisfies `S_sq ≤ S_M_sq`. -/
theorem thm_cat_cat_se_le (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂) {S_sq S_M_sq : ℝ}
    (hrv : S_sq ≤ S_M_sq) (θ_M : TwoWayMainCoord R S) :
    constrainedOlsSE (twoWayCatModDesign r s) (twoWayCatModAbc r s) S_sq (Sum.inl θ_M) ≤
      constrainedOlsSE (twoWayMainDesign r s) (twoWayMainAbc r s) S_M_sq θ_M :=
  constrainedOlsSE_twoBlock_orthog_inl_le (twoWayCatMod_isConstrainedIdentifiable hcells)
    (fun _ hγ ↦ twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero r s hγ) hrv θ_M
/-- Strict two-way ANOVA main-effect SE reduction under ABCs when `0 ≤ S_sq < S_M_sq` and the
main-effect variance factor is positive. -/
theorem thm_cat_cat_se_lt (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂) {S_sq S_M_sq : ℝ}
    (hS₀ : 0 ≤ S_sq) (hrv : S_sq < S_M_sq) {θ_M : TwoWayMainCoord R S}
    (hcov : 0 < constrainedOlsCovFactor (twoWayMainDesign r s) (twoWayMainAbc r s) θ_M θ_M) :
    constrainedOlsSE (twoWayCatModDesign r s) (twoWayCatModAbc r s) S_sq (Sum.inl θ_M) <
      constrainedOlsSE (twoWayMainDesign r s) (twoWayMainAbc r s) S_M_sq θ_M :=
  constrainedOlsSE_twoBlock_orthog_inl_lt (twoWayCatMod_isConstrainedIdentifiable hcells)
    (fun _ hγ ↦ twoWayMainDesign_transpose_mulVec_pairIndicator_eq_zero r s hγ) hS₀ hrv hcov
/-- Unconditional two-way ANOVA main-effect SE dominance under `mleResidualVar`. -/
theorem thm_cat_cat_se_mle_le (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂) (y : ι → ℝ)
    (θ_M : TwoWayMainCoord R S) :
    constrainedOlsSE (twoWayCatModDesign r s) (twoWayCatModAbc r s)
        (mleResidualVar (twoWayCatModDesign r s) (twoWayCatModAbc r s) y) (Sum.inl θ_M) ≤
      constrainedOlsSE (twoWayMainDesign r s) (twoWayMainAbc r s)
        (mleResidualVar (twoWayMainDesign r s) (twoWayMainAbc r s) y) θ_M :=
  thm_cat_cat_se_le hcells
    (mleResidualVar_twoBlock_le (twoWayCatMod_isConstrainedIdentifiable hcells) y) θ_M
/-- Two-way ANOVA SE dominance under `unbiasedResidualVar` when residual degrees of freedom are
positive and `adjustedR2` does not decrease. -/
theorem thm_cat_cat_se_unbiased_le (hcells : ∀ ℓ₁ ℓ₂, ∃ i, r i = ℓ₁ ∧ s i = ℓ₂)
    (hdf : Fintype.card R * Fintype.card S < Fintype.card ι) {y : ι → ℝ} (htss : 0 < olsTSS y)
    (hadj : adjustedR2 (twoWayMainDesign r s) (twoWayMainAbc r s) y ≤
      adjustedR2 (twoWayCatModDesign r s) (twoWayCatModAbc r s) y) (θ_M : TwoWayMainCoord R S) :
    constrainedOlsSE (twoWayCatModDesign r s) (twoWayCatModAbc r s)
        (unbiasedResidualVar (twoWayCatModDesign r s) (twoWayCatModAbc r s) y) (Sum.inl θ_M) ≤
      constrainedOlsSE (twoWayMainDesign r s) (twoWayMainAbc r s)
        (unbiasedResidualVar (twoWayMainDesign r s) (twoWayMainAbc r s) y) θ_M := by
  have hdf_full : nullspaceDim (twoWayCatModAbc r s) < Fintype.card ι := by
    rwa [nullspaceDim_twoWayCatModAbc hcells]
  have hdf_M : nullspaceDim (twoWayMainAbc r s) < Fintype.card ι := by
    have hle : nullspaceDim (twoWayMainAbc r s) ≤ nullspaceDim (twoWayCatModAbc r s) := by
      rw [twoWayCatModAbc_def, nullspaceDim_fromBlocks]; exact Nat.le_add_right _ _
    exact lt_of_le_of_lt hle hdf_full
  have hpos : 0 < Fintype.card R * Fintype.card S := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  exact thm_cat_cat_se_le hcells ((unbiasedResidualVar_le_iff_adjustedR2_le
    (twoWayCatModDesign r s) (twoWayCatModAbc r s) (twoWayMainDesign r s) (twoWayMainAbc r s)
    hdf_full hdf_M (by omega) htss).mpr hadj) θ_M
end TwoWayInvarianceAndSE
/-! ### Section 4: Unbalanced Two-Way ANOVA Non-Vacuity, Strict SE Reduction, and RGE Contrast -/
private def exR : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]
private def exS : Fin 8 → Fin 2 := ![0, 0, 0, 1, 0, 1, 1, 1]
private def exY : Fin 8 → ℝ := ![3, 1, 2, -8, -12, 10, 10, 10]
private def exAbc : TwoWayCatModCoord (Fin 2) (Fin 2) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 2) (Sum.elim ![-1, 1] ![-3, 3]))
    (fun p ↦ if p.1 = p.2 then 4 else -12)
private def exRgeM : TwoWayMainCoord (Fin 2) (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ -2) (Sum.elim ![0, 2] ![0, 6])
private def exRgeC : TwoWayCatModCoord (Fin 2) (Fin 2) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 2) (Sum.elim ![0, -14] ![0, -10]))
    (fun p ↦ if p.1 = 1 ∧ p.2 = 1 then 32 else 0)
private lemma exCells : ∀ ℓ₁ ℓ₂ : Fin 2, ∃ i : Fin 8, exR i = ℓ₁ ∧ exS i = ℓ₂ := by decide
private lemma exJointProp (a b : Fin 2) :
    jointLevelProp exR exS a b = if a = b then 3 / 8 else 1 / 8 := by
  fin_cases a <;> fin_cases b <;>
    simp [-Finset.sum_boole, jointLevelProp_apply, Finset.card_filter, Fin.sum_univ_eight, exR, exS]
/-- **Concrete unbalanced two-way ANOVA non-vacuity, strict SE reduction, and RGE contrast**:
correlated binary factors `r, s : Fin 8 → Fin 2` (cell counts `3, 1, 1, 3`) and response `y`
witness `0 < S_sq < S_M_sq`, ABC main-effect invariance with strict SE reduction on every main
coordinate, and RGE shift `+2 ≠ -14` on `β₁ 1`. -/
theorem twoWay_abc_nonvacuity_and_rge_contrast :
    ∃ (r s : Fin 8 → Fin 2) (y : Fin 8 → ℝ),
      (∀ ℓ₁ ℓ₂ : Fin 2, ∃ i : Fin 8, r i = ℓ₁ ∧ s i = ℓ₂) ∧
      nullspaceDim (twoWayMainAbc r s) = 3 ∧ nullspaceDim (twoWayCatModAbc r s) = 4 ∧
      0 < unbiasedResidualVar (twoWayCatModDesign r s) (twoWayCatModAbc r s) y ∧
      unbiasedResidualVar (twoWayCatModDesign r s) (twoWayCatModAbc r s) y <
        unbiasedResidualVar (twoWayMainDesign r s) (twoWayMainAbc r s) y ∧
      constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModAbc r s) y ∘ Sum.inl =
        constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainAbc r s) y ∧
      (∀ j : TwoWayMainCoord (Fin 2) (Fin 2),
        constrainedOlsSE (twoWayCatModDesign r s) (twoWayCatModAbc r s)
            (unbiasedResidualVar (twoWayCatModDesign r s) (twoWayCatModAbc r s) y) (Sum.inl j) <
          constrainedOlsSE (twoWayMainDesign r s) (twoWayMainAbc r s)
            (unbiasedResidualVar (twoWayMainDesign r s) (twoWayMainAbc r s) y) j) ∧
      constrainedOlsEstimate (twoWayMainDesign r s) (twoWayMainRge 0 0) y (Sum.inr (Sum.inl 1)) ≠
        constrainedOlsEstimate (twoWayCatModDesign r s) (twoWayCatModRge 0 0) y
          (Sum.inl (Sum.inr (Sum.inl 1))) := by
  let X_M := twoWayMainDesign exR exS; let A_M := twoWayMainAbc exR exS
  let X := twoWayCatModDesign exR exS; let A := twoWayCatModAbc exR exS
  have hker_abc : A *ᵥ exAbc = 0 := by
    rw [twoWayCatModAbc_mulVec_eq_zero_iff, twoWayMainAbc_mulVec_eq_zero_iff,
      twoWayIntAbc_mulVec_eq_zero_iff_joint]
    refine ⟨⟨?_, ?_⟩, ⟨fun ℓ₁ ↦ ?_, fun ℓ₂ ↦ ?_⟩⟩
    · simp_rw [← sum_jointLevelProp_right exR exS, exJointProp]; simp [Fin.sum_univ_two, exAbc]
      norm_num
    · simp_rw [← sum_jointLevelProp_left exR exS, exJointProp]; simp [Fin.sum_univ_two, exAbc]
      norm_num
    · fin_cases ℓ₁ <;> (simp_rw [exJointProp]; simp [Fin.sum_univ_two, exAbc]; norm_num)
    · fin_cases ℓ₂ <;> (simp_rw [exJointProp]; simp [Fin.sum_univ_two, exAbc]; norm_num)
  have hres_cat : exY - X *ᵥ exAbc = ![1, -1, 0, 0, 0, 0, 0, 0] := by
    ext i; (fin_cases i <;> simp [X, exY, exR, exS, exAbc, twoWayCatModReg_apply]) <;> norm_num
  have hnorm_cat : Xᵀ *ᵥ (exY - X *ᵥ exAbc) = 0 := by
    rw [hres_cat]; ext ((⟨⟩ | (ℓ₁ | ℓ₂)) | ⟨ℓ₁, ℓ₂⟩) <;> (try fin_cases ℓ₁) <;> (try fin_cases ℓ₂)
      <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, twoWayCatModDesign_def, exR, exS]
  have hest_abc_cat : constrainedOlsEstimate X A exY = exAbc :=
    constrainedOlsEstimate_eq_of_normalEq
      (twoWayCatMod_isConstrainedIdentifiable exCells) hker_abc hnorm_cat
  have hest_abc_main : constrainedOlsEstimate X_M A_M exY = exAbc ∘ Sum.inl := by
    rw [← thm_cat_cat_main_effects_invariant exCells exY, hest_abc_cat]
  have hrss_cat : constrainedRSS X A exY = 2 := by
    have h : constrainedOlsResidual X A exY = ![1, -1, 0, 0, 0, 0, 0, 0] :=
      funext fun i ↦ by simpa [hest_abc_cat] using congrFun hres_cat i
    rw [constrainedRSS_apply, h]; simp [Fin.sum_univ_eight]; norm_num
  have hvar_cat : unbiasedResidualVar X A exY = 1 / 2 := by
    rw [unbiasedResidualVar_apply, hrss_cat, nullspaceDim_twoWayCatModAbc exCells]; norm_num
  have hres_main : exY - X_M *ᵥ (exAbc ∘ Sum.inl) = ![5, 3, 4, -12, -12, 4, 4, 4] := by
    ext i; (fin_cases i <;> simp [X_M, exY, exR, exS, exAbc, twoWayMainReg_apply]) <;> norm_num
  have hrss_main : constrainedRSS X_M A_M exY = 386 := by
    have h : constrainedOlsResidual X_M A_M exY = ![5, 3, 4, -12, -12, 4, 4, 4] :=
      funext fun i ↦ by simpa [hest_abc_main] using congrFun hres_main i
    rw [constrainedRSS_apply, h]; simp [Fin.sum_univ_eight]; norm_num
  have hvar_main : unbiasedResidualVar X_M A_M exY = 386 / 5 := by
    rw [unbiasedResidualVar_apply, hrss_main, nullspaceDim_twoWayMainAbc exCells]; norm_num
  refine ⟨exR, exS, exY, exCells, by simpa using nullspaceDim_twoWayMainAbc exCells,
    by simpa using nullspaceDim_twoWayCatModAbc exCells, by rw [hvar_cat]; norm_num,
    by rw [hvar_cat, hvar_main]; norm_num, thm_cat_cat_main_effects_invariant exCells exY,
    fun j ↦ ?_, ?_⟩
  · have hj_ne : constrainedOlsEstimate X_M A_M exY j ≠ 0 := by
      rw [hest_abc_main]; rcases j with ⟨⟩ | (ℓ₁ | ℓ₂) <;> (try fin_cases ℓ₁) <;>
        (try fin_cases ℓ₂) <;> simp [exAbc]
    exact thm_cat_cat_se_lt exCells (by rw [hvar_cat]; norm_num)
      (by rw [hvar_cat, hvar_main]; norm_num)
      (constrainedOlsCovFactor_diag_pos_of_estimate_ne_zero hj_ne)
  · have hest_rge_main : constrainedOlsEstimate X_M (twoWayMainRge 0 0) exY = exRgeM := by
      refine constrainedOlsEstimate_eq_of_normalEq
        (twoWayMainRge_isConstrainedIdentifiable 0 0 exCells)
        (by rw [twoWayMainRge_mulVec_eq_zero_iff]; simp [exRgeM]) ?_
      have hfit : X_M *ᵥ exRgeM = X_M *ᵥ (exAbc ∘ Sum.inl) := by
        ext i; (fin_cases i <;> simp [X_M, exR, exS, exRgeM, exAbc, twoWayMainReg_apply]) <;>
          norm_num
      rw [hfit, hres_main]; (ext (⟨⟩ | (ℓ₁ | ℓ₂)) <;> (try fin_cases ℓ₁) <;> (try fin_cases ℓ₂) <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exR, exS]) <;> norm_num
    have hest_rge_cat : constrainedOlsEstimate X (twoWayCatModRge 0 0) exY = exRgeC := by
      refine constrainedOlsEstimate_eq_of_normalEq
        (twoWayCatModRge_isConstrainedIdentifiable 0 0 exCells) ?_ ?_
      · rw [twoWayCatModRge_mulVec_eq_zero_iff, isRefGroupTwoWay_iff]
        exact ⟨rfl, rfl, fun ℓ₂ ↦ by fin_cases ℓ₂ <;> simp [exRgeC],
          fun ℓ₁ ↦ by fin_cases ℓ₁ <;> simp [exRgeC]⟩
      · have hfit : X *ᵥ exRgeC = X *ᵥ exAbc := by
          ext i; (fin_cases i <;> simp [X, exR, exS, exRgeC, exAbc, twoWayCatModReg_apply]) <;>
            norm_num
        rwa [hfit]
    rw [hest_rge_main, hest_rge_cat]; simp [exRgeM, exRgeC]; norm_num
end Papers.arxiv_2408_00618
