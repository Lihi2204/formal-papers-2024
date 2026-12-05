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
public import Papers.arxiv_2408_00618.CategoricalInvariance
public import Papers.arxiv_2408_00618.ContinuousInvariance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-!
# Continuous-Covariate Standard-Error Dominance, Balanced Symmetry, and ANCOVA Non-Vacuity
Section 3.2 (Theorem 7 and multivariable standard-error dominance extensions), Section 5 balanced
two-level categorical symmetry, Appendix A Frisch--Waugh--Lovell standard-error proofs, and
unbalanced ANCOVA non-vacuity with RGE/STZ contrast for Daniel R. Kowal, *Facilitating
heterogeneous effect estimation via statistically efficient categorical modifiers*
(`arXiv:2408.00618v1`), formalized under standard Lean axioms.
## Main declarations
`constrainedOlsCovFactor_twoBlock_unconstrained_diag_pos`, `constrainedRSS_threeBlock_le`,
`mleResidualVar_threeBlock_le`, `constrainedRSS_ancova_le`, `mleResidualVar_ancova_le`,
`constrainedRSS_multivarFull_le`, `mleResidualVar_multivarFull_le`,
`constrainedRSS_multivarLocal_le`, `mleResidualVar_multivarLocal_le`, `nullspaceDim_catAbcRow`,
`nullspaceDim_ancovaMainAbc`, `nullspaceDim_ancovaCatModAbc`, `ancovaMain_slope_se_eq`,
`ancovaCatMod_slope_se_eq`, `ancova_slope_se_ratio_eq`, `thm_se_ancova_slope_le`,
`thm_se_ancova_slope_lt`, `thm_se_ancova_slope_mle_le`, `thm_se_ancova_slope_unbiased_le`,
`thm_int_full_se_le`, `thm_int_full_se_mle_le`, `thm_int_full_se_unbiased_le`,
`thm_int_local_se_le`, `thm_int_local_se_mle_le`, `thm_int_local_se_unbiased_le`,
`ancovaCatMod_balanced_symmetry`, `ancovaCatMod_balanced_main_neg`,
`ancovaCatMod_balanced_int_neg`, `ancovaCatMod_balanced_main_se_eq`,
`ancovaCatMod_balanced_int_se_eq`, `ancovaMainStz`, `ancovaCatModStz`, `ancovaMainRge`,
`ancovaCatModRge`, `ancovaCatModRge_isConstrainedIdentifiable`,
`ancovaMainRge_isConstrainedIdentifiable`, `ancovaCatModStz_isConstrainedIdentifiable`,
`ancovaMainStz_isConstrainedIdentifiable`, `ancova_abc_nonvacuity_and_rge_stz_contrast`.
## Source correspondence (`main.tex`, `arXiv:2408.00618v1`)
`\label{rv}`, `\label{eq-v}`, `\label{thm-se}`, `\label{thm-int-full}`, `\label{thm-int-local}`,
`\label{sec-app}`.
## Formalization notes
None. -/
@[expose] public section
namespace Papers.arxiv_2408_00618
open ProbabilityTheory
open scoped Matrix
open Matrix (fromCols fromBlocks mulVec mulVec_mulVec zero_mulVec mulVec_zero fromBlocks_mulVec
  fromCols_mulVec fromCols_mulVec_sumElim)
/-! ### Section 1: Three-Block Nested RSS, MLE Residual Variance, and ANCOVA Degrees of Freedom -/
private lemma constrainedRSS_le_of_ker_embed {ι M₁ Θ₁ M₂ Θ₂ : Type*} [Fintype ι] [Fintype Θ₁]
    [DecidableEq Θ₁] [Fintype Θ₂] [DecidableEq Θ₂] {X₁ : Matrix ι Θ₁ ℝ} {A₁ : Matrix M₁ Θ₁ ℝ}
    {X₂ : Matrix ι Θ₂ ℝ} {A₂ : Matrix M₂ Θ₂ ℝ} (hId : IsConstrainedIdentifiable X₂ A₂)
    (f : (Θ₁ → ℝ) → (Θ₂ → ℝ)) (hf : ∀ θ, A₁ *ᵥ θ = 0 → A₂ *ᵥ f θ = 0 ∧ X₂ *ᵥ f θ = X₁ *ᵥ θ)
    (y : ι → ℝ) : constrainedRSS X₂ A₂ y ≤ constrainedRSS X₁ A₁ y := by
  obtain ⟨hA, hX⟩ := hf _ (mulVec_constrainedOlsEstimate_eq_zero X₁ A₁ y)
  have hmin : olsObjective X₂ y (constrainedOlsEstimate X₂ A₂ y) ≤
      olsObjective X₂ y (f (constrainedOlsEstimate X₁ A₁ y)) :=
    ((isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId y _).mpr rfl).2 hA
  simpa only [olsObjective_apply, hX, ← constrainedOlsResidual_apply, ← constrainedRSS_apply]
    using hmin
section ThreeBlockNestedRSS
variable {ι κ_star M_star M₀ Θ₀ M₁ Θ₁ : Type*} [Fintype ι] [Fintype κ_star] [DecidableEq κ_star]
  [Fintype Θ₀] [DecidableEq Θ₀]
/-- Positivity of unconstrained first-block diagonal covariance factors under identifiability. -/
theorem constrainedOlsCovFactor_twoBlock_unconstrained_diag_pos {X_star : Matrix ι κ_star ℝ}
    {X₀ : Matrix ι Θ₀ ℝ} {A₀ : Matrix M₀ Θ₀ ℝ} (hId : IsConstrainedIdentifiable (fromCols X_star X₀)
      (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀)) (j : κ_star) : 0 < constrainedOlsCovFactor
      (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) (.inl j) (.inl j) := by
  let Q := fromBlocks (1 : Matrix κ_star κ_star ℝ) 0 0 (nullspaceBasisMatrix A₀)
  have hQ : IsNullspaceBasis (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) Q :=
    isNullspaceBasis_zero.fromBlocks (isNullspaceBasis_nullspaceBasisMatrix A₀)
  let G := gramMatrix (fromCols X_star X₀ * Q)
  have hG : IsUnit G.det := (isConstrainedIdentifiable_iff_isUnit_det hQ).mp hId
  have hpd : G⁻¹.PosDef := Matrix.posDef_inv_iff.mpr
    (((gramMatrix_posSemidef (fromCols X_star X₀ * Q)).posDef_iff_det_ne_zero).mpr hG.ne_zero)
  let w : κ_star ⊕ Fin (nullspaceDim A₀) → ℝ := fun d ↦ Q (.inl j) d
  have hquad : star w ⬝ᵥ (G⁻¹ *ᵥ w) = constrainedOlsCovFactor (fromCols X_star X₀)
      (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) (.inl j) (.inl j) := by
    rw [constrainedOlsCovFactor_eq_of_isNullspaceBasis hQ hId]
    simp only [w, Q, G, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, star_trivial,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  exact hquad ▸ hpd.dotProduct_mulVec_pos fun h0 ↦ by simpa [w, Q] using congrFun h0 (.inl j)
variable [Fintype Θ₁] [DecidableEq Θ₁]
/-- Nested constrained RSS dominance for a three-block linearly constrained model. -/
theorem constrainedRSS_threeBlock_le {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ}
    {A₀ : Matrix M₀ Θ₀ ℝ} {X₁ : Matrix ι Θ₁ ℝ} {A₁ : Matrix M₁ Θ₁ ℝ} (hId :
    IsConstrainedIdentifiable (fromCols X_star (fromCols X₀ X₁))
      (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁))) (y : ι → ℝ) :
    constrainedRSS (fromCols X_star (fromCols X₀ X₁))
        (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)) y ≤
      constrainedRSS (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) y := by
  refine constrainedRSS_le_of_ker_embed hId
    (fun θ ↦ Sum.elim (θ ∘ Sum.inl) (Sum.elim (θ ∘ Sum.inr) 0)) (fun θ hθ ↦ ⟨?_, ?_⟩) y
  · have hA₀ : A₀ *ᵥ (θ ∘ Sum.inr) = 0 := funext fun m ↦ by
      simpa [fromBlocks_mulVec] using congrFun hθ (.inr m)
    rw [fromBlocks_mulVec, fromBlocks_mulVec]; simp [hA₀]
  · rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, mulVec_zero, add_zero, ← fromCols_mulVec]
/-- Unconditional MLE residual-variance dominance for a three-block constrained model. -/
theorem mleResidualVar_threeBlock_le {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ}
    {A₀ : Matrix M₀ Θ₀ ℝ} {X₁ : Matrix ι Θ₁ ℝ} {A₁ : Matrix M₁ Θ₁ ℝ} (hId :
    IsConstrainedIdentifiable (fromCols X_star (fromCols X₀ X₁))
      (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁))) (y : ι → ℝ) :
    mleResidualVar (fromCols X_star (fromCols X₀ X₁))
        (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)) y ≤
      mleResidualVar (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) y :=
  div_le_div_of_nonneg_right (constrainedRSS_threeBlock_le hId y) (Nat.cast_nonneg _)
end ThreeBlockNestedRSS
section ContinuousNestedRSS
variable {ι J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
/-- Nested constrained RSS dominance for the cat-modified ANCOVA model over the main-only model. -/
theorem constrainedRSS_ancova_le {x : ι → ℝ} {r : ι → R} (hId : IsConstrainedIdentifiable
    (ancovaCatModDesign x r) (ancovaCatModAbc r)) (y : ι → ℝ) : constrainedRSS
    (ancovaCatModDesign x r) (ancovaCatModAbc r) y ≤
      constrainedRSS (ancovaMainDesign x r) (ancovaMainAbc r) y :=
  constrainedRSS_threeBlock_le hId y
/-- Unconditional MLE residual-variance dominance for the cat-modified ANCOVA model. -/
theorem mleResidualVar_ancova_le {x : ι → ℝ} {r : ι → R} (hId : IsConstrainedIdentifiable
    (ancovaCatModDesign x r) (ancovaCatModAbc r)) (y : ι → ℝ) : mleResidualVar
    (ancovaCatModDesign x r) (ancovaCatModAbc r) y ≤
      mleResidualVar (ancovaMainDesign x r) (ancovaMainAbc r) y :=
  mleResidualVar_threeBlock_le hId y
variable [Fintype J] [DecidableEq J]
/-- Nested constrained RSS dominance for the multivariable full cat-modified model. -/
theorem constrainedRSS_multivarFull_le {X : Matrix ι J ℝ} {r : ι → R} (hId :
    IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r)) (y : ι → ℝ) :
    constrainedRSS (multivarFullDesign X r) (multivarFullAbc r) y ≤
      constrainedRSS (multivarMainDesign X r) (multivarMainAbc r) y :=
  constrainedRSS_threeBlock_le hId y
/-- Unconditional MLE residual-variance dominance for the multivariable full cat-modified model. -/
theorem mleResidualVar_multivarFull_le {X : Matrix ι J ℝ} {r : ι → R} (hId :
    IsConstrainedIdentifiable (multivarFullDesign X r) (multivarFullAbc r)) (y : ι → ℝ) :
    mleResidualVar (multivarFullDesign X r) (multivarFullAbc r) y ≤
      mleResidualVar (multivarMainDesign X r) (multivarMainAbc r) y :=
  mleResidualVar_threeBlock_le hId y
/-- Nested constrained RSS dominance for the multivariable local cat-modified model at `j₀`. -/
theorem constrainedRSS_multivarLocal_le {X : Matrix ι J ℝ} {j₀ : J} {r : ι → R} (hId :
    IsConstrainedIdentifiable (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (y : ι → ℝ) :
    constrainedRSS (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) y ≤
      constrainedRSS (multivarMainDesign X r) (multivarMainAbc r) y := by
  refine (constrainedRSS_threeBlock_le hId y).trans ?_
  let e := multivarLocalRedEquiv (R := R) j₀
  refine constrainedRSS_le_of_ker_embed (isConstrainedIdentifiable_threeBlock_drop hId)
    (· ∘ e) (fun θ hθ ↦ ⟨?_, funext fun i ↦ ?_⟩) y
  · have hcat : catInterceptAbc r *ᵥ (θ ∘ Sum.inr) = 0 :=
      (catInterceptAbc_mulVec_eq_zero_iff r _).mpr ((multivarMainAbc_mulVec_eq_zero_iff r θ).mp hθ)
    have heq : (((θ ∘ e) ∘ Sum.inr) ∘ Sum.inr) = θ ∘ Sum.inr := funext fun | .inl () | .inr _ => rfl
    rw [fromBlocks_mulVec, zero_mulVec]; ext (m | m); · exact isEmptyElim m
    simp only [zero_mulVec, zero_add, Sum.elim_inr, Pi.zero_apply]
    change (fromBlocks (0 : Matrix (Fin 0) {j : J // j ≠ j₀} ℝ) 0 0 (catInterceptAbc r) *ᵥ
      ((θ ∘ e) ∘ Sum.inr)) m = 0
    rw [fromBlocks_mulVec, zero_mulVec]; rcases m with m | m; · exact isEmptyElim m
    simp only [zero_mulVec, zero_add, Sum.elim_inr, heq]; exact congrFun hcat m
  · rw [mulVec, mulVec, dotProduct, dotProduct, ← Equiv.sum_comp e]
    exact (Finset.sum_congr rfl fun k _ ↦ by rcases k with ⟨⟩ | ⟨_, _⟩ | _ <;> rfl).symm
/-- Unconditional MLE residual-variance dominance for the multivariable local cat-modified model. -/
theorem mleResidualVar_multivarLocal_le {X : Matrix ι J ℝ} {j₀ : J} {r : ι → R} (hId :
    IsConstrainedIdentifiable (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (y : ι → ℝ) :
    mleResidualVar (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) y ≤
      mleResidualVar (multivarMainDesign X r) (multivarMainAbc r) y :=
  div_le_div_of_nonneg_right (constrainedRSS_multivarLocal_le hId y) (Nat.cast_nonneg _)
end ContinuousNestedRSS
private lemma nullspaceDim_zero_mat (M κ : Type*) [Fintype κ] [DecidableEq κ] :
    nullspaceDim (0 : Matrix M κ ℝ) = Fintype.card κ :=
  (card_eq_nullspaceDim_of_isNullspaceBasis (isNullspaceBasis_zero (M := M) (κ := κ))).symm
private noncomputable def singleRowBasis {R : Type*} [DecidableEq R] (w : R → ℝ) (r₀ : R) :
    Matrix R {ℓ : R // ℓ ≠ r₀} ℝ :=
  Matrix.of fun ℓ x ↦ if ℓ = r₀ then -w x.1 / w r₀ else if ℓ = x.1 then 1 else 0
private lemma isNullspaceBasis_of_singleRow {R : Type*} [Fintype R] [DecidableEq R] {w : R → ℝ}
    {r₀ : R} (hw₀ : w r₀ ≠ 0) {A : Matrix Unit R ℝ} (hA : ∀ ℓ, A () ℓ = w ℓ) :
    IsNullspaceBasis A (singleRowBasis w r₀) := by
  let Q := singleRowBasis w r₀
  have hcol (x : {ℓ : R // ℓ ≠ r₀}) : ∑ ℓ : R, w ℓ * Q ℓ x = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have h0 : w r₀ * Q r₀ x = -w x.1 := by
      simp only [Q, singleRowBasis, Matrix.of_apply, ↓reduceIte]; field_simp
    have her : ∑ ℓ ∈ Finset.univ.erase r₀, w ℓ * Q ℓ x = w x.1 := by
      rw [Finset.sum_eq_single x.1 (fun ℓ hℓ hℓx ↦ by
        simp [Q, singleRowBasis, Finset.ne_of_mem_erase hℓ, hℓx])
        (fun hx ↦ False.elim (hx (Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)))]
      simp [Q, singleRowBasis, x.2]
    linarith
  have hAQ : A * Q = 0 := Matrix.ext fun ⟨⟩ x ↦ by simpa [Matrix.mul_apply, hA] using hcol x
  have heval (u : {ℓ : R // ℓ ≠ r₀} → ℝ) (x : {ℓ : R // ℓ ≠ r₀}) : (Q *ᵥ u) x.1 = u x := by
    simp only [Q, singleRowBasis, Matrix.of_apply, mulVec, dotProduct, x.2, ↓reduceIte,
      Subtype.coe_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  refine ⟨fun u v huv ↦ funext fun x ↦ ?_, hAQ,
    fun θ ↦ ⟨fun hθ ↦ ?_, fun ⟨u, hu⟩ ↦ by rw [← hu, mulVec_mulVec, hAQ, zero_mulVec]⟩⟩
  · have hx := congrFun huv x.1; rwa [heval, heval] at hx
  · let u : {ℓ : R // ℓ ≠ r₀} → ℝ := fun x ↦ θ x.1
    have hQu : ∑ ℓ : R, w ℓ * (Q *ᵥ u) ℓ = 0 := by
      have h0 : A *ᵥ (Q *ᵥ u) = 0 := by rw [mulVec_mulVec, hAQ, zero_mulVec]
      simpa only [mulVec, dotProduct, hA, Pi.zero_apply] using congrFun h0 ()
    have hθw : ∑ ℓ : R, w ℓ * θ ℓ = 0 := by
      simpa only [mulVec, dotProduct, hA, Pi.zero_apply] using congrFun hθ ()
    refine ⟨u, funext fun ℓ ↦ ?_⟩; by_cases hℓ : ℓ = r₀
    · subst hℓ; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)] at hQu hθw
      have heq : ∑ b ∈ Finset.univ.erase ℓ, w b * (Q *ᵥ u) b =
          ∑ b ∈ Finset.univ.erase ℓ, w b * θ b := Finset.sum_congr rfl fun b hb ↦ by
        rw [heval u ⟨b, Finset.ne_of_mem_erase hb⟩]
      exact mul_left_cancel₀ hw₀ (by linarith)
    · exact heval u ⟨ℓ, hℓ⟩
section AncovaDegreesOfFreedom
variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R] [Nonempty ι]
/-- Exact nullspace dimension `|R| - 1` of `catAbcRow r` on any nonempty sample. -/
theorem nullspaceDim_catAbcRow (r : ι → R) : nullspaceDim (catAbcRow r) = Fintype.card R - 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr₀ : levelProp r (r i₀) ≠ 0 := ne_of_gt <| div_pos
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
    (Nat.cast_pos.mpr Fintype.card_pos)
  rw [(card_eq_nullspaceDim_of_isNullspaceBasis
    (isNullspaceBasis_of_singleRow hr₀ (catAbcRow_apply r ()))).symm, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
/-- Exact nullspace dimension `|R| + 1` of `ancovaMainAbc r` on any nonempty sample. -/
theorem nullspaceDim_ancovaMainAbc (r : ι → R) :
    nullspaceDim (ancovaMainAbc r) = Fintype.card R + 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hpos : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨r i₀⟩
  change nullspaceDim (fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0
    (fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (catAbcRow r))) = _
  rw [nullspaceDim_fromBlocks, nullspaceDim_fromBlocks, nullspaceDim_zero_mat,
    nullspaceDim_catAbcRow r, Fintype.card_unique]; omega
/-- Exact nullspace dimension `2 * |R|` of `ancovaCatModAbc r` on any nonempty sample. -/
theorem nullspaceDim_ancovaCatModAbc (r : ι → R) :
    nullspaceDim (ancovaCatModAbc r) = 2 * Fintype.card R := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hpos : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨r i₀⟩
  change nullspaceDim (fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0
    (fromBlocks (fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (catAbcRow r)) 0 0 (catAbcRow r))) = _
  rw [nullspaceDim_fromBlocks, nullspaceDim_fromBlocks, nullspaceDim_fromBlocks,
    nullspaceDim_zero_mat, nullspaceDim_catAbcRow r, Fintype.card_unique]; omega
end AncovaDegreesOfFreedom
/-! ### Section 2: ANCOVA Main-Slope Standard Error Dominance (`\label{thm-se}`) -/
section AncovaSlopeSE
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Nonempty R]
  {x : ι → ℝ} {r : ι → R}
/-- Closed-form Frisch--Waugh--Lovell formula for the main-only ANCOVA slope standard error. -/
theorem ancovaMain_slope_se_eq (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) {S_M_sq : ℝ} (hS_M : 0 ≤ S_M_sq) : constrainedOlsSE (ancovaMainDesign x r)
    (ancovaMainAbc r) S_M_sq (.inl ()) = √S_M_sq * √((x ⬝ᵥ multipleOlsResidual (indicatorMatrix r)
      x)⁻¹) := by
  rw [constrainedOlsSE_apply, ancovaMain_covFactor_slope_eq
    (exists_eq_of_ancovaCatMod_identifiable hId) (ancovaMain_identifiable_of_catMod hId),
    Real.sqrt_mul hS_M]
/-- Closed-form FWL formula for the cat-modified ANCOVA slope SE under equal group variances. -/
theorem ancovaCatMod_slope_se_eq (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    {S_sq : ℝ} (hS : 0 ≤ S_sq) : constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq
    (.inl ()) = √S_sq * √((x ⬝ᵥ multipleOlsResidual (indicatorMatrix r) x)⁻¹) := by
  rw [constrainedOlsSE_apply, ancovaCatMod_covFactor_slope_eq_inv_dotProduct hId heqv,
    Real.sqrt_mul hS]
/-- Residual-scale ratio identity between cat-modified and main-only ANCOVA slope SEs. -/
theorem ancova_slope_se_ratio_eq (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    {S S_M : ℝ} (hS : 0 ≤ S) (hS_M : 0 < S_M) : constrainedOlsSE (ancovaCatModDesign x r)
    (ancovaCatModAbc r) (S ^ 2) (.inl ()) = (S / S_M) * constrainedOlsSE (ancovaMainDesign x r)
      (ancovaMainAbc r) (S_M ^ 2) (.inl ()) := by
  rw [ancovaCatMod_slope_se_eq hId heqv (sq_nonneg S), ancovaMain_slope_se_eq hId (sq_nonneg S_M),
    Real.sqrt_sq hS, Real.sqrt_sq hS_M.le, ← mul_assoc, div_mul_cancel₀ _ hS_M.ne']
/-- Main continuous-slope SE dominance in cat-modified ANCOVA under ABCs and equal variances. -/
theorem thm_se_ancova_slope_le (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    {S_sq S_M_sq : ℝ} (hrv : S_sq ≤ S_M_sq) : constrainedOlsSE (ancovaCatModDesign x r)
    (ancovaCatModAbc r) S_sq (.inl ()) ≤
      constrainedOlsSE (ancovaMainDesign x r) (ancovaMainAbc r) S_M_sq (.inl ()) := by
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, ancova_abc_covFactor_slope_eq hId heqv]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hrv (constrainedOlsCovFactor_diag_nonneg _ _ _))
/-- Strict main continuous-slope SE reduction in cat-modified ANCOVA when `0 ≤ S_sq < S_M_sq`. -/
theorem thm_se_ancova_slope_lt (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    {S_sq S_M_sq : ℝ} (hS₀ : 0 ≤ S_sq) (hrv : S_sq < S_M_sq) : constrainedOlsSE
    (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inl ()) <
      constrainedOlsSE (ancovaMainDesign x r) (ancovaMainAbc r) S_M_sq (.inl ()) := by
  have hcov := constrainedOlsCovFactor_twoBlock_unconstrained_diag_pos
    (ancovaMain_identifiable_of_catMod hId) ()
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, ancova_abc_covFactor_slope_eq hId heqv]
  exact Real.sqrt_lt_sqrt (mul_nonneg hS₀ hcov.le) (mul_lt_mul_of_pos_right hrv hcov)
/-- Unconditional ANCOVA slope standard-error dominance under `mleResidualVar`. -/
theorem thm_se_ancova_slope_mle_le (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    (y : ι → ℝ) : constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r)
      (mleResidualVar (ancovaCatModDesign x r) (ancovaCatModAbc r) y) (.inl ()) ≤
    constrainedOlsSE (ancovaMainDesign x r) (ancovaMainAbc r)
      (mleResidualVar (ancovaMainDesign x r) (ancovaMainAbc r) y) (.inl ()) :=
  thm_se_ancova_slope_le hId heqv (mleResidualVar_ancova_le hId y)
/-- ANCOVA slope SE dominance under `unbiasedResidualVar` when residual degrees of freedom are
positive and `adjustedR2` does not decrease. -/
theorem thm_se_ancova_slope_unbiased_le (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (heqv : ∀ ℓ₁ ℓ₂ : R, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂)
    (hdf : 2 * Fintype.card R < Fintype.card ι) {y : ι → ℝ} (htss : 0 < olsTSS y) (hadj :
    adjustedR2 (ancovaMainDesign x r) (ancovaMainAbc r) y ≤
      adjustedR2 (ancovaCatModDesign x r) (ancovaCatModAbc r) y) :
    constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r)
        (unbiasedResidualVar (ancovaCatModDesign x r) (ancovaCatModAbc r) y) (.inl ()) ≤
      constrainedOlsSE (ancovaMainDesign x r) (ancovaMainAbc r)
        (unbiasedResidualVar (ancovaMainDesign x r) (ancovaMainAbc r) y) (.inl ()) := by
  have hR : 0 < Fintype.card R := Fintype.card_pos
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdf_full : nullspaceDim (ancovaCatModAbc r) < Fintype.card ι := by
    rwa [nullspaceDim_ancovaCatModAbc r]
  have hdf_M : nullspaceDim (ancovaMainAbc r) < Fintype.card ι := by
    rw [nullspaceDim_ancovaMainAbc r]; omega
  exact thm_se_ancova_slope_le hId heqv ((unbiasedResidualVar_le_iff_adjustedR2_le
    (ancovaCatModDesign x r) (ancovaCatModAbc r) (ancovaMainDesign x r) (ancovaMainAbc r)
    hdf_full hdf_M (by omega) htss).mpr hadj)
end AncovaSlopeSE
/-! ### Section 3: Multivariable Standard-Error Dominance Extensions -/
section MultivarSlopeSE
variable {ι J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype R]
  [DecidableEq R] [Nonempty R] {X : Matrix ι J ℝ} {r : ι → R}
/-- Multivariable full cat-modified slope SE dominance under equal within-group covariances. -/
theorem thm_int_full_se_le (hId : IsConstrainedIdentifiable (multivarFullDesign X r)
    (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov r (fun i ↦ X i j)
      (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) {S_sq S_M_sq : ℝ}
    (hrv : S_sq ≤ S_M_sq) (j : J) :
    constrainedOlsSE (multivarFullDesign X r) (multivarFullAbc r) S_sq (.inl j) ≤
      constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r) S_M_sq (.inl j) := by
  have hcov : constrainedOlsCovFactor (multivarFullDesign X r) (multivarFullAbc r) (.inl j) (.inl j)
      = constrainedOlsCovFactor (multivarMainDesign X r) (multivarMainAbc r) (.inl j) (.inl j) := by
    simpa [Matrix.toBlocks₁₁] using
      congrFun (congrFun (multivar_full_abc_covFactor_slopes_eq hId heqcov) j) j
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, hcov]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hrv (constrainedOlsCovFactor_diag_nonneg _ _ _))
/-- Unconditional multivariable full cat-modified slope SE dominance under `mleResidualVar`. -/
theorem thm_int_full_se_mle_le (hId : IsConstrainedIdentifiable (multivarFullDesign X r)
    (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov r (fun i ↦ X i j)
      (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂) (y : ι → ℝ)
    (j : J) : constrainedOlsSE (multivarFullDesign X r) (multivarFullAbc r)
      (mleResidualVar (multivarFullDesign X r) (multivarFullAbc r) y) (.inl j) ≤
    constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r)
      (mleResidualVar (multivarMainDesign X r) (multivarMainAbc r) y) (.inl j) :=
  thm_int_full_se_le hId heqcov (mleResidualVar_multivarFull_le hId y) j
/-- Multivariable full cat-modified slope SE dominance under `unbiasedResidualVar` when residual
degrees of freedom are positive and `adjustedR2` does not decrease. -/
theorem thm_int_full_se_unbiased_le (hId : IsConstrainedIdentifiable (multivarFullDesign X r)
    (multivarFullAbc r)) (heqcov : ∀ (ℓ₁ ℓ₂ : R) (j h : J), groupSampleCov r (fun i ↦ X i j)
      (fun i ↦ X i h) ℓ₁ = groupSampleCov r (fun i ↦ X i j) (fun i ↦ X i h) ℓ₂)
    (hdf_full : nullspaceDim (multivarFullAbc (J := J) r) < Fintype.card ι)
    (hdf_M : nullspaceDim (multivarMainAbc (J := J) r) < Fintype.card ι)
    (hcard : 1 < Fintype.card ι) {y : ι → ℝ} (htss : 0 < olsTSS y)
    (hadj : adjustedR2 (multivarMainDesign X r) (multivarMainAbc r) y ≤
      adjustedR2 (multivarFullDesign X r) (multivarFullAbc r) y) (j : J) :
    constrainedOlsSE (multivarFullDesign X r) (multivarFullAbc r)
        (unbiasedResidualVar (multivarFullDesign X r) (multivarFullAbc r) y) (.inl j) ≤
      constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r)
        (unbiasedResidualVar (multivarMainDesign X r) (multivarMainAbc r) y) (.inl j) :=
  thm_int_full_se_le hId heqcov ((unbiasedResidualVar_le_iff_adjustedR2_le
    (multivarFullDesign X r) (multivarFullAbc r) (multivarMainDesign X r) (multivarMainAbc r)
    hdf_full hdf_M hcard htss).mpr hadj) j
/-- Multivariable local cat-modified slope SE dominance on `j₀` under equal residual covariances. -/
theorem thm_int_local_se_le {j₀ : J} (hId : IsConstrainedIdentifiable (multivarLocalDesign X j₀ r)
    (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r (fun i ↦ X i j₀)
      (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₂)
    {S_sq S_M_sq : ℝ} (hrv : S_sq ≤ S_M_sq) : constrainedOlsSE (multivarLocalDesign X j₀ r)
    (multivarLocalAbc j₀ r) S_sq (.inl ()) ≤
      constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r) S_M_sq (.inl j₀) := by
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply,
    multivar_local_abc_covFactor_slope_eq hId heqcov]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hrv (constrainedOlsCovFactor_diag_nonneg _ _ _))
/-- Unconditional multivariable local cat-modified slope SE dominance under `mleResidualVar`. -/
theorem thm_int_local_se_mle_le {j₀ : J} (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r
      (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀)
        (auxResidual X j₀ r) ℓ₂) (y : ι → ℝ) : constrainedOlsSE (multivarLocalDesign X j₀ r)
    (multivarLocalAbc j₀ r) (mleResidualVar (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) y)
    (.inl ()) ≤ constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r)
      (mleResidualVar (multivarMainDesign X r) (multivarMainAbc r) y) (.inl j₀) :=
  thm_int_local_se_le hId heqcov (mleResidualVar_multivarLocal_le hId y)
/-- Multivariable local cat-modified slope SE dominance under `unbiasedResidualVar` when residual
degrees of freedom are positive and `adjustedR2` does not decrease. -/
theorem thm_int_local_se_unbiased_le {j₀ : J} (hId : IsConstrainedIdentifiable
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)) (heqcov : ∀ ℓ₁ ℓ₂ : R, groupSampleCov r
      (fun i ↦ X i j₀) (auxResidual X j₀ r) ℓ₁ = groupSampleCov r (fun i ↦ X i j₀)
        (auxResidual X j₀ r) ℓ₂)
    (hdf_full : nullspaceDim (multivarLocalAbc j₀ r) < Fintype.card ι)
    (hdf_M : nullspaceDim (multivarMainAbc (J := J) r) < Fintype.card ι)
    (hcard : 1 < Fintype.card ι) {y : ι → ℝ} (htss : 0 < olsTSS y)
    (hadj : adjustedR2 (multivarMainDesign X r) (multivarMainAbc r) y ≤
      adjustedR2 (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) y) :
    constrainedOlsSE (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r)
        (unbiasedResidualVar (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) y) (.inl ()) ≤
      constrainedOlsSE (multivarMainDesign X r) (multivarMainAbc r)
        (unbiasedResidualVar (multivarMainDesign X r) (multivarMainAbc r) y) (.inl j₀) :=
  thm_int_local_se_le hId heqcov ((unbiasedResidualVar_le_iff_adjustedR2_le
    (multivarLocalDesign X j₀ r) (multivarLocalAbc j₀ r) (multivarMainDesign X r)
    (multivarMainAbc r) hdf_full hdf_M hcard htss).mpr hadj)
end MultivarSlopeSE
/-! ### Section 4: Balanced Two-Level Categorical Symmetry (`\label{sec-app}`) -/
private def balancedTwoLevelBasis : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun ℓ _ ↦ if ℓ = 0 then 1 else -1
private lemma isNullspaceBasis_catAbcRow_balanced {ι : Type*} [Fintype ι] {r : ι → Fin 2}
    (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) :
    IsNullspaceBasis (catAbcRow r) balancedTwoLevelBasis := by
  have hAQ : catAbcRow r * balancedTwoLevelBasis = 0 := Matrix.ext fun ⟨⟩ ⟨⟩ ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [catAbcRow_apply, balancedTwoLevelBasis, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, h₀, h₁, Matrix.zero_apply]; norm_num
  refine ⟨fun u v huv ↦ funext fun ⟨⟩ ↦ ?_, hAQ,
    fun β ↦ ⟨fun hβ ↦ ?_, fun ⟨u, hu⟩ ↦ by rw [← hu, mulVec_mulVec, hAQ, zero_mulVec]⟩⟩
  · simpa [balancedTwoLevelBasis, mulVec, dotProduct] using congrFun huv 0
  · have hsum : (1 / 2 : ℝ) * β 0 + (1 / 2 : ℝ) * β 1 = 0 := by
      have h := (catAbcRow_mulVec_eq_zero_iff r β).mp hβ; rwa [Fin.sum_univ_two, h₀, h₁] at h
    refine ⟨fun _ ↦ β 0, funext fun ℓ ↦ ?_⟩
    fin_cases ℓ <;> simp [balancedTwoLevelBasis, mulVec, dotProduct]; linarith
private lemma neg_estimate_and_eq_se_of_opposite_basis_row {ι M Θ Δ : Type*} [Fintype ι]
    [Fintype Θ] [DecidableEq Θ] [Fintype Δ] {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ}
    {Q : Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) (hId : IsConstrainedIdentifiable X A)
    {j₀ j₁ : Θ} (hrow : ∀ d : Δ, Q j₁ d = -Q j₀ d) :
    (∀ y : ι → ℝ, constrainedOlsEstimate X A y j₁ = -constrainedOlsEstimate X A y j₀) ∧
      ∀ S_sq : ℝ, constrainedOlsSE X A S_sq j₀ = constrainedOlsSE X A S_sq j₁ := by
  classical
  refine ⟨fun y ↦ ?_, fun S_sq ↦ ?_⟩
  · rw [constrainedOlsEstimate_eq_of_isNullspaceBasis hQ hId y]
    simp only [mulVec, dotProduct, hrow, neg_mul, Finset.sum_neg_distrib]
  · have hcov : constrainedOlsCovFactor X A j₀ j₀ = constrainedOlsCovFactor X A j₁ j₁ := by
      rw [constrainedOlsCovFactor_eq_of_isNullspaceBasis hQ hId]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow]
      exact Finset.sum_congr rfl fun d₁ _ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
    rw [constrainedOlsSE_apply, constrainedOlsSE_apply, hcov]
section BalancedTwoLevelSymmetry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {r : ι → Fin 2}
/-- Balanced two-level symmetry in cat-modified ANCOVA: opposite estimates and identical SEs. -/
theorem ancovaCatMod_balanced_symmetry (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) (y : ι → ℝ)
    (S_sq : ℝ) :
    constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inl (.inr 1))) =
        -constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y
          (.inr (.inl (.inr 0))) ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inr 1)) =
        -constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inr 0)) ∧
      constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inl (.inr 0))) =
        constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq
          (.inr (.inl (.inr 1))) ∧
      constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inr 0)) =
        constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inr 1)) := by
  let Q_b := balancedTwoLevelBasis; let Q_cat := fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
    (fromBlocks (fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 Q_b) 0 0 Q_b)
  have hQ_b := isNullspaceBasis_catAbcRow_balanced h₀ h₁
  have hQ_cat : IsNullspaceBasis (ancovaCatModAbc r) Q_cat :=
    isNullspaceBasis_zero.fromBlocks ((isNullspaceBasis_zero.fromBlocks hQ_b).fromBlocks hQ_b)
  have hmain := neg_estimate_and_eq_se_of_opposite_basis_row hQ_cat hId
    (j₀ := .inr (.inl (.inr 0))) (j₁ := .inr (.inl (.inr 1))) fun d ↦ by
      rcases d with ⟨⟩ | ((⟨⟩ | ⟨⟩) | ⟨⟩) <;> simp [Q_cat, Q_b, balancedTwoLevelBasis]
  have hint := neg_estimate_and_eq_se_of_opposite_basis_row hQ_cat hId
    (j₀ := .inr (.inr 0)) (j₁ := .inr (.inr 1)) fun d ↦ by
      rcases d with ⟨⟩ | ((⟨⟩ | ⟨⟩) | ⟨⟩) <;> simp [Q_cat, Q_b, balancedTwoLevelBasis]
  exact ⟨hmain.1 y, hint.1 y, hmain.2 S_sq, hint.2 S_sq⟩
/-- Opposite two-level categorical main-effect estimates under equal empirical abundances. -/
theorem ancovaCatMod_balanced_main_neg (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) (y : ι → ℝ) :
    constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inl (.inr 1))) =
      -constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y
        (.inr (.inl (.inr 0))) := (ancovaCatMod_balanced_symmetry hId h₀ h₁ y 0).1
/-- Opposite two-level interaction slope estimates under equal empirical abundances. -/
theorem ancovaCatMod_balanced_int_neg (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) (y : ι → ℝ) :
    constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inr 1)) =
      -constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inr (.inr 0)) :=
  (ancovaCatMod_balanced_symmetry hId h₀ h₁ y 0).2.1
/-- Identical two-level categorical main-effect standard errors under equal abundances. -/
theorem ancovaCatMod_balanced_main_se_eq (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) (S_sq : ℝ) :
    constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inl (.inr 0))) =
      constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inl (.inr 1))) :=
  (ancovaCatMod_balanced_symmetry hId h₀ h₁ 0 S_sq).2.2.1
/-- Identical two-level interaction slope standard errors under equal empirical abundances. -/
theorem ancovaCatMod_balanced_int_se_eq (hId : IsConstrainedIdentifiable (ancovaCatModDesign x r)
    (ancovaCatModAbc r)) (h₀ : levelProp r 0 = 1 / 2) (h₁ : levelProp r 1 = 1 / 2) (S_sq : ℝ) :
    constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inr 0)) =
      constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r) S_sq (.inr (.inr 1)) :=
  (ancovaCatMod_balanced_symmetry hId h₀ h₁ 0 S_sq).2.2.2
end BalancedTwoLevelSymmetry
/-! ### Section 5: ANCOVA RGE/STZ Constraints and Unbalanced Non-Vacuity Contrast -/
section AncovaRgeAndStz
variable {ι R : Type*}
/-- Sum-to-zero constraint matrix for the main-only ANCOVA model on `R`. -/
def ancovaMainStz (R : Type*) : Matrix Unit (AncovaMainCoord R) ℝ :=
  Matrix.of fun _ ↦ Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
@[simp, grind =] lemma ancovaMainStz_apply (u : Unit) (c : AncovaMainCoord R) :
    ancovaMainStz R u c = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) c := rfl
/-- Kernel characterization of `ancovaMainStz R`. -/
theorem ancovaMainStz_mulVec_eq_zero_iff [Fintype R] (θ : AncovaMainCoord R → ℝ) :
    ancovaMainStz R *ᵥ θ = 0 ↔ ∑ ℓ : R, θ (.inr (.inr ℓ)) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Fintype.sum_sum_type, ancovaMainStz_apply]
/-- Sum-to-zero constraint matrix for the cat-modified ANCOVA model on `R`. -/
def ancovaCatModStz (R : Type*) : Matrix (Fin 2) (AncovaCatModCoord R) ℝ :=
  Matrix.of fun m ↦
    if m = 0 then Sum.elim (fun _ ↦ 0) (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0))
    else Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
@[simp, grind =] lemma ancovaCatModStz_apply (m : Fin 2) (c : AncovaCatModCoord R) :
    ancovaCatModStz R m c =
      (if m = 0 then Sum.elim (fun _ ↦ 0) (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0))
      else Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))) c := rfl
/-- Kernel characterization of `ancovaCatModStz R`. -/
theorem ancovaCatModStz_mulVec_eq_zero_iff [Fintype R] (θ : AncovaCatModCoord R → ℝ) :
    ancovaCatModStz R *ᵥ θ = 0 ↔
      (∑ ℓ : R, θ (.inr (.inl (.inr ℓ))) = 0) ∧ ∑ ℓ : R, θ (.inr (.inr ℓ)) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]; simp [mulVec, dotProduct, Fintype.sum_sum_type,
    ancovaCatModStz_apply]
variable [DecidableEq R]
/-- Reference-group-encoding constraint matrix for the main-only ANCOVA model anchored at `r₀`. -/
def ancovaMainRge (r₀ : R) : Matrix Unit (AncovaMainCoord R) ℝ :=
  Matrix.of fun _ c ↦ if c = .inr (.inr r₀) then 1 else 0
@[simp, grind =] lemma ancovaMainRge_apply (r₀ : R) (u : Unit) (c : AncovaMainCoord R) :
    ancovaMainRge r₀ u c = if c = .inr (.inr r₀) then 1 else 0 := rfl
/-- Kernel characterization of `ancovaMainRge r₀`. -/
theorem ancovaMainRge_mulVec_eq_zero_iff [Fintype R] (r₀ : R) (θ : AncovaMainCoord R → ℝ) :
    ancovaMainRge r₀ *ᵥ θ = 0 ↔ θ (.inr (.inr r₀)) = 0 := by
  simp [funext_iff, mulVec, dotProduct, ancovaMainRge_apply]
/-- Reference-group-encoding constraint matrix for the cat-modified ANCOVA model at `r₀`. -/
def ancovaCatModRge (r₀ : R) : Matrix (Fin 2) (AncovaCatModCoord R) ℝ :=
  Matrix.of fun m c ↦ if m = 0 then (if c = .inr (.inl (.inr r₀)) then 1 else 0)
    else (if c = .inr (.inr r₀) then 1 else 0)
@[simp, grind =] lemma ancovaCatModRge_apply (r₀ : R) (m : Fin 2) (c : AncovaCatModCoord R) :
    ancovaCatModRge r₀ m c = if m = 0 then (if c = .inr (.inl (.inr r₀)) then 1 else 0)
      else (if c = .inr (.inr r₀) then 1 else 0) := rfl
/-- Kernel characterization of `ancovaCatModRge r₀`. -/
theorem ancovaCatModRge_mulVec_eq_zero_iff [Fintype R] (r₀ : R) (θ : AncovaCatModCoord R → ℝ) :
    ancovaCatModRge r₀ *ᵥ θ = 0 ↔ θ (.inr (.inl (.inr r₀))) = 0 ∧ θ (.inr (.inr r₀)) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]; simp [mulVec, dotProduct, ancovaCatModRge_apply]
private lemma eq_zero_of_group_affine_zero [Fintype ι] {x : ι → ℝ} {r : ι → R} {ℓ : R}
    (hvar : 0 < groupSampleVar r x ℓ) {a b : ℝ} (hzero : ∀ i : ι, r i = ℓ → a + b * x i = 0) :
    a = 0 ∧ b = 0 := by
  let g := Finset.univ.filter fun i ↦ r i = ℓ
  have hcard : (g.card : ℝ) ≠ 0 := fun hc ↦ by
    rw [groupSampleVar_apply, hc, div_zero] at hvar; exact lt_irrefl 0 hvar
  have hmean : a + b * groupMean r x ℓ = 0 := by
    have hs := Finset.sum_eq_zero fun i (hi : i ∈ g) ↦ hzero i (Finset.mem_filter.mp hi).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    simpa [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard, groupMean_apply, g] using
      congrArg (· / (g.card : ℝ)) hs
  have hsq : b ^ 2 * groupSampleVar r x ℓ = 0 := by
    rw [groupSampleVar_apply, ← mul_div_assoc, div_eq_zero_iff]; left; rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hd : b * (x i - groupMean r x ℓ) = 0 := by linarith [hzero i (Finset.mem_filter.mp hi).2]
    rw [show b ^ 2 * (x i - groupMean r x ℓ) ^ 2 = (b * (x i - groupMean r x ℓ)) ^ 2 by ring,
      hd, zero_pow two_ne_zero]
  have hb : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hvar.ne')
  exact ⟨by linarith [hb ▸ hmean], hb⟩
variable [Fintype ι] [Fintype R] {x : ι → ℝ} {r : ι → R}
private lemma ancovaCatMod_group_eq_zero [DecidableEq ι]
    (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) {θ : AncovaCatModCoord R → ℝ}
    (hX : ancovaCatModDesign x r *ᵥ θ = 0) (ℓ : R) :
    θ (.inr (.inl (.inl ()))) + θ (.inr (.inl (.inr ℓ))) = 0 ∧
      θ (.inl ()) + θ (.inr (.inr ℓ)) = 0 :=
  eq_zero_of_group_affine_zero (hvar_pos ℓ) fun i hi ↦ by
    have h0 := congrFun hX i
    rw [ancovaCatModDesign_mulVec, hi, ancovaCatModReg_apply, Pi.zero_apply] at h0; linarith
/-- Identifiability of cat-modified ANCOVA under RGE when within-group variances are positive. -/
theorem ancovaCatModRge_isConstrainedIdentifiable [DecidableEq ι] (r₀ : R)
    (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) :
    IsConstrainedIdentifiable (ancovaCatModDesign x r) (ancovaCatModRge r₀) := by
  intro θ hX hA; obtain ⟨hβ₀, hγ₀⟩ := (ancovaCatModRge_mulVec_eq_zero_iff r₀ θ).mp hA
  have hgrp := ancovaCatMod_group_eq_zero hvar_pos hX
  ext (⟨⟩ | ((⟨⟩ | ℓ) | ℓ)) <;> simp only [Pi.zero_apply]
  exacts [by linarith [(hgrp r₀).2], by linarith [(hgrp r₀).1],
    by linarith [(hgrp ℓ).1, (hgrp r₀).1], by linarith [(hgrp ℓ).2, (hgrp r₀).2]]
/-- Identifiability of main-only ANCOVA under RGE when within-group variances are positive. -/
theorem ancovaMainRge_isConstrainedIdentifiable (r₀ : R)
    (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) :
    IsConstrainedIdentifiable (ancovaMainDesign x r) (ancovaMainRge r₀) := by
  classical
  intro θ hX hA
  let θ' : AncovaCatModCoord R → ℝ := Sum.elim (θ ∘ Sum.inl) (Sum.elim (θ ∘ Sum.inr) 0)
  have h0 := ancovaCatModRge_isConstrainedIdentifiable r₀ hvar_pos θ'
    (funext fun i ↦ by simpa [θ', ancovaCatModReg_apply, ancovaMainReg_apply] using congrFun hX i)
    ((ancovaCatModRge_mulVec_eq_zero_iff r₀ θ').mpr
      ⟨(ancovaMainRge_mulVec_eq_zero_iff r₀ θ).mp hA, rfl⟩)
  ext (⟨⟩ | c); exacts [congrFun h0 (.inl ()), congrFun h0 (.inr (.inl c))]
/-- Identifiability of cat-modified ANCOVA under STZ when `R` is nonempty and group variances are
positive. -/
theorem ancovaCatModStz_isConstrainedIdentifiable [DecidableEq ι] [Nonempty R]
    (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) :
    IsConstrainedIdentifiable (ancovaCatModDesign x r) (ancovaCatModStz R) := by
  intro θ hX hA; obtain ⟨hβ_sum, hγ_sum⟩ := (ancovaCatModStz_mulVec_eq_zero_iff θ).mp hA
  have hgrp := ancovaCatMod_group_eq_zero hvar_pos hX
  have hcard : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ_neg (ℓ : R) : θ (.inr (.inl (.inr ℓ))) = -θ (.inr (.inl (.inl ()))) := by
    linarith [(hgrp ℓ).1]
  have hγ_neg (ℓ : R) : θ (.inr (.inr ℓ)) = -θ (.inl ()) := by linarith [(hgrp ℓ).2]
  simp_rw [hβ_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_eq_zero] at hβ_sum
  simp_rw [hγ_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_eq_zero] at hγ_sum
  have hα₀ : θ (.inr (.inl (.inl ()))) = 0 := (mul_eq_zero.mp hβ_sum).resolve_left hcard
  have hα₁ : θ (.inl ()) = 0 := (mul_eq_zero.mp hγ_sum).resolve_left hcard
  ext (⟨⟩ | ((⟨⟩ | ℓ) | ℓ)) <;> simp [hα₁, hα₀, hβ_neg, hγ_neg]
/-- Identifiability of main-only ANCOVA under STZ when `R` is nonempty and group variances are
positive. -/
theorem ancovaMainStz_isConstrainedIdentifiable [Nonempty R]
    (hvar_pos : ∀ ℓ : R, 0 < groupSampleVar r x ℓ) :
    IsConstrainedIdentifiable (ancovaMainDesign x r) (ancovaMainStz R) := by
  classical
  intro θ hX hA
  let θ' : AncovaCatModCoord R → ℝ := Sum.elim (θ ∘ Sum.inl) (Sum.elim (θ ∘ Sum.inr) 0)
  have h0 := ancovaCatModStz_isConstrainedIdentifiable hvar_pos θ'
    (funext fun i ↦ by simpa [θ', ancovaCatModReg_apply, ancovaMainReg_apply] using congrFun hX i)
    ((ancovaCatModStz_mulVec_eq_zero_iff θ').mpr
      ⟨(ancovaMainStz_mulVec_eq_zero_iff θ).mp hA, by simp [θ']⟩)
  ext (⟨⟩ | c); exacts [congrFun h0 (.inl ()), congrFun h0 (.inr (.inl c))]
end AncovaRgeAndStz
private lemma transpose_mulVec_apply_eq_sum_single {ι Θ : Type*} [Fintype ι] [Fintype Θ]
    [DecidableEq Θ] (X : Matrix ι Θ ℝ) (e : ι → ℝ) (c : Θ) :
    (Xᵀ *ᵥ e) c = ∑ i : ι, e i * (X *ᵥ Pi.single c 1) i := by
  rw [Matrix.mulVec_single_one]; simp [mulVec, dotProduct, mul_comm]
private def exAncovaR : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 1]
private def exAncovaX : Fin 6 → ℝ := ![1, 3, -2, 0, -2, 0]
private def exAncovaY : Fin 6 → ℝ := ![5, 19, 6, 0, 4, 2]
private def exAncovaAbcC : AncovaCatModCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (Sum.elim (fun _ ↦ 0) ![-2, 1]) ![6, -3])
private def exAncovaAbcM : AncovaMainCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 6) ![4, -2])
private def exAncovaRgeC : AncovaCatModCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 7) (Sum.elim (Sum.elim (fun _ ↦ -2) ![0, 3]) ![0, -9])
private def exAncovaRgeM : AncovaMainCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 10) ![0, -6])
private noncomputable def exAncovaStzC : AncovaCatModCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 5 / 2)
    (Sum.elim (Sum.elim (fun _ ↦ -(1 / 2)) ![-(3 / 2), 3 / 2]) ![9 / 2, -(9 / 2)])
private def exAncovaStzM : AncovaMainCoord (Fin 2) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 7) ![3, -3])
/-- Unbalanced correlated one-way ANCOVA dataset (`Fin 6`, `Fin 2`, group counts `2` and `4`)
simultaneously witnessing constrained identifiability, unequal group means, equal positive
within-group variances, `0 < S_sq < S_M_sq`, exact ABC slope invariance with strict unbiased SE
reduction, and failure of slope invariance under both RGE and STZ. -/
theorem ancova_abc_nonvacuity_and_rge_stz_contrast :
    ∃ (x : Fin 6 → ℝ) (r : Fin 6 → Fin 2) (y : Fin 6 → ℝ),
      IsConstrainedIdentifiable (ancovaCatModDesign x r) (ancovaCatModAbc r) ∧
      levelProp r 0 ≠ levelProp r 1 ∧ groupMean r x 0 ≠ groupMean r x 1 ∧
      0 < groupSampleVar r x 0 ∧ (∀ ℓ₁ ℓ₂ : Fin 2, groupSampleVar r x ℓ₁ = groupSampleVar r x ℓ₂) ∧
      nullspaceDim (ancovaMainAbc r) = 3 ∧ nullspaceDim (ancovaCatModAbc r) = 4 ∧
      0 < unbiasedResidualVar (ancovaCatModDesign x r) (ancovaCatModAbc r) y ∧
      unbiasedResidualVar (ancovaCatModDesign x r) (ancovaCatModAbc r) y <
        unbiasedResidualVar (ancovaMainDesign x r) (ancovaMainAbc r) y ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModAbc r) y (.inl ()) =
        constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainAbc r) y (.inl ()) ∧
      constrainedOlsSE (ancovaCatModDesign x r) (ancovaCatModAbc r)
          (unbiasedResidualVar (ancovaCatModDesign x r) (ancovaCatModAbc r) y) (.inl ()) <
        constrainedOlsSE (ancovaMainDesign x r) (ancovaMainAbc r)
          (unbiasedResidualVar (ancovaMainDesign x r) (ancovaMainAbc r) y) (.inl ()) ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModRge 0) y (.inl ()) ≠
        constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainAbc r) y (.inl ()) ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModRge 0) y (.inl ()) ≠
        constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainRge 0) y (.inl ()) ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModStz (Fin 2)) y (.inl ()) ≠
        constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainAbc r) y (.inl ()) ∧
      constrainedOlsEstimate (ancovaCatModDesign x r) (ancovaCatModStz (Fin 2)) y (.inl ()) ≠
        constrainedOlsEstimate (ancovaMainDesign x r) (ancovaMainStz (Fin 2)) y (.inl ()) := by
  have hf : Finset.univ.filter (fun i ↦ exAncovaR i = 0) = {0, 1} ∧
      Finset.univ.filter (fun i ↦ exAncovaR i = 1) = {2, 3, 4, 5} := by decide
  have hpi : levelProp exAncovaR 0 = 1 / 3 ∧ levelProp exAncovaR 1 = 2 / 3 := by
    simp only [levelProp_apply, hf.1, hf.2]; norm_num
  have hmean : groupMean exAncovaR exAncovaX 0 = 2 ∧ groupMean exAncovaR exAncovaX 1 = -1 := by
    simp only [groupMean_apply, hf.1, hf.2]; norm_num [exAncovaX]
  have hvar (ℓ : Fin 2) : groupSampleVar exAncovaR exAncovaX ℓ = 1 := by
    fin_cases ℓ <;> simp only [Fin.zero_eta, Fin.mk_one, groupSampleVar_apply, hmean.1, hmean.2,
      hf.1, hf.2] <;> norm_num [exAncovaX]
  have hvar_pos : ∀ ℓ : Fin 2, 0 < groupSampleVar exAncovaR exAncovaX ℓ := fun ℓ ↦ by
    rw [hvar ℓ]; norm_num
  have heqv : ∀ ℓ₁ ℓ₂ : Fin 2, groupSampleVar exAncovaR exAncovaX ℓ₁ =
      groupSampleVar exAncovaR exAncovaX ℓ₂ := fun ℓ₁ ℓ₂ ↦ by rw [hvar ℓ₁, hvar ℓ₂]
  have hId := ancovaCatMod_isConstrainedIdentifiable hvar_pos
  let X_C := ancovaCatModDesign exAncovaX exAncovaR; let A_C := ancovaCatModAbc exAncovaR
  let X_M := ancovaMainDesign exAncovaX exAncovaR; let A_M := ancovaMainAbc exAncovaR
  have hres_cat : exAncovaY - X_C *ᵥ exAncovaAbcC = ![0, 0, 1, -1, -1, 1] := by
    ext i; (fin_cases i <;> simp [X_C, exAncovaY, exAncovaX, exAncovaR, exAncovaAbcC]) <;> norm_num
  have hnorm_cat : X_Cᵀ *ᵥ (exAncovaY - X_C *ᵥ exAncovaAbcC) = 0 := by
    rw [hres_cat]; ext c; rw [transpose_mulVec_apply_eq_sum_single, Fin.sum_univ_six]
    rcases c with ⟨⟩ | ((⟨⟩ | ℓ) | ℓ) <;> (try fin_cases ℓ) <;>
      simp [X_C, exAncovaX, exAncovaR, ancovaCatModReg_apply]
  have hest_abc_cat : constrainedOlsEstimate X_C A_C exAncovaY = exAncovaAbcC :=
    constrainedOlsEstimate_eq_of_normalEq hId (by
      rw [ancovaCatModAbc_mulVec_eq_zero_iff, Fin.sum_univ_two, Fin.sum_univ_two, hpi.1, hpi.2]
      norm_num [exAncovaAbcC]) hnorm_cat
  have hres_main : exAncovaY - X_M *ᵥ exAncovaAbcM = ![-6, 6, 4, -4, 2, -2] := by
    ext i; (fin_cases i <;> simp [X_M, exAncovaY, exAncovaX, exAncovaR, exAncovaAbcM]) <;> norm_num
  have hnorm_main : X_Mᵀ *ᵥ (exAncovaY - X_M *ᵥ exAncovaAbcM) = 0 := by
    rw [hres_main]; ext c; rw [transpose_mulVec_apply_eq_sum_single, Fin.sum_univ_six]
    rcases c with ⟨⟩ | (⟨⟩ | ℓ) <;> (try fin_cases ℓ) <;>
      simp [X_M, exAncovaX, exAncovaR, ancovaMainReg_apply]; norm_num
  have hest_abc_main : constrainedOlsEstimate X_M A_M exAncovaY = exAncovaAbcM :=
    constrainedOlsEstimate_eq_of_normalEq (ancovaMain_identifiable_of_catMod hId) (by
      change fromBlocks (0 : Matrix (Fin 0) Unit ℝ) 0 0 (catInterceptAbc exAncovaR) *ᵥ
        exAncovaAbcM = 0
      rw [fromBlocks_mulVec, zero_mulVec]; ext (m | m); · exact isEmptyElim m
      have hm : catInterceptAbc exAncovaR *ᵥ (exAncovaAbcM ∘ Sum.inr) = 0 := by
        rw [catInterceptAbc_mulVec_eq_zero_iff, Fin.sum_univ_two, hpi.1, hpi.2]
        norm_num [exAncovaAbcM]
      simpa using congrFun hm m) hnorm_main
  have hvar_cat : unbiasedResidualVar X_C A_C exAncovaY = 2 := by
    have h : constrainedOlsResidual X_C A_C exAncovaY = ![0, 0, 1, -1, -1, 1] :=
      funext fun i ↦ by simpa [hest_abc_cat] using congrFun hres_cat i
    rw [unbiasedResidualVar_apply, constrainedRSS_apply, h, Fin.sum_univ_six,
      nullspaceDim_ancovaCatModAbc exAncovaR]; norm_num
  have hvar_main : unbiasedResidualVar X_M A_M exAncovaY = 112 / 3 := by
    have h : constrainedOlsResidual X_M A_M exAncovaY = ![-6, 6, 4, -4, 2, -2] :=
      funext fun i ↦ by simpa [hest_abc_main] using congrFun hres_main i
    rw [unbiasedResidualVar_apply, constrainedRSS_apply, h, Fin.sum_univ_six,
      nullspaceDim_ancovaMainAbc exAncovaR]; norm_num
  have hfit_c (θ : AncovaCatModCoord (Fin 2) → ℝ)
      (h : ∀ i, (X_C *ᵥ θ) i = (X_C *ᵥ exAncovaAbcC) i) : X_Cᵀ *ᵥ (exAncovaY - X_C *ᵥ θ) = 0 := by
    rwa [funext h]
  have hfit_m (θ : AncovaMainCoord (Fin 2) → ℝ)
      (h : ∀ i, (X_M *ᵥ θ) i = (X_M *ᵥ exAncovaAbcM) i) : X_Mᵀ *ᵥ (exAncovaY - X_M *ᵥ θ) = 0 := by
    rwa [funext h]
  have hest_rge_cat : constrainedOlsEstimate X_C (ancovaCatModRge 0) exAncovaY = exAncovaRgeC :=
    constrainedOlsEstimate_eq_of_normalEq (ancovaCatModRge_isConstrainedIdentifiable 0 hvar_pos)
      (by rw [ancovaCatModRge_mulVec_eq_zero_iff]; simp [exAncovaRgeC]) (hfit_c _ fun i ↦ by
        (fin_cases i <;> simp [X_C, exAncovaX, exAncovaR, exAncovaRgeC, exAncovaAbcC]) <;> norm_num)
  have hest_rge_main : constrainedOlsEstimate X_M (ancovaMainRge 0) exAncovaY = exAncovaRgeM :=
    constrainedOlsEstimate_eq_of_normalEq (ancovaMainRge_isConstrainedIdentifiable 0 hvar_pos)
      (by rw [ancovaMainRge_mulVec_eq_zero_iff]; simp [exAncovaRgeM]) (hfit_m _ fun i ↦ by
        (fin_cases i <;> simp [X_M, exAncovaX, exAncovaR, exAncovaRgeM, exAncovaAbcM]) <;> norm_num)
  have hest_stz_cat :
      constrainedOlsEstimate X_C (ancovaCatModStz (Fin 2)) exAncovaY = exAncovaStzC :=
    constrainedOlsEstimate_eq_of_normalEq (ancovaCatModStz_isConstrainedIdentifiable hvar_pos)
      (by rw [ancovaCatModStz_mulVec_eq_zero_iff, Fin.sum_univ_two, Fin.sum_univ_two]
          norm_num [exAncovaStzC]) (hfit_c _ fun i ↦ by
        (fin_cases i <;> simp [X_C, exAncovaX, exAncovaR, exAncovaStzC, exAncovaAbcC]) <;> norm_num)
  have hest_stz_main :
      constrainedOlsEstimate X_M (ancovaMainStz (Fin 2)) exAncovaY = exAncovaStzM :=
    constrainedOlsEstimate_eq_of_normalEq (ancovaMainStz_isConstrainedIdentifiable hvar_pos)
      (by rw [ancovaMainStz_mulVec_eq_zero_iff, Fin.sum_univ_two]; norm_num [exAncovaStzM])
      (hfit_m _ fun i ↦ by
        (fin_cases i <;> simp [X_M, exAncovaX, exAncovaR, exAncovaStzM, exAncovaAbcM]) <;> norm_num)
  refine ⟨exAncovaX, exAncovaR, exAncovaY, hId, by rw [hpi.1, hpi.2]; norm_num,
    by rw [hmean.1, hmean.2]; norm_num, hvar_pos 0, heqv,
    by simpa using nullspaceDim_ancovaMainAbc exAncovaR,
    by simpa using nullspaceDim_ancovaCatModAbc exAncovaR, by rw [hvar_cat]; norm_num,
    by rw [hvar_cat, hvar_main]; norm_num, thm_cts_slope_invariant hId heqv exAncovaY,
    thm_se_ancova_slope_lt hId heqv (by rw [hvar_cat]; norm_num)
      (by rw [hvar_cat, hvar_main]; norm_num),
    by rw [hest_rge_cat, hest_abc_main]; norm_num [exAncovaRgeC, exAncovaAbcM],
    by rw [hest_rge_cat, hest_rge_main]; norm_num [exAncovaRgeC, exAncovaRgeM],
    by rw [hest_stz_cat, hest_abc_main]; norm_num [exAncovaStzC, exAncovaAbcM],
    by rw [hest_stz_cat, hest_stz_main]; norm_num [exAncovaStzC, exAncovaStzM]⟩
end Papers.arxiv_2408_00618
