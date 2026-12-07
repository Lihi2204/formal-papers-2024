module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor W. Magoon, Fengyu Yang, Noam
   Aigerman, Shahar Z. Kovalsky, "Differentiation Through Black-Box Quadratic Programming
   Solvers", arXiv:2410.06324 (v4), https://arxiv.org/abs/2410.06324. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06324.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Mixed-Constraint KKT Theory, Reduced KKT Invertibility, and Duality Gap

Equivalence between mixed QP optimality, KKT conditions, and reduced equality-constrained QP
systems, along with symmetry, invertibility, and dimension bounds for the reduced KKT matrix
`K_J`, equivalence of the full and reduced implicit KKT derivative systems, and duality-gap
optimality characterizations.

## Main declarations

- Primal existence/uniqueness & KKT equivalence: `eq_of_isMixedQPPrimalOpt_of_posDef`,
  `exists_isMixedQPPrimalOpt_of_posDef`, `existsUnique_isMixedQPPrimalOpt_of_posDef`,
  `isMixedQPPrimalOpt_of_isMixedQPKKT`, `exists_isMixedQPKKT_of_isMixedQPPrimalOpt`,
  `isMixedQPPrimalOpt_iff_exists_isMixedQPKKT`, `mixedQPMinimizer`.
- Multiplier uniqueness under LICQ: `hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec`,
  `hasMixedQPActiveLICQ_iff_forall_transpose_mulVec`,
  `IsMixedQPKKT.unique_multipliers_of_hasMixedQPActiveLICQ`.
- Reduced KKT matrix `K_J` & explicit solve (`eqn:explicit_soln`): `isSymm_reducedKKTMatrix`,
  `mulVec_reducedKKTMatrix_injective`, `isUnit_reducedKKTMatrix`,
  `isUnit_det_reducedKKTMatrix`, `card_add_card_le_of_isUnit_reducedKKTMatrix`,
  `reducedEqQPKKT_iff_inv_mulVec`, `isMixedQPPrimalOpt_iff_isReducedEqQPPrimalOpt`.
- Implicit KKT derivative equivalence (`eqn:full_derivative` vs `eqn:active_derivative`):
  `isUnit_fullKKTMatrix_of_isNondegenerate`, `not_isUnit_fullKKTMatrix_of_weaklyActive`,
  `isUnit_fullKKTMatrix_iff_strictComplementarity`, `fullKKTSystem_iff_reducedKKTSystem`.
- Benchmark residuals & duality gap (`sec:app_benchmark`): `primalResidual`, `dualResidual`,
  `dualityGap`, `dualityGap_eq_zero_iff_isMixedQPKKT`, `isMixedQPKKT_iff_residuals_eq_zero`.

## Source correspondence

Formalizes results from `arXiv:2410.06324v4`:
- `sections/preliminaries.tex:15-84`: optimality, KKT conditions `\label{eqn:KKT}`, full
  derivative system `\label{eqn:full_derivative}`, and reduced `\label{eqn:active_derivative}`.
- `sections/method.tex:20-74`, `sections/appendix.tex:107-147,204`: reduced QP `\label{eqn:rQP}`,
  invertibility of $K_J$, explicit solution `\label{eqn:explicit_soln}`, and pointwise
  equivalence.
- `sections/appendix.tex:272-278`: residuals $r_p, r_d$ and duality gap $r_g$.

## Formalization Notes

- Unlike `sections/preliminaries.tex:41`, strict convexity and feasibility give uniqueness of
  the primal minimizer `z*`, while dual uniqueness requires `HasMixedQPActiveLICQ`.
- Unlike `sections/appendix.tex:204`, the sharp necessary dimension bound for invertibility of
  `reducedKKTMatrix P A C J` is `Fintype.card ιEq + J.card ≤ Fintype.card ι`, not `<`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2410_06324

/-! ### 1. Mixed QP Primal Existence/Uniqueness, KKT Equivalence, and LICQ Uniqueness -/

section MixedKKTTheory

private lemma isSymm_of_posSemidef {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    P.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hP.isHermitian.eq i) j

private lemma transpose_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma activeSubmatrix_mulVec_apply {ι ιIneq : Type*} [Fintype ι]
    (M : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (x : ι → ℝ) (j : ↥J) :
    (activeSubmatrix M J *ᵥ x) j = (M *ᵥ x) j.1 := by
  simp [mulVec, dotProduct]

private lemma stackedMatrix_mulVec_inr {ι ιEq ιIneq : Type*} [Fintype ι]
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (z : ι → ℝ) (j : ιIneq) :
    (stackedMatrix A C *ᵥ z) (Sum.inr j) = (C *ᵥ z) j := by
  simp [mulVec, dotProduct]

private lemma stackedMatrix_transpose_mulVec {ι ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq]
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (nu : (ιEq ⊕ ιEq) ⊕ ιIneq → ℝ) :
    (stackedMatrix A C)ᵀ *ᵥ nu =
      Aᵀ *ᵥ (fun i ↦ nu (Sum.inl (Sum.inl i)) - nu (Sum.inl (Sum.inr i))) +
        Cᵀ *ᵥ (fun j ↦ nu (Sum.inr j)) := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, stackedMatrix_inl_inl,
    stackedMatrix_inl_inr, stackedMatrix_inr, Pi.add_apply, neg_mul, Finset.sum_neg_distrib]
  have heq : (∑ x : ιEq, A x k * (nu (Sum.inl (Sum.inl x)) - nu (Sum.inl (Sum.inr x)))) =
      (∑ x : ιEq, A x k * nu (Sum.inl (Sum.inl x))) -
        (∑ x : ιEq, A x k * nu (Sum.inl (Sum.inr x))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [heq, sub_eq_add_neg]

section PrimalAndKKT
variable {ι ιEq ιIneq : Type*} [Fintype ι]

/-- Uniqueness of the primal minimizer for a strictly convex mixed QP (`P.PosDef`). -/
theorem eq_of_isMixedQPPrimalOpt_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z₁ z₂ : ι → ℝ} (hz₁ : IsMixedQPPrimalOpt P q A b C d z₁)
    (hz₂ : IsMixedQPPrimalOpt P q A b C d z₂) : z₁ = z₂ :=
  Optimization.eq_of_isQPPrimalOpt_of_posDef hP
    ((isMixedQPPrimalOpt_iff_stacked P q A b C d z₁).mp hz₁)
    ((isMixedQPPrimalOpt_iff_stacked P q A b C d z₂).mp hz₂)

/-- Existence of a global primal minimizer for a feasible strictly convex mixed QP. -/
theorem exists_isMixedQPPrimalOpt_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (hfeas : ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) :
    ∃ z : ι → ℝ, IsMixedQPPrimalOpt P q A b C d z := by
  obtain ⟨z₀, hz₀⟩ := hfeas
  obtain ⟨z, hz⟩ := Optimization.exists_isQPPrimalOpt_of_posDef hP q (stackedMatrix A C)
    (stackedRhs b d) ⟨z₀, (isMixedQPFeasible_iff_stacked A b C d z₀).mp hz₀⟩
  exact ⟨z, (isMixedQPPrimalOpt_iff_stacked P q A b C d z).mpr hz⟩

/-- Existence and uniqueness of the primal minimizer for a feasible strictly convex mixed QP. -/
theorem existsUnique_isMixedQPPrimalOpt_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (hfeas : ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) :
    ∃! z : ι → ℝ, IsMixedQPPrimalOpt P q A b C d z := by
  obtain ⟨z, hz⟩ := exists_isMixedQPPrimalOpt_of_posDef hP q A b C d hfeas
  exact ⟨z, hz, fun _ hw ↦ eq_of_isMixedQPPrimalOpt_of_posDef hP hw hz⟩

section WithFiniteConstraints
variable [Fintype ιEq] [Fintype ιIneq]

/-- Sufficiency of the mixed KKT conditions (`eqn:KKT`) for global primal optimality when `P` is
positive semidefinite. -/
theorem isMixedQPPrimalOpt_of_isMixedQPKKT {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) :
    IsMixedQPPrimalOpt P q A b C d z := by
  let nu : (ιEq ⊕ ιEq) ⊕ ιIneq → ℝ := Sum.elim
    (Sum.elim (fun i ↦ max (lam i) 0) (fun i ↦ max (-lam i) 0)) mu
  have hnu_split : ∀ i : ιEq,
      nu (Sum.inl (Sum.inl i)) - nu (Sum.inl (Sum.inr i)) = lam i := fun i ↦ by
    dsimp only [nu, Sum.elim_inl, Sum.elim_inr]
    rcases le_total 0 (lam i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hstat : q + P *ᵥ z + (stackedMatrix A C)ᵀ *ᵥ nu = 0 := by
    rw [stackedMatrix_transpose_mulVec]
    have hlam : (fun i ↦ nu (Sum.inl (Sum.inl i)) - nu (Sum.inl (Sum.inr i))) = lam :=
      funext hnu_split
    have hmu : (fun j ↦ nu (Sum.inr j)) = mu := rfl
    rw [hlam, hmu]
    have hs := hkkt.stationarity
    ext k
    have hsk := congr_fun hs k
    simp only [Pi.add_apply, Pi.zero_apply] at hsk ⊢
    linarith
  have hkkt_stack : Optimization.IsQPKKT P q (stackedMatrix A C) (stackedRhs b d) z nu := by
    rw [Optimization.isQPKKT_iff]
    refine ⟨(isMixedQPFeasible_iff_stacked A b C d z).mp hkkt.feasible, ?_, ?_, hstat⟩
    · rintro ((i | i) | j)
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact hkkt.mu_nonneg j
    · rintro ((i | i) | j)
      · have hi := congr_fun hkkt.feasible.eq_feasible i
        have hrow : (stackedMatrix A C *ᵥ z) (Sum.inl (Sum.inl i)) -
            stackedRhs b d (Sum.inl (Sum.inl i)) = 0 := by
          simp only [mulVec, dotProduct, stackedMatrix_inl_inl, stackedRhs_inl_inl]
          simp only [mulVec, dotProduct] at hi
          linarith
        rw [hrow, mul_zero]
      · have hi := congr_fun hkkt.feasible.eq_feasible i
        have hrow : (stackedMatrix A C *ᵥ z) (Sum.inl (Sum.inr i)) -
            stackedRhs b d (Sum.inl (Sum.inr i)) = 0 := by
          simp only [mulVec, dotProduct, stackedMatrix_inl_inr, stackedRhs_inl_inr,
            neg_mul, Finset.sum_neg_distrib]
          simp only [mulVec, dotProduct] at hi
          linarith
        rw [hrow, mul_zero]
      · rw [stackedMatrix_mulVec_inr, stackedRhs_inr]
        exact hkkt.comp_slack j
  exact (isMixedQPPrimalOpt_iff_stacked P q A b C d z).mpr
    (Optimization.isQPPrimalOpt_of_isQPKKT hP hkkt_stack)

/-- First-order KKT necessity for any global primal minimizer of a mixed QP with symmetric `P`. -/
theorem exists_isMixedQPKKT_of_isMixedQPPrimalOpt {P : Matrix ι ι ℝ} (hP : P.IsSymm) {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    (hz : IsMixedQPPrimalOpt P q A b C d z) :
    ∃ (lam : ιEq → ℝ) (mu : ιIneq → ℝ), IsMixedQPKKT P q A b C d z lam mu := by
  obtain ⟨nu, hnu⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hP
    ((isMixedQPPrimalOpt_iff_stacked P q A b C d z).mp hz)
  refine ⟨fun i ↦ nu (Sum.inl (Sum.inl i)) - nu (Sum.inl (Sum.inr i)),
      fun j ↦ nu (Sum.inr j), ?_⟩
  rw [isMixedQPKKT_iff]
  refine ⟨hz.feasible, fun j ↦ hnu.lam_nonneg (Sum.inr j), fun j ↦ ?_, ?_⟩
  · have hc := hnu.comp_slack (Sum.inr j)
    rwa [stackedMatrix_mulVec_inr, stackedRhs_inr] at hc
  · have hstat := hnu.stationarity
    rw [stackedMatrix_transpose_mulVec] at hstat
    ext k
    have hsk := congr_fun hstat k
    simp only [Pi.add_apply, Pi.zero_apply] at hsk ⊢
    linarith

/-- Exact KKT characterization of global primal optimality for convex mixed QPs (`P.PosSemidef`). -/
theorem isMixedQPPrimalOpt_iff_exists_isMixedQPKKT {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) :
    IsMixedQPPrimalOpt P q A b C d z ↔
      ∃ (lam : ιEq → ℝ) (mu : ιIneq → ℝ), IsMixedQPKKT P q A b C d z lam mu :=
  ⟨exists_isMixedQPKKT_of_isMixedQPPrimalOpt (isSymm_of_posSemidef hP),
    fun ⟨_, _, hkkt⟩ ↦ isMixedQPPrimalOpt_of_isMixedQPKKT hP hkkt⟩

end WithFiniteConstraints

section MinimizerSelector

/-- Canonical primal minimizer selector `z*(P, q, A, b, C, d)` returning the unique global
minimizer when `P.PosDef` and the mixed QP is feasible, and `0` otherwise. -/
noncomputable def mixedQPMinimizer (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) : ι → ℝ :=
  @dite _ (P.PosDef ∧ ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) (Classical.dec _)
    (fun h ↦ (existsUnique_isMixedQPPrimalOpt_of_posDef h.1 q A b C d h.2).choose) (fun _ ↦ 0)

lemma mixedQPMinimizer_def (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) :
    mixedQPMinimizer P q A b C d =
      @dite _ (P.PosDef ∧ ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) (Classical.dec _)
        (fun h ↦ (existsUnique_isMixedQPPrimalOpt_of_posDef h.1 q A b C d h.2).choose)
        (fun _ ↦ 0) := by
  rfl

/-- When `P.PosDef` and the mixed QP is feasible, `mixedQPMinimizer` is globally optimal. -/
theorem isMixedQPPrimalOpt_mixedQPMinimizer {P : Matrix ι ι ℝ} (hP : P.PosDef) (q : ι → ℝ)
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    (hfeas : ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) :
    IsMixedQPPrimalOpt P q A b C d (mixedQPMinimizer P q A b C d) := by
  have h : P.PosDef ∧ ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀ := ⟨hP, hfeas⟩
  simpa only [mixedQPMinimizer_def, dite_eq_left_of_eq_true (eq_true h)] using
    (existsUnique_isMixedQPPrimalOpt_of_posDef h.1 q A b C d h.2).choose_spec.1

/-- When `P.PosDef` and the mixed QP is feasible, `mixedQPMinimizer` is feasible. -/
theorem isMixedQPFeasible_mixedQPMinimizer {P : Matrix ι ι ℝ} (hP : P.PosDef) (q : ι → ℝ)
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    (hfeas : ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) :
    IsMixedQPFeasible A b C d (mixedQPMinimizer P q A b C d) :=
  (isMixedQPPrimalOpt_mixedQPMinimizer hP q hfeas).feasible

/-- Objective lower bound at `mixedQPMinimizer` over any feasible point `w`. -/
theorem qpObj_mixedQPMinimizer_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (q : ι → ℝ)
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {w : ι → ℝ} (hw : IsMixedQPFeasible A b C d w) :
    Optimization.qpObj P q (mixedQPMinimizer P q A b C d) ≤ Optimization.qpObj P q w :=
  (isMixedQPPrimalOpt_mixedQPMinimizer hP q ⟨w, hw⟩).le_of_feasible hw

/-- Any globally primal optimal point of a strictly convex mixed QP equals `mixedQPMinimizer`. -/
theorem eq_mixedQPMinimizer_of_isMixedQPPrimalOpt {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} (hz : IsMixedQPPrimalOpt P q A b C d z) :
    z = mixedQPMinimizer P q A b C d :=
  eq_of_isMixedQPPrimalOpt_of_posDef hP hz
    (isMixedQPPrimalOpt_mixedQPMinimizer hP q ⟨z, hz.feasible⟩)

/-- Any KKT primal point of a strictly convex mixed QP equals `mixedQPMinimizer`. -/
theorem eq_mixedQPMinimizer_of_isMixedQPKKT [Fintype ιEq] [Fintype ιIneq] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) :
    z = mixedQPMinimizer P q A b C d :=
  eq_mixedQPMinimizer_of_isMixedQPPrimalOpt hP
    (isMixedQPPrimalOpt_of_isMixedQPKKT hP.posSemidef hkkt)

/-- Fallback value of `mixedQPMinimizer` when `P` is not positive definite. -/
theorem mixedQPMinimizer_of_not_posDef {P : Matrix ι ι ℝ} (hP : ¬ P.PosDef) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) :
    mixedQPMinimizer P q A b C d = 0 :=
  dite_eq_right_of_eq_false (eq_false fun h ↦ hP h.1)

/-- Fallback value of `mixedQPMinimizer` when the mixed QP is infeasible. -/
theorem mixedQPMinimizer_of_infeasible (P : Matrix ι ι ℝ) (q : ι → ℝ)
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    (hinf : ¬ ∃ z₀ : ι → ℝ, IsMixedQPFeasible A b C d z₀) :
    mixedQPMinimizer P q A b C d = 0 :=
  dite_eq_right_of_eq_false (eq_false fun h ↦ hinf h.2)

end MinimizerSelector
end PrimalAndKKT

section LICQUniqueness
variable {ι ιEq ιIneq : Type*} [Fintype ιEq]

/-- Transpose-kernel characterization of `HasMixedQPSubsetLICQ` for a finite subset `J`:
rows of `[A; C_J]` are linearly independent iff `Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ = 0`
implies `lam = 0 ∧ muJ = 0`. -/
theorem hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) :
    HasMixedQPSubsetLICQ A C (J : Set ιIneq) ↔
      ∀ (lam : ιEq → ℝ) (muJ : ↥J → ℝ),
        Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ = 0 → lam = 0 ∧ muJ = 0 := by
  have hsum : ∀ (lam : ιEq → ℝ) (muJ : ↥J → ℝ),
      Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ =
        (∑ i : ιEq, lam i • A i) + ∑ j : ↥J, muJ j • C j.1 := fun lam muJ ↦ by
    ext k
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, activeSubmatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hasMixedQPSubsetLICQ_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hli lam muJ hzero ↦ ?_, fun hall c hc k ↦ ?_⟩
  · have hc' : ∑ s : ιEq ⊕ ↥(J : Set ιIneq),
        (Sum.elim lam muJ) s • (Sum.elim (fun i ↦ A i) (fun j : ↥(J : Set ιIneq) ↦ C j.1)) s =
        0 := by
      rw [Fintype.sum_sum_type]
      dsimp only [Sum.elim]
      convert (hsum lam muJ).symm.trans hzero
    have hc := hli (Sum.elim lam muJ) hc'
    exact ⟨funext fun i ↦ hc (Sum.inl i), funext fun j ↦ hc (Sum.inr j)⟩
  · have hc' : Aᵀ *ᵥ (fun i ↦ c (Sum.inl i)) +
        (activeSubmatrix C J)ᵀ *ᵥ (fun j ↦ c (Sum.inr j)) = 0 := by
      rw [hsum]
      rw [Fintype.sum_sum_type] at hc
      dsimp only [Sum.elim] at hc
      convert hc
    obtain ⟨hlam, hmu⟩ := hall _ _ hc'
    rcases k with i | j
    · exact congr_fun hlam i
    · exact congr_fun hmu j

/-- Transpose-kernel characterization of `HasMixedQPActiveLICQ` for finite `ιIneq`. -/
theorem hasMixedQPActiveLICQ_iff_forall_transpose_mulVec [Fintype ι] [Fintype ιIneq]
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    HasMixedQPActiveLICQ A C d z ↔
      ∀ (lam : ιEq → ℝ) (mu : ιIneq → ℝ),
        (∀ j, j ∉ mixedQPActiveSet C d z → mu j = 0) →
        Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0 → lam = 0 ∧ mu = 0 := by
  classical
  let J := mixedQPActiveFinset C d z
  have hmem : ∀ j : ιIneq, j ∈ J ↔ j ∈ mixedQPActiveSet C d z := fun j ↦ by
    rw [← Finset.mem_coe, coe_mixedQPActiveFinset]
  have hmul : ∀ mu : ιIneq → ℝ, (∀ j, j ∉ J → mu j = 0) →
      (activeSubmatrix C J)ᵀ *ᵥ restrictActiveDual J mu = Cᵀ *ᵥ mu := fun mu hzero ↦ by
    ext k
    simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply, restrictActiveDual_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ J)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ J), C j k * mu j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hinact, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_coe_sort J fun j ↦ C j k * mu j
  conv_lhs =>
    rw [hasMixedQPActiveLICQ_iff, ← coe_mixedQPActiveFinset C d z,
      hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec]
  refine ⟨fun h lam mu hzero hstat ↦ ?_, fun h lam muJ hstat ↦ ?_⟩
  · have hzeroJ : ∀ j, j ∉ J → mu j = 0 := fun j hj ↦ hzero j ((hmem j).not.mp hj)
    have hstat' : Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ restrictActiveDual J mu = 0 := by
      rwa [hmul mu hzeroJ]
    obtain ⟨hlam, hmuJ⟩ := h lam (restrictActiveDual J mu) hstat'
    refine ⟨hlam, funext fun j ↦ ?_⟩
    by_cases hj : j ∈ J
    · simpa [restrictActiveDual_apply] using congr_fun hmuJ ⟨j, hj⟩
    · exact hzeroJ j hj
  · have hzero : ∀ j, j ∉ mixedQPActiveSet C d z → extendActiveDual J muJ j = 0 :=
      fun j hj ↦ extendActiveDual_of_notMem muJ ((hmem j).not.mpr hj)
    have hzeroJ : ∀ j, j ∉ J → extendActiveDual J muJ j = 0 :=
      fun j hj ↦ extendActiveDual_of_notMem muJ hj
    have hres : restrictActiveDual J (extendActiveDual J muJ) = muJ := by ext j; simp
    have hstat' : Aᵀ *ᵥ lam + Cᵀ *ᵥ extendActiveDual J muJ = 0 := by
      rwa [← hmul (extendActiveDual J muJ) hzeroJ, hres]
    obtain ⟨hlam, hext⟩ := h lam (extendActiveDual J muJ) hzero hstat'
    refine ⟨hlam, funext fun j ↦ ?_⟩
    simpa [j.2] using congr_fun hext j.1

/-- Under `HasMixedQPActiveLICQ`, the dual multipliers `(lam, mu)` at a KKT primal point `z` are
uniquely determined (contrast with `sections/preliminaries.tex:41`, where LICQ is omitted). -/
theorem IsMixedQPKKT.unique_multipliers_of_hasMixedQPActiveLICQ [Fintype ι] [Fintype ιIneq]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    {lam₁ lam₂ : ιEq → ℝ} {mu₁ mu₂ : ιIneq → ℝ}
    (hkkt₁ : IsMixedQPKKT P q A b C d z lam₁ mu₁)
    (hkkt₂ : IsMixedQPKKT P q A b C d z lam₂ mu₂)
    (hlicq : HasMixedQPActiveLICQ A C d z) : lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  have hzero : ∀ j, j ∉ mixedQPActiveSet C d z → (mu₁ - mu₂) j = 0 := fun j hj ↦ by
    simp [hkkt₁.mu_eq_zero_of_notMem_active hj, hkkt₂.mu_eq_zero_of_notMem_active hj]
  have hstat : Aᵀ *ᵥ (lam₁ - lam₂) + Cᵀ *ᵥ (mu₁ - mu₂) = 0 := by
    have hdiff := congr_arg₂ (· - ·) hkkt₁.stationarity hkkt₂.stationarity
    rw [mulVec_sub, mulVec_sub]
    ext k
    have hk := congr_fun hdiff k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk ⊢
    linarith
  obtain ⟨hlam, hmu⟩ :=
    (hasMixedQPActiveLICQ_iff_forall_transpose_mulVec A C d z).mp hlicq (lam₁ - lam₂) (mu₁ - mu₂)
      hzero hstat
  exact ⟨sub_eq_zero.mp hlam, sub_eq_zero.mp hmu⟩

end LICQUniqueness

end MixedKKTTheory

/-! ### 2. Reduced Equality-Constrained QP and Reduced KKT Matrix Invertibility -/

section ReducedKKTSystem

variable {ι ιEq ιIneq : Type*}

/-- Symmetry of the reduced KKT matrix `K_J` when `P` is symmetric (`sections/method.tex:83`). -/
theorem isSymm_reducedKKTMatrix {P : Matrix ι ι ℝ} (hP : P.IsSymm) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) :
    (reducedKKTMatrix P A C J).IsSymm := by
  rw [reducedKKTMatrix_def, Matrix.IsSymm, fromBlocks_transpose, transpose_transpose,
    transpose_zero, hP.eq]

variable [Fintype ι] [Fintype ιEq]

omit [Fintype ι] in
private lemma reducedConstraintMatrix_transpose_mulVec (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    (reducedConstraintMatrix A C J)ᵀ *ᵥ Sum.elim lam muJ =
      Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype ιEq] in
private lemma reducedConstraintMatrix_mulVec (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) :
    reducedConstraintMatrix A C J *ᵥ z = Sum.elim (A *ᵥ z) (activeSubmatrix C J *ᵥ z) := by
  ext (i | j) <;> simp [mulVec, dotProduct]

/-- Top `ι`-block evaluation of `reducedKKTMatrix P A C J *ᵥ Sum.elim z (Sum.elim lam muJ)`. -/
@[simp, grind =]
lemma mulVec_reducedKKTMatrix_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) (i : ι) :
    (reducedKKTMatrix P A C J *ᵥ Sum.elim z (Sum.elim lam muJ)) (Sum.inl i) =
      (P *ᵥ z + Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ) i := by
  rw [reducedKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
    reducedConstraintMatrix_transpose_mulVec, add_assoc]

/-- Equality-constraint `ιEq`-block evaluation of `reducedKKTMatrix P A C J *ᵥ ...`. -/
@[simp, grind =]
lemma mulVec_reducedKKTMatrix_inr_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ)
    (i : ιEq) :
    (reducedKKTMatrix P A C J *ᵥ Sum.elim z (Sum.elim lam muJ)) (Sum.inr (Sum.inl i)) =
      (A *ᵥ z) i := by
  rw [reducedKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
    zero_mulVec, add_zero, reducedConstraintMatrix_mulVec]
  rfl

/-- Active-inequality `↥J`-block evaluation of `reducedKKTMatrix P A C J *ᵥ ...`. -/
@[simp, grind =]
lemma mulVec_reducedKKTMatrix_inr_inr (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ)
    (j : ↥J) :
    (reducedKKTMatrix P A C J *ᵥ Sum.elim z (Sum.elim lam muJ)) (Sum.inr (Sum.inr j)) =
      (activeSubmatrix C J *ᵥ z) j := by
  rw [reducedKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
    zero_mulVec, add_zero, reducedConstraintMatrix_mulVec]
  rfl

/-- Block-linear equivalence of the reduced KKT conditions (`eqn:apdx_rKKT` /
`eqn:explicit_soln`). -/
theorem reducedEqQPKKT_iff_mulVec_eq (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (J : Finset ιIneq)
    (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    IsReducedEqQPKKT P q A b C d J z lam muJ ↔
      reducedKKTMatrix P A C J *ᵥ Sum.elim z (Sum.elim lam muJ) = reducedKKTRhs q b d J := by
  rw [isReducedEqQPKKT_iff, isReducedEqQPFeasible_def]
  constructor
  · rintro ⟨⟨hAz, hCz⟩, hstat⟩
    ext (i | i | j)
    · rw [mulVec_reducedKKTMatrix_inl, reducedKKTRhs_inl]
      have hi := congr_fun hstat i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    · rw [mulVec_reducedKKTMatrix_inr_inl, reducedKKTRhs_inr_inl]
      exact congr_fun hAz i
    · rw [mulVec_reducedKKTMatrix_inr_inr, reducedKKTRhs_inr_inr, ← activeRhs_apply d J j]
      exact congr_fun hCz j
  · intro h
    refine ⟨⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, funext fun i ↦ ?_⟩
    · simpa [mulVec_reducedKKTMatrix_inr_inl] using congr_fun h (Sum.inr (Sum.inl i))
    · simpa [mulVec_reducedKKTMatrix_inr_inr] using congr_fun h (Sum.inr (Sum.inr j))
    · have hi := congr_fun h (Sum.inl i)
      rw [mulVec_reducedKKTMatrix_inl, reducedKKTRhs_inl] at hi
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith

/-- Injectivity of `reducedKKTMatrix P A C J` forces linear independence of the combined
constraint rows `[A; C_J]` (unconditionally on `P`). -/
theorem hasMixedQPSubsetLICQ_of_mulVec_reducedKKTMatrix_injective (P : Matrix ι ι ℝ)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
    (hinj : Function.Injective (reducedKKTMatrix P A C J).mulVec) :
    HasMixedQPSubsetLICQ A C (J : Set ιIneq) := by
  rw [hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec]
  intro lam muJ hstat
  have hmul : reducedKKTMatrix P A C J *ᵥ Sum.elim 0 (Sum.elim lam muJ) =
      reducedKKTMatrix P A C J *ᵥ 0 := by
    rw [mulVec_zero]
    ext (i | i | j)
    · rw [mulVec_reducedKKTMatrix_inl, mulVec_zero, zero_add, hstat]; rfl
    · simp [mulVec_reducedKKTMatrix_inr_inl]
    · simp [mulVec_reducedKKTMatrix_inr_inr]
  have hz := hinj hmul
  exact ⟨funext fun i ↦ congr_fun hz (Sum.inr (Sum.inl i)),
    funext fun j ↦ congr_fun hz (Sum.inr (Sum.inr j))⟩

/-- Sharp necessary dimension bound under `HasMixedQPSubsetLICQ`: `p + |J| ≤ n`
(correcting `p + |J| < n` at `sections/appendix.tex:204`). -/
theorem card_add_card_le_of_hasMixedQPSubsetLICQ (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
    (hlicq : HasMixedQPSubsetLICQ A C (J : Set ιIneq)) :
    Fintype.card ιEq + J.card ≤ Fintype.card ι := by
  rw [hasMixedQPSubsetLICQ_iff] at hlicq
  have hle := hlicq.fintype_card_le_finrank
  have hfin : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun _ _ ↦ Module.finrank_self ℝ]
    simp
  have hcard : Fintype.card (ιEq ⊕ ↥(J : Set ιIneq)) = Fintype.card ιEq + J.card := by
    simp [Fintype.card_sum, Fintype.card_coe]
  linarith

/-- Sharp necessary dimension bound for invertibility of `reducedKKTMatrix P A C J`:
`p + |J| ≤ n` (correcting `p + |J| < n` at `sections/appendix.tex:204`). -/
theorem card_add_card_le_of_isUnit_reducedKKTMatrix [DecidableEq ι] [DecidableEq ιEq]
    [DecidableEq ιIneq] (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (hu : IsUnit (reducedKKTMatrix P A C J)) :
    Fintype.card ιEq + J.card ≤ Fintype.card ι :=
  card_add_card_le_of_hasMixedQPSubsetLICQ A C J
    (hasMixedQPSubsetLICQ_of_mulVec_reducedKKTMatrix_injective P A C J
      ((reducedKKTMatrix P A C J).mulVec_injective_iff_isUnit.mpr hu))

/-- Injectivity of `reducedKKTMatrix P A C J` under `P.PosDef` and subset LICQ on `[A; C_J]`. -/
theorem mulVec_reducedKKTMatrix_injective {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
    (hlicq : HasMixedQPSubsetLICQ A C (J : Set ιIneq)) :
    Function.Injective (reducedKKTMatrix P A C J).mulVec := by
  intro v₁ v₂ hv
  have hz : reducedKKTMatrix P A C J *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  let dz : ι → ℝ := (v₁ - v₂) ∘ Sum.inl
  let dlam : ιEq → ℝ := fun i ↦ (v₁ - v₂) (Sum.inr (Sum.inl i))
  let dmuJ : ↥J → ℝ := fun j ↦ (v₁ - v₂) (Sum.inr (Sum.inr j))
  have hsplit : v₁ - v₂ = Sum.elim dz (Sum.elim dlam dmuJ) := by
    ext (i | i | j) <;> rfl
  rw [hsplit] at hz
  have htop : P *ᵥ dz + Aᵀ *ᵥ dlam + (activeSubmatrix C J)ᵀ *ᵥ dmuJ = 0 := funext fun i ↦ by
    simpa [mulVec_reducedKKTMatrix_inl] using congr_fun hz (Sum.inl i)
  have hAz : A *ᵥ dz = 0 := funext fun i ↦ by
    simpa [mulVec_reducedKKTMatrix_inr_inl] using congr_fun hz (Sum.inr (Sum.inl i))
  have hCz : activeSubmatrix C J *ᵥ dz = 0 := funext fun j ↦ by
    simpa [mulVec_reducedKKTMatrix_inr_inr] using congr_fun hz (Sum.inr (Sum.inr j))
  have hdot : dz ⬝ᵥ (P *ᵥ dz) = 0 := by
    have h0 := congrArg (· ⬝ᵥ dz) htop
    rw [add_dotProduct, add_dotProduct, zero_dotProduct,
      transpose_mulVec_dotProduct A dlam dz, hAz, dotProduct_zero, add_zero,
      transpose_mulVec_dotProduct (activeSubmatrix C J) dmuJ dz, hCz, dotProduct_zero,
      add_zero] at h0
    simpa [dotProduct_comm] using h0
  have hdz0 : dz = 0 := by
    by_contra hne
    have hpos : 0 < dz ⬝ᵥ (P *ᵥ dz) := by simpa using hP.dotProduct_mulVec_pos hne
    linarith
  have hdual0 : Aᵀ *ᵥ dlam + (activeSubmatrix C J)ᵀ *ᵥ dmuJ = 0 := by
    rwa [hdz0, mulVec_zero, zero_add] at htop
  obtain ⟨hdlam0, hdmu0⟩ :=
    (hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec A C J).mp hlicq dlam dmuJ hdual0
  ext (i | i | j)
  · exact sub_eq_zero.mp (congr_fun hdz0 i)
  · exact sub_eq_zero.mp (congr_fun hdlam0 i)
  · exact sub_eq_zero.mp (congr_fun hdmu0 j)

/-- Invertibility of `reducedKKTMatrix P A C J` in the matrix ring under `P.PosDef` and
subset LICQ. -/
theorem isUnit_reducedKKTMatrix [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (hlicq : HasMixedQPSubsetLICQ A C (J : Set ιIneq)) :
    IsUnit (reducedKKTMatrix P A C J) :=
  (reducedKKTMatrix P A C J).mulVec_injective_iff_isUnit.mp
    (mulVec_reducedKKTMatrix_injective hP A C J hlicq)

/-- Nonzero determinant (`IsUnit det`) of `reducedKKTMatrix P A C J` under `P.PosDef` and
subset LICQ. -/
theorem isUnit_det_reducedKKTMatrix [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (hlicq : HasMixedQPSubsetLICQ A C (J : Set ιIneq)) :
    IsUnit (reducedKKTMatrix P A C J).det :=
  (reducedKKTMatrix P A C J).isUnit_iff_isUnit_det.mp
    (isUnit_reducedKKTMatrix hP A C J hlicq)

/-- Explicit closed-form solution of the reduced KKT system (`eqn:explicit_soln`):
`ζ_J = K_J⁻¹ v_J` whenever `K_J` is invertible. -/
theorem reducedEqQPKKT_iff_inv_mulVec [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {J : Finset ιIneq}
    (hu : IsUnit (reducedKKTMatrix P A C J)) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    IsReducedEqQPKKT P q A b C d J z lam muJ ↔
      Sum.elim z (Sum.elim lam muJ) =
        (reducedKKTMatrix P A C J)⁻¹ *ᵥ reducedKKTRhs q b d J := by
  have hdet : IsUnit (reducedKKTMatrix P A C J).det :=
    (reducedKKTMatrix P A C J).isUnit_iff_isUnit_det.mp hu
  rw [reducedEqQPKKT_iff_mulVec_eq]
  constructor
  · intro h
    have hmul := congrArg ((reducedKKTMatrix P A C J)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hmul
  · intro h
    have hmul := congrArg (reducedKKTMatrix P A C J *ᵥ ·) h
    rwa [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec] at hmul

end ReducedKKTSystem

/-! ### 3. Reduced Equality QP Optimality and Pointwise Equivalence with Mixed QP -/

section ReducedEqEquiv

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]

omit [Fintype ιEq] in
private lemma reducedConstraintMatrix_mulVec_eq_iff
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) :
    reducedConstraintMatrix A C J *ᵥ z = reducedConstraintRhs b d J ↔
      IsReducedEqQPFeasible A b C d J z := by
  rw [isReducedEqQPFeasible_def, reducedConstraintMatrix_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ by simpa [reducedConstraintRhs_inl] using congr_fun h (Sum.inl i),
      funext fun j ↦ by simpa [reducedConstraintRhs_inr] using congr_fun h (Sum.inr j)⟩
  · rintro ⟨hA, hC⟩
    ext (i | j)
    · simpa [reducedConstraintRhs_inl] using congr_fun hA i
    · simpa [reducedConstraintRhs_inr] using congr_fun hC j

/-- Sufficiency of `IsReducedEqQPKKT` for global primal optimality of the reduced equality QP
(`eqn:rQP`) when `P.PosSemidef`. -/
theorem isReducedEqQPPrimalOpt_of_isReducedEqQPKKT {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z : ι → ℝ} {lam : ιEq → ℝ} {muJ : ↥J → ℝ}
    (hkkt : IsReducedEqQPKKT P q A b C d J z lam muJ) :
    IsReducedEqQPPrimalOpt P q A b C d J z := by
  rw [isReducedEqQPKKT_iff, isReducedEqQPFeasible_def] at hkkt
  rw [isReducedEqQPPrimalOpt_iff, isReducedEqQPFeasible_def]
  refine ⟨hkkt.1, fun w hw ↦ ?_⟩
  rw [isReducedEqQPFeasible_def] at hw
  have hdiff := Optimization.qpObj_sub_eq (isSymm_of_posSemidef hP) q z w
  have hstat : q + P *ᵥ z = -(Aᵀ *ᵥ lam + (activeSubmatrix C J)ᵀ *ᵥ muJ) := by
    ext i
    have hi := congr_fun hkkt.2 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hAz_sub : A *ᵥ (w - z) = 0 := by
    rw [mulVec_sub, hw.1, hkkt.1.1, sub_self]
  have hCz_sub : activeSubmatrix C J *ᵥ (w - z) = 0 := by
    rw [mulVec_sub, hw.2, hkkt.1.2, sub_self]
  have hlin : (q + P *ᵥ z) ⬝ᵥ (w - z) = 0 := by
    rw [hstat, neg_dotProduct, add_dotProduct,
      transpose_mulVec_dotProduct A lam (w - z),
      transpose_mulVec_dotProduct (activeSubmatrix C J) muJ (w - z),
      hAz_sub, hCz_sub, dotProduct_zero, dotProduct_zero, add_zero, neg_zero]
  have hquad : 0 ≤ (w - z) ⬝ᵥ (P *ᵥ (w - z)) := by
    simpa using hP.dotProduct_mulVec_nonneg (w - z)
  linarith

/-- KKT necessity for global primal optimality of the reduced equality QP (`eqn:rQP`) when `P` is
symmetric. -/
theorem exists_isReducedEqQPKKT_of_isReducedEqQPPrimalOpt {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z : ι → ℝ} (hz : IsReducedEqQPPrimalOpt P q A b C d J z) :
    ∃ (lam : ιEq → ℝ) (muJ : ↥J → ℝ), IsReducedEqQPKKT P q A b C d J z lam muJ := by
  rw [isReducedEqQPPrimalOpt_iff] at hz
  have hm : IsMixedQPPrimalOpt P q (reducedConstraintMatrix A C J) (reducedConstraintRhs b d J)
      (0 : Matrix Empty ι ℝ) 0 z := by
    rw [isMixedQPPrimalOpt_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
    refine ⟨⟨(reducedConstraintMatrix_mulVec_eq_iff A b C d J z).mpr hz.1, fun e ↦ isEmptyElim e⟩,
      fun w hw ↦ hz.2 w ?_⟩
    rw [isMixedQPFeasible_iff] at hw
    exact (reducedConstraintMatrix_mulVec_eq_iff A b C d J w).mp hw.1
  obtain ⟨nu, _, hnu⟩ := exists_isMixedQPKKT_of_isMixedQPPrimalOpt hP hm
  refine ⟨fun i ↦ nu (Sum.inl i), fun j ↦ nu (Sum.inr j), ?_⟩
  rw [isReducedEqQPKKT_iff]
  refine ⟨hz.1, ?_⟩
  have hstat := hnu.stationarity
  have htr : (reducedConstraintMatrix A C J)ᵀ *ᵥ nu =
      Aᵀ *ᵥ (fun i ↦ nu (Sum.inl i)) + (activeSubmatrix C J)ᵀ *ᵥ (fun j ↦ nu (Sum.inr j)) := by
    ext k
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  rw [transpose_zero, zero_mulVec, add_zero, htr] at hstat
  rwa [add_assoc]

/-- Exact KKT characterization of global primal optimality for the reduced equality QP (`eqn:rQP`)
under `P.PosSemidef`. -/
theorem isReducedEqQPPrimalOpt_iff_isReducedEqQPKKT {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (J : Finset ιIneq) (z : ι → ℝ) :
    IsReducedEqQPPrimalOpt P q A b C d J z ↔
      ∃ (lam : ιEq → ℝ) (muJ : ↥J → ℝ), IsReducedEqQPKKT P q A b C d J z lam muJ :=
  ⟨exists_isReducedEqQPKKT_of_isReducedEqQPPrimalOpt (isSymm_of_posSemidef hP),
    fun ⟨_, _, hkkt⟩ ↦ isReducedEqQPPrimalOpt_of_isReducedEqQPKKT hP hkkt⟩

omit [Fintype ιEq] in
/-- Uniqueness of the primal minimizer for the reduced equality QP under `P.PosDef`. -/
theorem eq_of_isReducedEqQPPrimalOpt_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z₁ z₂ : ι → ℝ}
    (hz₁ : IsReducedEqQPPrimalOpt P q A b C d J z₁)
    (hz₂ : IsReducedEqQPPrimalOpt P q A b C d J z₂) : z₁ = z₂ := by
  rw [isReducedEqQPPrimalOpt_iff] at hz₁ hz₂
  have toStacked : ∀ {z}, IsReducedEqQPPrimalOpt P q A b C d J z →
      IsMixedQPPrimalOpt P q (reducedConstraintMatrix A C J) (reducedConstraintRhs b d J)
        (0 : Matrix Empty ι ℝ) 0 z := fun hz ↦ by
    rw [isReducedEqQPPrimalOpt_iff] at hz
    rw [isMixedQPPrimalOpt_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
    refine ⟨⟨(reducedConstraintMatrix_mulVec_eq_iff A b C d J _).mpr hz.1, fun e ↦ isEmptyElim e⟩,
      fun w hw ↦ hz.2 w ?_⟩
    rw [isMixedQPFeasible_iff] at hw
    exact (reducedConstraintMatrix_mulVec_eq_iff A b C d J w).mp hw.1
  exact eq_of_isMixedQPPrimalOpt_of_posDef hP
    (toStacked ((isReducedEqQPPrimalOpt_iff).mpr hz₁))
    (toStacked ((isReducedEqQPPrimalOpt_iff).mpr hz₂))

/-- Any mixed QP KKT solution `(z, lam, mu)` restricts to a reduced equality QP KKT solution
`(z, lam, mu_J)` at `J = mixedQPActiveFinset C d z` (`sections/appendix.tex:118-125`). -/
theorem IsMixedQPKKT.to_reducedEqQPKKT [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) :
    IsReducedEqQPKKT P q A b C d (mixedQPActiveFinset C d z) z lam
      (restrictActiveDual (mixedQPActiveFinset C d z) mu) := by
  classical
  let J := mixedQPActiveFinset C d z
  have hsum : (activeSubmatrix C J)ᵀ *ᵥ restrictActiveDual J mu = Cᵀ *ᵥ mu := by
    ext k
    simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply, restrictActiveDual_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ J)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ J), C j k * mu j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnj : j ∉ mixedQPActiveSet C d z := by
          rw [← coe_mixedQPActiveFinset, Finset.mem_coe]
          exact (Finset.mem_filter.mp hj).2
        rw [hkkt.mu_eq_zero_of_notMem_active hnj, mul_zero]
    rw [hinact, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_coe_sort J fun j ↦ C j k * mu j
  rw [isReducedEqQPKKT_iff, isReducedEqQPFeasible_def]
  refine ⟨⟨hkkt.feasible.eq_feasible, funext fun j ↦ ?_⟩, ?_⟩
  · rw [activeSubmatrix_mulVec_apply, activeRhs_apply]
    exact mem_mixedQPActiveFinset_iff.mp j.2
  · rw [hsum]
    exact hkkt.stationarity

/-- Conversely, a reduced equality QP KKT solution `(z, lam, muJ)` lifts to a mixed KKT solution
`(z, lam, extendActiveDual J muJ)` whenever `0 ≤ muJ` and all inactive constraints satisfy
`(C *ᵥ z) j ≤ d j`. -/
theorem isMixedQPKKT_of_reducedEqQPKKT [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J : Finset ιIneq} {z : ι → ℝ} {lam : ιEq → ℝ} {muJ : ↥J → ℝ}
    (hkkt : IsReducedEqQPKKT P q A b C d J z lam muJ)
    (hineq : ∀ j : ιIneq, j ∉ J → (C *ᵥ z) j ≤ d j) (hpos : ∀ j : ↥J, 0 ≤ muJ j) :
    IsMixedQPKKT P q A b C d z lam (extendActiveDual J muJ) := by
  classical
  rw [isReducedEqQPKKT_iff, isReducedEqQPFeasible_def] at hkkt
  have hsum : Cᵀ *ᵥ extendActiveDual J muJ = (activeSubmatrix C J)ᵀ *ᵥ muJ := by
    ext k
    simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ J)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ J),
        C j k * extendActiveDual J muJ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [extendActiveDual_of_notMem _ (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hinact, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_coe_sort J (fun j ↦ C j k * extendActiveDual J muJ j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [extendActiveDual_of_mem _ j.2]
  have hfeas_ineq : Optimization.IsQPFeasible C d z := by
    rw [Optimization.isQPFeasible_iff]
    intro j
    by_cases hj : j ∈ J
    · have heq : (C *ᵥ z) j = d j := by
        have hc := congr_fun hkkt.1.2 ⟨j, hj⟩
        rwa [activeSubmatrix_mulVec_apply, activeRhs_apply] at hc
      exact le_of_eq heq
    · exact hineq j hj
  rw [isMixedQPKKT_iff, isMixedQPFeasible_iff]
  refine ⟨⟨hkkt.1.1, hfeas_ineq⟩, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : j ∈ J
    · rw [extendActiveDual_of_mem _ hj]; exact hpos ⟨j, hj⟩
    · rw [extendActiveDual_of_notMem _ hj]
  · by_cases hj : j ∈ J
    · have heq : (C *ᵥ z) j = d j := by
        have hc := congr_fun hkkt.1.2 ⟨j, hj⟩
        rwa [activeSubmatrix_mulVec_apply, activeRhs_apply] at hc
      rw [heq, sub_self, mul_zero]
    · rw [extendActiveDual_of_notMem _ hj, zero_mul]
  · rw [hsum]
    exact hkkt.2

/-- **Pointwise equivalence between the mixed QP (`eqn:QP`) and reduced equality QP
(`eqn:rQP`)** (`sections/appendix.tex:118-127`): at any KKT point `(z₀, lam₀, mu₀)` of a strictly
convex mixed QP (`P.PosDef`), `z` optimizes `eqn:QP` iff `z` optimizes `eqn:rQP` at the active set
`J = mixedQPActiveFinset C d z₀`. -/
theorem isMixedQPPrimalOpt_iff_isReducedEqQPPrimalOpt [Fintype ιIneq] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z₀ lam₀ mu₀) (z : ι → ℝ) :
    IsMixedQPPrimalOpt P q A b C d z ↔
      IsReducedEqQPPrimalOpt P q A b C d (mixedQPActiveFinset C d z₀) z := by
  have hm₀ : IsMixedQPPrimalOpt P q A b C d z₀ :=
    isMixedQPPrimalOpt_of_isMixedQPKKT hP.posSemidef hkkt
  have hr₀ : IsReducedEqQPPrimalOpt P q A b C d (mixedQPActiveFinset C d z₀) z₀ :=
    isReducedEqQPPrimalOpt_of_isReducedEqQPKKT hP.posSemidef hkkt.to_reducedEqQPKKT
  exact ⟨fun hz ↦ (eq_of_isMixedQPPrimalOpt_of_posDef hP hz hm₀) ▸ hr₀,
    fun hz ↦ (eq_of_isReducedEqQPPrimalOpt_of_posDef hP hz hr₀) ▸ hm₀⟩

end ReducedEqEquiv

/-! ### 4. Full Implicit KKT Derivative System (`eqn:full_derivative`) vs Reduced System -/

section FullKKTDerivativeEquiv

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq] [DecidableEq ιIneq]

/-- Top `ι`-block evaluation of `fullKKTMatrix P A C d z mu *ᵥ Sum.elim dz (Sum.elim dlam dmu)`. -/
@[simp, grind =]
lemma mulVec_fullKKTMatrix_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) (mu : ιIneq → ℝ)
    (dz : ι → ℝ) (dlam : ιEq → ℝ) (dmu : ιIneq → ℝ) (i : ι) :
    (fullKKTMatrix P A C d z mu *ᵥ Sum.elim dz (Sum.elim dlam dmu)) (Sum.inl i) =
      (P *ᵥ dz + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dmu) i := by
  rw [fullKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl]
  simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type]
  dsimp only [Sum.elim]
  ring

/-- Equality `ιEq`-block evaluation of `fullKKTMatrix P A C d z mu *ᵥ ...`. -/
@[simp, grind =]
lemma mulVec_fullKKTMatrix_inr_inl (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (mu : ιIneq → ℝ)
    (dz : ι → ℝ) (dlam : ιEq → ℝ) (dmu : ιIneq → ℝ) (i : ιEq) :
    (fullKKTMatrix P A C d z mu *ᵥ Sum.elim dz (Sum.elim dlam dmu)) (Sum.inr (Sum.inl i)) =
      (A *ᵥ dz) i := by
  rw [fullKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr]
  simp only [Pi.add_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
    zero_mulVec, add_zero, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  dsimp only [Sum.elim]

/-- Inequality `ιIneq`-block evaluation of `fullKKTMatrix P A C d z mu *ᵥ ...`. -/
@[simp, grind =]
lemma mulVec_fullKKTMatrix_inr_inr (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (mu : ιIneq → ℝ)
    (dz : ι → ℝ) (dlam : ιEq → ℝ) (dmu : ιIneq → ℝ) (j : ιIneq) :
    (fullKKTMatrix P A C d z mu *ᵥ Sum.elim dz (Sum.elim dlam dmu)) (Sum.inr (Sum.inr j)) =
      mu j * (C *ᵥ dz) j + ((C *ᵥ z) j - d j) * dmu j := by
  rw [fullKKTMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Pi.add_apply, zero_mulVec, add_zero, Sum.elim_inr, mulVec_diagonal, Pi.sub_apply,
    zero_add]
  have h1 : (Matrix.of (Sum.elim A fun j i ↦ mu j * C j i) *ᵥ dz) (Sum.inr j) =
      mu j * (C *ᵥ dz) j := by
    simp only [mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    dsimp only [Sum.elim]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]

/-- Under `IsNondegenerateMixedQPKKT`, left multiplication by the full KKT Jacobian matrix
`fullKKTMatrix P A C d z mu` (`eqn:full_derivative`) is injective. -/
theorem mulVec_fullKKTMatrix_injective_of_isNondegenerate {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    Function.Injective (fullKKTMatrix P A C d z mu).mulVec := by
  intro v₁ v₂ hv
  have hz : fullKKTMatrix P A C d z mu *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  let dz : ι → ℝ := (v₁ - v₂) ∘ Sum.inl
  let dlam : ιEq → ℝ := fun i ↦ (v₁ - v₂) (Sum.inr (Sum.inl i))
  let dmu : ιIneq → ℝ := fun j ↦ (v₁ - v₂) (Sum.inr (Sum.inr j))
  have hsplit : v₁ - v₂ = Sum.elim dz (Sum.elim dlam dmu) := by ext (i | i | j) <;> rfl
  rw [hsplit] at hz
  have htop : P *ᵥ dz + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dmu = 0 := funext fun i ↦ by
    simpa [mulVec_fullKKTMatrix_inl] using congr_fun hz (Sum.inl i)
  have hAz : A *ᵥ dz = 0 := funext fun i ↦ by
    simpa [mulVec_fullKKTMatrix_inr_inl] using congr_fun hz (Sum.inr (Sum.inl i))
  have hbot : ∀ j : ιIneq, mu j * (C *ᵥ dz) j + ((C *ᵥ z) j - d j) * dmu j = 0 := fun j ↦ by
    simpa [mulVec_fullKKTMatrix_inr_inr] using congr_fun hz (Sum.inr (Sum.inr j))
  have hdmu_inact : ∀ j : ιIneq, j ∉ mixedQPActiveSet C d z → dmu j = 0 := fun j hj ↦ by
    have hb := hbot j
    rw [hnd.isMixedQPKKT.mu_eq_zero_of_notMem_active hj, zero_mul, zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (mem_mixedQPActiveSet_iff.not.mp hj))
  have hCdz_act : ∀ j ∈ mixedQPActiveSet C d z, (C *ᵥ dz) j = 0 := fun j hj ↦ by
    have hb := hbot j
    have hsc := hasMixedQPStrictComplementarity_iff.mp hnd.hasStrictComplementarity j hj
    rw [sub_eq_zero.mpr (mem_mixedQPActiveSet_iff.mp hj), zero_mul, add_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left hsc.ne'
  have hcross : dz ⬝ᵥ (Aᵀ *ᵥ dlam + Cᵀ *ᵥ dmu) = 0 := by
    rw [dotProduct_add, dotProduct_comm dz (Aᵀ *ᵥ dlam), transpose_mulVec_dotProduct A dlam dz,
      hAz, dotProduct_zero, zero_add, dotProduct_comm dz (Cᵀ *ᵥ dmu),
      transpose_mulVec_dotProduct C dmu dz]
    classical
    exact Finset.sum_eq_zero fun j _ ↦
      if hj : j ∈ mixedQPActiveSet C d z then by simp [hCdz_act j hj]
      else by simp [hdmu_inact j hj]
  have hquad0 : dz ⬝ᵥ (P *ᵥ dz) = 0 := by
    have hdot := congrArg (dz ⬝ᵥ ·) htop
    rw [add_assoc, dotProduct_add, hcross, add_zero, dotProduct_zero] at hdot
    exact hdot
  have hdz0 : dz = 0 := by
    by_contra hne
    have hpos : 0 < dz ⬝ᵥ (P *ᵥ dz) := by simpa using hnd.posDef.dotProduct_mulVec_pos hne
    linarith
  have hdual0 : Aᵀ *ᵥ dlam + Cᵀ *ᵥ dmu = 0 := by
    rw [hdz0, mulVec_zero, zero_add] at htop
    exact htop
  obtain ⟨hdlam0, hdmu0⟩ :=
    (hasMixedQPActiveLICQ_iff_forall_transpose_mulVec A C d z).mp hnd.hasLICQ dlam dmu
      hdmu_inact hdual0
  ext (i | i | j)
  · exact sub_eq_zero.mp (congr_fun hdz0 i)
  · exact sub_eq_zero.mp (congr_fun hdlam0 i)
  · exact sub_eq_zero.mp (congr_fun hdmu0 j)

/-- Invertibility of the full KKT Jacobian matrix `fullKKTMatrix P A C d z mu` under
`IsNondegenerateMixedQPKKT` (`sections/preliminaries.tex:69`). -/
theorem isUnit_fullKKTMatrix_of_isNondegenerate [DecidableEq ι] [DecidableEq ιEq]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P q A b C d z lam mu) :
    IsUnit (fullKKTMatrix P A C d z mu) :=
  (fullKKTMatrix P A C d z mu).mulVec_injective_iff_isUnit.mp
    (mulVec_fullKKTMatrix_injective_of_isNondegenerate hnd)

/-- Equivalence between the full implicit KKT derivative system (`eqn:full_derivative`) and the
reduced active-set system (`eqn:active_derivative` / `eqn:explicit_diff`) under nondegeneracy
(`sections/preliminaries.tex:55-84`). -/
theorem fullKKTSystem_iff_reducedKKTSystem {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P q A b C d z lam mu)
    (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ)
    (dz : ι → ℝ) (dlam : ιEq → ℝ) (dmu : ιIneq → ℝ) :
    fullKKTMatrix P A C d z mu *ᵥ Sum.elim dz (Sum.elim dlam dmu) =
        fullKKTRhs z lam mu dP dq dA db dC dd ↔
      (∀ j ∉ mixedQPActiveFinset C d z, dmu j = 0) ∧
        reducedKKTMatrix P A C (mixedQPActiveFinset C d z) *ᵥ
          Sum.elim dz (Sum.elim dlam (restrictActiveDual (mixedQPActiveFinset C d z) dmu)) =
          reducedKKTRhs dq db dd (mixedQPActiveFinset C d z) -
            reducedKKTMatrix dP dA dC (mixedQPActiveFinset C d z) *ᵥ
              Sum.elim z (Sum.elim lam (restrictActiveDual (mixedQPActiveFinset C d z) mu)) := by
  classical
  let J := mixedQPActiveFinset C d z
  have hmem : ∀ j : ιIneq, j ∈ J ↔ j ∈ mixedQPActiveSet C d z := fun j ↦ by
    rw [← Finset.mem_coe, coe_mixedQPActiveFinset]
  have hmu_zero : ∀ j, j ∉ mixedQPActiveSet C d z → mu j = 0 :=
    fun j hj ↦ hnd.isMixedQPKKT.mu_eq_zero_of_notMem_active hj
  have hsum_dC : ∀ (v : ιIneq → ℝ), (∀ j, j ∉ J → v j = 0) →
      Cᵀ *ᵥ v = (activeSubmatrix C J)ᵀ *ᵥ restrictActiveDual J v := fun v hv ↦ by
    ext i
    simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply, restrictActiveDual_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ J)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ J), C j i * v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hv j (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hinact, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.sum_coe_sort J fun j ↦ C j i * v j).symm
  have hsum_dCmu : dCᵀ *ᵥ mu = (activeSubmatrix dC J)ᵀ *ᵥ restrictActiveDual J mu := by
    ext i
    simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply, restrictActiveDual_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ J)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ J), dC j i * mu j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hmu_zero j ((hmem j).not.mp (Finset.mem_filter.mp hj).2), mul_zero]
    rw [hinact, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.sum_coe_sort J fun j ↦ dC j i * mu j).symm
  constructor
  · intro hfull
    have hdmu_zero : ∀ j ∉ J, dmu j = 0 := fun j hj ↦ by
      have hj' : j ∉ mixedQPActiveSet C d z := (hmem j).not.mp hj
      have hb := congr_fun hfull (Sum.inr (Sum.inr j))
      rw [mulVec_fullKKTMatrix_inr_inr, fullKKTRhs_inr_inr, hmu_zero j hj',
        zero_mul, zero_add, zero_mul, neg_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (mem_mixedQPActiveSet_iff.not.mp hj'))
    refine ⟨hdmu_zero, ?_⟩
    ext (i | i | j)
    · have hi := congr_fun hfull (Sum.inl i)
      rw [mulVec_fullKKTMatrix_inl, fullKKTRhs_inl, hsum_dC dmu hdmu_zero] at hi
      have htop_rhs : (reducedKKTRhs dq db dd J -
            reducedKKTMatrix dP dA dC J *ᵥ Sum.elim z (Sum.elim lam (restrictActiveDual J mu)))
          (Sum.inl i) =
          -((dP *ᵥ z) i + dq i + (dAᵀ *ᵥ lam) i +
            ((activeSubmatrix dC J)ᵀ *ᵥ restrictActiveDual J mu) i) := by
        simp only [Pi.sub_apply, reducedKKTRhs_inl, mulVec_reducedKKTMatrix_inl, Pi.add_apply]
        ring
      rw [mulVec_reducedKKTMatrix_inl, htop_rhs, ← hsum_dCmu]
      exact hi
    · have hi := congr_fun hfull (Sum.inr (Sum.inl i))
      rw [mulVec_fullKKTMatrix_inr_inl, fullKKTRhs_inr_inl] at hi
      simp only [mulVec_reducedKKTMatrix_inr_inl, Pi.sub_apply, reducedKKTRhs_inr_inl]
      linarith
    · have hj := congr_fun hfull (Sum.inr (Sum.inr j.1))
      have hj_act : j.1 ∈ mixedQPActiveSet C d z := (hmem j.1).mp j.2
      have hpos : mu j.1 ≠ 0 :=
        (hasMixedQPStrictComplementarity_iff.mp hnd.hasStrictComplementarity j.1 hj_act).ne'
      rw [mulVec_fullKKTMatrix_inr_inr, fullKKTRhs_inr_inr,
        sub_eq_zero.mpr (mem_mixedQPActiveSet_iff.mp hj_act), zero_mul, add_zero] at hj
      have heq : (C *ᵥ dz) j.1 = -((dC *ᵥ z) j.1 - dd j.1) :=
        mul_left_cancel₀ hpos (by linarith)
      simp only [mulVec_reducedKKTMatrix_inr_inr, Pi.sub_apply, reducedKKTRhs_inr_inr]
      rw [activeSubmatrix_mulVec_apply, activeSubmatrix_mulVec_apply, heq]
      ring
  · rintro ⟨hdmu_zero, hred⟩
    ext (i | i | j)
    · have hi := congr_fun hred (Sum.inl i)
      rw [mulVec_reducedKKTMatrix_inl, Pi.sub_apply, reducedKKTRhs_inl,
        mulVec_reducedKKTMatrix_inl] at hi
      rw [mulVec_fullKKTMatrix_inl, fullKKTRhs_inl, hsum_dC dmu hdmu_zero, hsum_dCmu]
      simp only [Pi.add_apply] at hi ⊢
      linarith
    · have hi := congr_fun hred (Sum.inr (Sum.inl i))
      rw [mulVec_reducedKKTMatrix_inr_inl, Pi.sub_apply, reducedKKTRhs_inr_inl,
        mulVec_reducedKKTMatrix_inr_inl] at hi
      rw [mulVec_fullKKTMatrix_inr_inl, fullKKTRhs_inr_inl]
      linarith
    · rw [mulVec_fullKKTMatrix_inr_inr, fullKKTRhs_inr_inr]
      by_cases hj : j ∈ J
      · have hj_act : j ∈ mixedQPActiveSet C d z := (hmem j).mp hj
        have hbot := congr_fun hred (Sum.inr (Sum.inr ⟨j, hj⟩))
        simp only [mulVec_reducedKKTMatrix_inr_inr, Pi.sub_apply, reducedKKTRhs_inr_inr] at hbot
        rw [activeSubmatrix_mulVec_apply, activeSubmatrix_mulVec_apply] at hbot
        rw [sub_eq_zero.mpr (mem_mixedQPActiveSet_iff.mp hj_act), zero_mul, add_zero]
        have heq : (C *ᵥ dz) j = -((dC *ᵥ z) j - dd j) := by linarith
        rw [heq]; ring
      · have hnj : j ∉ mixedQPActiveSet C d z := (hmem j).not.mp hj
        rw [hdmu_zero j hj, hmu_zero j hnj, zero_mul, mul_zero, add_zero, zero_mul, neg_zero]

/-- Presence of any weakly active inequality constraint (`j ∈ mixedQPActiveSet C d z` with
`mu j = 0`) makes `fullKKTMatrix P A C d z mu` singular (`sections/preliminaries.tex:69`). -/
theorem not_isUnit_fullKKTMatrix_of_weaklyActive [DecidableEq ι] [DecidableEq ιEq]
    (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (mu : ιIneq → ℝ) {j₀ : ιIneq} (hj₀ : j₀ ∈ mixedQPActiveSet C d z)
    (hmu₀ : mu j₀ = 0) : ¬ IsUnit (fullKKTMatrix P A C d z mu) := by
  intro hu
  have huT : IsUnit (fullKKTMatrix P A C d z mu)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (fullKKTMatrix P A C d z mu).isUnit_iff_isUnit_det.mp hu
  have hinjT : Function.Injective (fullKKTMatrix P A C d z mu)ᵀ.mulVec :=
    (fullKKTMatrix P A C d z mu)ᵀ.mulVec_injective_iff_isUnit.mpr huT
  let e : ι ⊕ (ιEq ⊕ ιIneq) → ℝ := Pi.single (Sum.inr (Sum.inr j₀)) 1
  have hzero : (fullKKTMatrix P A C d z mu)ᵀ *ᵥ e = 0 := by
    ext (i | i | j)
    · simp only [e, mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rw [fullKKTMatrix_def, fromBlocks_apply₂₁, Matrix.of_apply]
      dsimp only [Sum.elim]
      rw [hmu₀, zero_mul]
    · simp only [e, mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rw [fullKKTMatrix_def, fromBlocks_apply₂₂, fromBlocks_apply₂₁]; simp
    · simp only [e, mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rw [fullKKTMatrix_def, fromBlocks_apply₂₂, fromBlocks_apply₂₂]
      by_cases hj : j₀ = j
      · subst hj
        simp [sub_eq_zero.mpr (mem_mixedQPActiveSet_iff.mp hj₀)]
      · simp [Matrix.diagonal_apply_ne _ hj]
  have he0 := congr_fun (hinjT (hzero.trans (mulVec_zero _).symm)) (Sum.inr (Sum.inr j₀))
  simp [e] at he0

/-- Under `P.PosDef`, `IsMixedQPKKT`, and active LICQ, `fullKKTMatrix` is invertible iff strict
complementarity holds (`sections/preliminaries.tex:69`: exact degeneracy at weakly active
constraints). -/
theorem isUnit_fullKKTMatrix_iff_strictComplementarity [DecidableEq ι] [DecidableEq ιEq]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) (hlicq : HasMixedQPActiveLICQ A C d z) :
    IsUnit (fullKKTMatrix P A C d z mu) ↔ HasMixedQPStrictComplementarity C d z mu := by
  refine ⟨fun hu ↦ ?_, fun hsc ↦
    isUnit_fullKKTMatrix_of_isNondegenerate (isNondegenerateMixedQPKKT_iff.mpr
      ⟨hP, hkkt, hlicq, hsc⟩)⟩
  rw [hasMixedQPStrictComplementarity_iff]
  intro j hj
  refine lt_of_le_of_ne (hkkt.mu_nonneg j) fun h0 ↦ ?_
  exact not_isUnit_fullKKTMatrix_of_weaklyActive P A C d z mu hj h0.symm hu

end FullKKTDerivativeEquiv

/-! ### 5. Residuals and Duality Gap (`sections/appendix.tex:272-278`) -/

section ResidualsAndDualityGap

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

/-- Equality constraint residual `‖A *ᵥ z - b‖_∞` (`sections/appendix.tex:274`). -/
noncomputable def eqPrimalResidual (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (z : ι → ℝ) : ℝ :=
  ‖A *ᵥ z - b‖

lemma eqPrimalResidual_def (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (z : ι → ℝ) :
    eqPrimalResidual A b z = ‖A *ᵥ z - b‖ := by rfl

/-- Inequality violation residual `[C *ᵥ z - d]_+` in `ℓ_∞` (`sections/appendix.tex:274`). -/
noncomputable def ineqPrimalResidual (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun j ↦ Real.toNNReal ((C *ᵥ z) j - d j) : NNReal) : ℝ)

lemma ineqPrimalResidual_def (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    ineqPrimalResidual C d z =
      ((Finset.univ.sup fun j ↦ Real.toNNReal ((C *ᵥ z) j - d j) : NNReal) : ℝ) := by rfl

/-- Combined primal residual `r_p = max ‖A *ᵥ z - b‖_∞ [C *ᵥ z - d]_+`
(`sections/appendix.tex:274`). -/
noncomputable def primalResidual (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) : ℝ :=
  max (eqPrimalResidual A b z) (ineqPrimalResidual C d z)

lemma primalResidual_def (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    primalResidual A b C d z = max (eqPrimalResidual A b z) (ineqPrimalResidual C d z) := by rfl

/-- Dual stationarity residual `r_d = ‖P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu‖_∞`
(`sections/appendix.tex:275`). -/
noncomputable def dualResidual (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) : ℝ :=
  ‖P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu‖

lemma dualResidual_def (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    dualResidual P q A C z lam mu = ‖P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu‖ := by rfl

/-- Duality gap metric `r_g = |zᵀ P z + qᵀ z + bᵀ lam + dᵀ mu|`
(`sections/appendix.tex:276`). -/
def dualityGap (P : Matrix ι ι ℝ) (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) : ℝ :=
  |z ⬝ᵥ (P *ᵥ z) + q ⬝ᵥ z + b ⬝ᵥ lam + d ⬝ᵥ mu|

lemma dualityGap_def (P : Matrix ι ι ℝ) (q : ι → ℝ) (b : ιEq → ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    dualityGap P q b d z lam mu = |z ⬝ᵥ (P *ᵥ z) + q ⬝ᵥ z + b ⬝ᵥ lam + d ⬝ᵥ mu| := by rfl

lemma eqPrimalResidual_nonneg (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (z : ι → ℝ) :
    0 ≤ eqPrimalResidual A b z := by
  rw [eqPrimalResidual_def]; exact norm_nonneg _

lemma ineqPrimalResidual_nonneg (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) :
    0 ≤ ineqPrimalResidual C d z := by
  rw [ineqPrimalResidual_def]; exact NNReal.coe_nonneg _

/-- Zero primal residual characterizes mixed QP feasibility (`r_p = 0 ↔ IsMixedQPFeasible`). -/
theorem primalResidual_eq_zero_iff (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (z : ι → ℝ) :
    primalResidual A b C d z = 0 ↔ IsMixedQPFeasible A b C d z := by
  rw [primalResidual_def, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
  have hle : max (eqPrimalResidual A b z) (ineqPrimalResidual C d z) = 0 ↔
      eqPrimalResidual A b z = 0 ∧ ineqPrimalResidual C d z = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h.1, h.2]⟩
    have h1 := le_max_left (eqPrimalResidual A b z) (ineqPrimalResidual C d z)
    have h2 := le_max_right (eqPrimalResidual A b z) (ineqPrimalResidual C d z)
    exact ⟨le_antisymm (h ▸ h1) (eqPrimalResidual_nonneg A b z),
      le_antisymm (h ▸ h2) (ineqPrimalResidual_nonneg C d z)⟩
  rw [hle, eqPrimalResidual_def, ineqPrimalResidual_def, norm_eq_zero, sub_eq_zero,
    NNReal.coe_eq_zero, ← NNReal.bot_eq_zero, Finset.sup_eq_bot_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, Bot.bot, Real.toNNReal_eq_zero, sub_nonpos]

/-- Zero dual residual characterizes KKT stationarity. -/
theorem dualResidual_eq_zero_iff (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    dualResidual P q A C z lam mu = 0 ↔ P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0 := by
  rw [dualResidual_def, norm_eq_zero]

/-- Exact complementary slackness identity for the duality gap under primal equality feasibility
and dual stationarity (`sections/appendix.tex:276-278`). -/
theorem dualityGap_eq_comp_slack {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ}
    {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} (hEq : A *ᵥ z = b)
    (hstat : P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0) :
    dualityGap P q b d z lam mu = |mu ⬝ᵥ (d - C *ᵥ z)| := by
  have hz : z ⬝ᵥ (P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu) = 0 := by
    rw [hstat, dotProduct_zero]
  rw [dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_comm z (Aᵀ *ᵥ lam), transpose_mulVec_dotProduct A lam z, hEq,
    dotProduct_comm z (Cᵀ *ᵥ mu), transpose_mulVec_dotProduct C mu z] at hz
  have hval : z ⬝ᵥ (P *ᵥ z) + q ⬝ᵥ z + b ⬝ᵥ lam + d ⬝ᵥ mu = mu ⬝ᵥ (d - C *ᵥ z) := by
    rw [dotProduct_comm q z, dotProduct_comm b lam, dotProduct_comm d mu, dotProduct_sub] at *
    linarith
  rw [dualityGap_def, hval]

/-- Under primal feasibility (`A*z = b`, `C*z ≤ d`), dual nonnegativity (`0 ≤ mu`), and
stationarity, zero duality gap `r_g = 0` is necessary and sufficient for KKT optimality
(`sections/appendix.tex:278`). -/
theorem dualityGap_eq_zero_iff_isMixedQPKKT {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hfeas : IsMixedQPFeasible A b C d z) (hmu : ∀ j, 0 ≤ mu j)
    (hstat : P *ᵥ z + q + Aᵀ *ᵥ lam + Cᵀ *ᵥ mu = 0) :
    dualityGap P q b d z lam mu = 0 ↔ IsMixedQPKKT P q A b C d z lam mu := by
  rw [dualityGap_eq_comp_slack hfeas.eq_feasible hstat, abs_eq_zero]
  have hterms : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ mu j * (d j - (C *ᵥ z) j) :=
    fun j _ ↦ mul_nonneg (hmu j) (sub_nonneg.mpr (hfeas.ineq_feasible j))
  constructor
  · intro hgap
    rw [isMixedQPKKT_iff]
    refine ⟨hfeas, hmu, fun j ↦ ?_, hstat⟩
    have hj : mu j * (d j - (C *ᵥ z) j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hgap j (Finset.mem_univ j)
    linarith
  · intro hkkt
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hc := hkkt.comp_slack j
      simp only [Pi.sub_apply]
      linarith

/-- Complete residual characterization of `IsMixedQPKKT`: nonnegativity of `mu` together with
vanishing primal residual, dual residual, and duality gap. -/
theorem isMixedQPKKT_iff_residuals_eq_zero (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    IsMixedQPKKT P q A b C d z lam mu ↔
      (∀ j, 0 ≤ mu j) ∧ primalResidual A b C d z = 0 ∧
        dualResidual P q A C z lam mu = 0 ∧ dualityGap P q b d z lam mu = 0 := by
  constructor
  · intro hkkt
    refine ⟨hkkt.mu_nonneg, (primalResidual_eq_zero_iff A b C d z).mpr hkkt.feasible,
      (dualResidual_eq_zero_iff P q A C z lam mu).mpr hkkt.stationarity,
      (dualityGap_eq_zero_iff_isMixedQPKKT hkkt.feasible hkkt.mu_nonneg
        hkkt.stationarity).mpr hkkt⟩
  · rintro ⟨hmu, hrp, hrd, hrg⟩
    have hfeas := (primalResidual_eq_zero_iff A b C d z).mp hrp
    have hstat := (dualResidual_eq_zero_iff P q A C z lam mu).mp hrd
    exact (dualityGap_eq_zero_iff_isMixedQPKKT hfeas hmu hstat).mp hrg

end ResidualsAndDualityGap

end Papers.arxiv_2410_06324
