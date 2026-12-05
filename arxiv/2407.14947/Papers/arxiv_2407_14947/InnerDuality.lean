module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu,
   and Chaoyue Zhao, "A Distributionally Robust Optimization Framework for Stochastic Assessment
   of Power System Flexibility in Economic Dispatch", arXiv:2407.14947 (v1),
   https://arxiv.org/abs/2407.14947v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14947.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Inner Violation LP Attainment, Strong Duality, and Deterministic Flexibility

Primal attainment, strong linear programming duality, zero-violation characterizations, global
convexity, and deterministic flexibility attainment for the power system flexibility model of
Zhao, Fan, Ding, Liu, and Zhao (`arXiv:2407.14947v1`, Section II-B) under standard Lean axioms:

1. **Free-variable splitting**: `Papers.arxiv_2407_14947.splitFreeConstraintMatrices` and exact
   equivalence between unconstrained and sign-constrained violation LPs.
2. **Inner LP primal-dual attainment and strong duality `(3) ↔ (9)`**: simultaneous primal-dual
   attainment for `phiNonneg` vs `IsDualMasFeasibleLiteral` and `phi` vs `IsDualMasFeasibleEq`.
3. **Zero-violation characterization, convexity, and deterministic flexibility attainment**:
   `phi_eq_zero_iff`, `phiNonneg_eq_zero_iff`, `convexOn_univ_phi`, `convexOn_univ_phiNonneg`,
   `isDetFlexFeasible_iff_forall_exists`, `IsDetFlexFeasible.anti_lam`,
   `IsDetFlexFeasible.anti_deltaD`, `isGreatest_detFlexOpt`, and `isGreatest_detFlexOptNonneg`.

## Main declarations

- `Papers.arxiv_2407_14947.splitFreeConstraintMatrices`,
  `Papers.arxiv_2407_14947.isDualMasFeasibleLiteral_splitFreeConstraintMatrices_iff`,
  `Papers.arxiv_2407_14947.phiNonneg_splitFreeConstraintMatrices`.
- `Papers.arxiv_2407_14947.exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq`,
  `Papers.arxiv_2407_14947.exists_isViolationPrimalFeasible_and_dualMasEq_eq`,
  `Papers.arxiv_2407_14947.dualMasObj_le_phi_of_isDualMasFeasibleEq`,
  `Papers.arxiv_2407_14947.phi_eq_sSup_dualMasEq`,
  `Papers.arxiv_2407_14947.exists_isDualMasFeasibleEq_isGreatest`,
  `Papers.arxiv_2407_14947.dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral`,
  `Papers.arxiv_2407_14947.phiNonneg_eq_sSup_dualMasLiteral`,
  `Papers.arxiv_2407_14947.exists_isDualMasFeasibleLiteral_isGreatest`.
- `Papers.arxiv_2407_14947.phi_eq_zero_iff`, `Papers.arxiv_2407_14947.phiNonneg_eq_zero_iff`,
  `Papers.arxiv_2407_14947.convexOn_univ_phi`,
  `Papers.arxiv_2407_14947.convexOn_univ_phiNonneg`,
  `Papers.arxiv_2407_14947.isDetFlexFeasible_iff_forall_exists`,
  `Papers.arxiv_2407_14947.IsDetFlexFeasible.anti_lam`,
  `Papers.arxiv_2407_14947.IsDetFlexFeasible.anti_deltaD`,
  `Papers.arxiv_2407_14947.isGreatest_detFlexOpt`,
  `Papers.arxiv_2407_14947.isGreatest_detFlexOptNonneg`.

## Source correspondence

- `arXiv:2407.14947v1`:
  - Section II-B: primal attainment, strong LP duality vs `\label{dualmas}`,
    zero-violation equivalences, convexity, and deterministic flexibility properties.

## Formalization Notes

- As documented in `Papers/arxiv_2407_14947/Defs.lean`, `(9b)` writes
  `A₁ᵀ μ + A₂ᵀ ν ≤ 0` (paired with `x ≥ 0`: `phiNonneg` / `IsDualMasFeasibleLiteral`), whereas
  `(3)` leaves `x` unconstrained (paired with `A₁ᵀ μ + A₂ᵀ ν = 0`:
  `phi` / `IsDualMasFeasibleEq`). Both pairs and `splitFreeConstraintMatrices` are proved below.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2407_14947
/-! ### 1. Inner Violation LP Attainment, Strong Duality, and Deterministic Flexibility -/

section InnerLPDuality

section SplitFreeDefs

variable {B Kx M₁ M₂ : Type*}

/-- Standard variable-splitting transformation `x = x⁺ - x⁻` (`x⁺, x⁻ ≥ 0`) converting an
unconstrained `ConstraintMatrices B Kx M₁ M₂` instance into a sign-constrained instance on
`Kx ⊕ Kx`. -/
def splitFreeConstraintMatrices (M : ConstraintMatrices B Kx M₁ M₂) :
    ConstraintMatrices B (Kx ⊕ Kx) M₁ M₂ where
  A₁ := Matrix.of fun m k ↦ Sum.elim (M.A₁ m) (-M.A₁ m) k
  h₁ := M.h₁
  H₁ := M.H₁
  A₂ := Matrix.of fun m k ↦ Sum.elim (M.A₂ m) (-M.A₂ m) k
  h₂ := M.h₂
  H₂ := M.H₂

lemma splitFreeConstraintMatrices_def (M : ConstraintMatrices B Kx M₁ M₂) :
    splitFreeConstraintMatrices M =
      { A₁ := Matrix.of fun m k ↦ Sum.elim (M.A₁ m) (-M.A₁ m) k, h₁ := M.h₁, H₁ := M.H₁,
        A₂ := Matrix.of fun m k ↦ Sum.elim (M.A₂ m) (-M.A₂ m) k, h₂ := M.h₂, H₂ := M.H₂ } := rfl

@[simp] lemma splitFreeConstraintMatrices_h₁ (M : ConstraintMatrices B Kx M₁ M₂) :
    (splitFreeConstraintMatrices M).h₁ = M.h₁ := rfl
@[simp] lemma splitFreeConstraintMatrices_H₁ (M : ConstraintMatrices B Kx M₁ M₂) :
    (splitFreeConstraintMatrices M).H₁ = M.H₁ := rfl
@[simp] lemma splitFreeConstraintMatrices_h₂ (M : ConstraintMatrices B Kx M₁ M₂) :
    (splitFreeConstraintMatrices M).h₂ = M.h₂ := rfl
@[simp] lemma splitFreeConstraintMatrices_H₂ (M : ConstraintMatrices B Kx M₁ M₂) :
    (splitFreeConstraintMatrices M).H₂ = M.H₂ := rfl

private lemma splitFree_mulVec_A₁ [Fintype Kx] (M : ConstraintMatrices B Kx M₁ M₂)
    (xSplit : Kx ⊕ Kx → ℝ) :
    (splitFreeConstraintMatrices M).A₁ *ᵥ xSplit =
      M.A₁ *ᵥ fun k ↦ xSplit (.inl k) - xSplit (.inr k) := by
  ext m
  simp only [splitFreeConstraintMatrices_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    mul_sub, Finset.sum_sub_distrib]
  ring

private lemma splitFree_mulVec_A₂ [Fintype Kx] (M : ConstraintMatrices B Kx M₁ M₂)
    (xSplit : Kx ⊕ Kx → ℝ) :
    (splitFreeConstraintMatrices M).A₂ *ᵥ xSplit =
      M.A₂ *ᵥ fun k ↦ xSplit (.inl k) - xSplit (.inr k) := by
  ext m
  simp only [splitFreeConstraintMatrices_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    mul_sub, Finset.sum_sub_distrib]
  ring

end SplitFreeDefs

private noncomputable def stdLpMat {B Kx M₁ M₂ : Type*}
    (M : ConstraintMatrices B Kx M₁ M₂) :
    Matrix (M₁ ⊕ M₂) (Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂) ℝ :=
  let _ := Classical.decEq M₁; let _ := Classical.decEq M₂
  Matrix.of fun r c ↦ match r, c with
    | .inl m₁, .inl k => M.A₁ m₁ k
    | .inl m₁, .inr (.inl m₁') => if m₁ = m₁' then -1 else 0
    | .inl m₁, .inr (.inr (.inl m₁')) => if m₁ = m₁' then 1 else 0
    | .inl _, .inr (.inr (.inr _)) => 0
    | .inr m₂, .inl k => M.A₂ m₂ k
    | .inr _, .inr (.inl _) => 0
    | .inr _, .inr (.inr (.inl _)) => 0
    | .inr m₂, .inr (.inr (.inr (.inl m₂'))) => if m₂ = m₂' then 1 else 0
    | .inr m₂, .inr (.inr (.inr (.inr m₂'))) => if m₂ = m₂' then -1 else 0

private def stdLpRhs {B Kx M₁ M₂ : Type*} [Fintype B]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) : M₁ ⊕ M₂ → ℝ :=
  Sum.elim (M.h₁ + M.H₁ *ᵥ ξ) (M.h₂ + M.H₂ *ᵥ ξ)

private def stdLpCost {Kx M₁ M₂ : Type*} : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 1 | .inr (.inr (.inr (.inr _))) => 1

private lemma stdLpMat_mulVec_inl {B Kx M₁ M₂ : Type*} [Fintype Kx] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (z : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ) (m₁ : M₁) :
    (stdLpMat M *ᵥ z) (.inl m₁) =
      (M.A₁ *ᵥ fun k ↦ z (.inl k)) m₁ - z (.inr (.inl m₁)) + z (.inr (.inr (.inl m₁))) := by
  classical
  simp only [stdLpMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  ring

private lemma stdLpMat_mulVec_inr {B Kx M₁ M₂ : Type*} [Fintype Kx] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (z : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ) (m₂ : M₂) :
    (stdLpMat M *ᵥ z) (.inr m₂) =
      (M.A₂ *ᵥ fun k ↦ z (.inl k)) m₂ + z (.inr (.inr (.inr (.inl m₂)))) -
        z (.inr (.inr (.inr (.inr m₂)))) := by
  classical
  simp only [stdLpMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, zero_add]
  ring

private lemma stdLpCost_dotProduct {Kx M₁ M₂ : Type*} [Fintype Kx] [Fintype M₁] [Fintype M₂]
    (z : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ) :
    (stdLpCost : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ) ⬝ᵥ z =
      ({ u₁ := fun m ↦ z (.inr (.inl m)),
         u₂Pos := fun m ↦ z (.inr (.inr (.inr (.inl m)))),
         u₂Neg := fun m ↦ z (.inr (.inr (.inr (.inr m)))) } : ViolationSlack M₁ M₂).total := by
  simp only [stdLpCost, dotProduct, Fintype.sum_sum_type, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add, ViolationSlack.total_apply]
  ring

private lemma stdLpRhs_dotProduct {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (y : M₁ ⊕ M₂ → ℝ) :
    stdLpRhs M ξ ⬝ᵥ y = dualMasObj M ξ (fun m ↦ y (.inl m)) (fun m ↦ y (.inr m)) := by
  simp [stdLpRhs, dualMasObj_apply, dotProduct, Fintype.sum_sum_type]

private lemma isDualFeasible_stdLp_iff {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {y : M₁ ⊕ M₂ → ℝ} :
    LinearProgramming.IsDualFeasible (stdLpMat M) stdLpCost y ↔
      IsDualMasFeasibleLiteral M (fun m ↦ y (.inl m)) (fun m ↦ y (.inr m)) := by
  classical
  rw [LinearProgramming.isDualFeasible_iff, isDualMasFeasibleLiteral_iff]
  have hrow : ∀ r : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂, ((stdLpMat M)ᵀ *ᵥ y) r = match r with
      | .inl k => (M.A₁ᵀ *ᵥ fun m ↦ y (.inl m)) k + (M.A₂ᵀ *ᵥ fun m ↦ y (.inr m)) k
      | .inr (.inl m₁) => -y (.inl m₁)
      | .inr (.inr (.inl m₁)) => y (.inl m₁)
      | .inr (.inr (.inr (.inl m₂))) => y (.inr m₂)
      | .inr (.inr (.inr (.inr m₂))) => -y (.inr m₂) := by
    rintro (k | m₁ | m₁ | m₂ | m₂) <;>
      simp [stdLpMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp_rw [hrow]
  constructor
  · intro hy
    refine ⟨fun k ↦ hy (.inl k), fun m₁ ↦ ⟨?_, hy (.inr (.inr (.inl m₁)))⟩,
      fun m₂ ↦ ⟨?_, hy (.inr (.inr (.inr (.inl m₂))))⟩⟩
    · have h := hy (.inr (.inl m₁)); dsimp [stdLpCost] at h; linarith
    · have h := hy (.inr (.inr (.inr (.inr m₂)))); dsimp [stdLpCost] at h; linarith
  · rintro ⟨hk, hμ, hν⟩ (k | m₁ | m₁ | m₂ | m₂)
    · exact hk k
    · change -y (.inl m₁) ≤ 1; linarith [(hμ m₁).1]
    · exact (hμ m₁).2
    · exact (hν m₂).2
    · change -y (.inr m₂) ≤ 1; linarith [(hν m₂).1]

private lemma dualMasObj_combo {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ₁ ξ₂ : B → ℝ) (a b : ℝ) (hab : a + b = 1)
    (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    dualMasObj M (a • ξ₁ + b • ξ₂) μ ν =
      a * dualMasObj M ξ₁ μ ν + b * dualMasObj M ξ₂ μ ν := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [dualMasObj_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

private lemma slack_eq_zero_of_total_eq_zero {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    {u : ViolationSlack M₁ M₂} (hu : u.IsNonneg) (htot : u.total = 0) :
    (∀ m, u.u₁ m = 0) ∧ (∀ m, u.u₂Pos m = 0) ∧ ∀ m, u.u₂Neg m = 0 := by
  rcases hu with ⟨hu₁, hu₂P, hu₂N⟩
  rw [ViolationSlack.total_apply] at htot
  have h1 : 0 ≤ ∑ m, u.u₁ m := Finset.sum_nonneg fun m _ ↦ hu₁ m
  have h2 : 0 ≤ ∑ m, u.u₂Pos m := Finset.sum_nonneg fun m _ ↦ hu₂P m
  have h3 : 0 ≤ ∑ m, u.u₂Neg m := Finset.sum_nonneg fun m _ ↦ hu₂N m
  exact ⟨fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ hu₁ m').mp (by linarith) m
      (Finset.mem_univ m),
    fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ hu₂P m').mp (by linarith) m
      (Finset.mem_univ m),
    fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ hu₂N m').mp (by linarith) m
      (Finset.mem_univ m)⟩

/-- Literal dual feasibility `(9b)–(9c)` on `splitFreeConstraintMatrices M` is equivalent to exact
equality dual feasibility `IsDualMasFeasibleEq M μ ν` on `M`. -/
theorem isDualMasFeasibleLiteral_splitFreeConstraintMatrices_iff
    {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {μ : M₁ → ℝ} {ν : M₂ → ℝ} :
    IsDualMasFeasibleLiteral (splitFreeConstraintMatrices M) μ ν ↔
      IsDualMasFeasibleEq M μ ν := by
  rw [isDualMasFeasibleLiteral_iff, isDualMasFeasibleEq_iff, Sum.forall]
  refine and_congr ?_ Iff.rfl
  have hinl (k : Kx) :
      ((splitFreeConstraintMatrices M).A₁ᵀ *ᵥ μ) (.inl k) +
        ((splitFreeConstraintMatrices M).A₂ᵀ *ᵥ ν) (.inl k) =
      (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k := by
    simp [splitFreeConstraintMatrices_def, Matrix.mulVec, dotProduct]
  have hinr (k : Kx) :
      ((splitFreeConstraintMatrices M).A₁ᵀ *ᵥ μ) (.inr k) +
        ((splitFreeConstraintMatrices M).A₂ᵀ *ᵥ ν) (.inr k) =
      -((M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k) := by
    simp only [splitFreeConstraintMatrices_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  simp_rw [hinl, hinr]
  exact ⟨fun ⟨h1, h2⟩ k ↦ le_antisymm (h1 k) (by linarith [h2 k]),
    fun h ↦ ⟨fun k ↦ (h k).le, fun k ↦ by linarith [h k]⟩⟩

@[simp] theorem dualMasObj_splitFreeConstraintMatrices
    {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    dualMasObj (splitFreeConstraintMatrices M) ξ μ ν = dualMasObj M ξ μ ν := rfl

section StdLpMain

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

private lemma isPrimalFeasible_stdLp_of_nonnegViolation {M : ConstraintMatrices B Kx M₁ M₂}
    {ξ : B → ℝ} {x : Kx → ℝ} {u : ViolationSlack M₁ M₂}
    (h : IsNonnegViolationPrimalFeasible M ξ x u) :
    LinearProgramming.IsPrimalFeasible (stdLpMat M) (stdLpRhs M ξ)
      (Sum.elim x (Sum.elim u.u₁ (Sum.elim
        (fun m ↦ M.h₁ m + (M.H₁ *ᵥ ξ) m - ((M.A₁ *ᵥ x) m - u.u₁ m))
        (Sum.elim u.u₂Pos u.u₂Neg)))) := by
  rcases h with ⟨hx, hineq, heq, hu₁, hu₂P, hu₂N⟩
  refine ⟨funext fun r ↦ ?_, ?_⟩
  · cases r with
    | inl m₁ => rw [stdLpMat_mulVec_inl]; simp [stdLpRhs]
    | inr m₂ => rw [stdLpMat_mulVec_inr]; exact heq m₂
  · rintro (k | m₁ | m₁ | m₂ | m₂)
    exacts [hx k, hu₁ m₁, sub_nonneg.mpr (hineq m₁), hu₂P m₂, hu₂N m₂]

private lemma isNonnegViolationPrimalFeasible_of_stdLp {M : ConstraintMatrices B Kx M₁ M₂}
    {ξ : B → ℝ} {z : Kx ⊕ M₁ ⊕ M₁ ⊕ M₂ ⊕ M₂ → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (stdLpMat M) (stdLpRhs M ξ) z) :
    IsNonnegViolationPrimalFeasible M ξ (fun k ↦ z (.inl k))
      { u₁ := fun m ↦ z (.inr (.inl m)),
        u₂Pos := fun m ↦ z (.inr (.inr (.inr (.inl m)))),
        u₂Neg := fun m ↦ z (.inr (.inr (.inr (.inr m)))) } := by
  rcases hz with ⟨hEq, hnn⟩
  refine ⟨fun k ↦ hnn (.inl k), fun m₁ ↦ ?_, fun m₂ ↦ ?_,
    fun m₁ ↦ hnn (.inr (.inl m₁)), fun m₂ ↦ hnn (.inr (.inr (.inr (.inl m₂)))),
    fun m₂ ↦ hnn (.inr (.inr (.inr (.inr m₂))))⟩
  · have hm := congrFun hEq (.inl m₁); rw [stdLpMat_mulVec_inl] at hm
    simp only [stdLpRhs, Sum.elim_inl, Pi.add_apply] at hm
    linarith [hnn (.inr (.inr (.inl m₁)))]
  · have hm := congrFun hEq (.inr m₂); rw [stdLpMat_mulVec_inr] at hm
    simpa only [stdLpRhs, Sum.elim_inr, Pi.add_apply] using hm

/-- **Simultaneous primal attainment and strong LP duality for `phiNonneg` (`x ≥ 0`)**: for every
`M` and `ξ`, there exist primal feasible `(x, u)` with `x ≥ 0` and dual feasible `(μ, ν)` for the
literal dual `(9b)–(9c)` attaining `u.total = phiNonneg M ξ` and
`dualMasObj M ξ μ ν = phiNonneg M ξ`. -/
theorem exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    ∃ (x : Kx → ℝ) (u : ViolationSlack M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ),
      IsNonnegViolationPrimalFeasible M ξ x u ∧ IsDualMasFeasibleLiteral M μ ν ∧
      u.total = phiNonneg M ξ ∧ dualMasObj M ξ μ ν = phiNonneg M ξ := by
  have hP : ∃ z, LinearProgramming.IsPrimalFeasible (stdLpMat M) (stdLpRhs M ξ) z :=
    ⟨_, isPrimalFeasible_stdLp_of_nonnegViolation
      (isNonnegViolationPrimalFeasible_canonicalViolationSlack M ξ (x := 0) (fun _ ↦ le_rfl))⟩
  have hbdd : BddBelow ((stdLpCost ⬝ᵥ ·) ''
      {z | LinearProgramming.IsPrimalFeasible (stdLpMat M) (stdLpRhs M ξ) z}) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; change 0 ≤ stdLpCost ⬝ᵥ z; rw [stdLpCost_dotProduct]
           exact ViolationSlack.total_nonneg (isNonnegViolationPrimalFeasible_of_stdLp hz).2.2.2⟩
  obtain ⟨z, y, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd
  let x : Kx → ℝ := fun k ↦ z (.inl k)
  let u : ViolationSlack M₁ M₂ :=
    { u₁ := fun m ↦ z (.inr (.inl m)), u₂Pos := fun m ↦ z (.inr (.inr (.inr (.inl m)))),
      u₂Neg := fun m ↦ z (.inr (.inr (.inr (.inr m)))) }
  have hxu := isNonnegViolationPrimalFeasible_of_stdLp hzOpt.isPrimalFeasible
  have hutot : u.total = phiNonneg M ξ := by
    rw [phiNonneg_def]
    refine le_antisymm (le_csInf ⟨_, (x, u), hxu, rfl⟩ ?_)
      (csInf_le ⟨0, by rintro _ ⟨⟨_, u'⟩, h', rfl⟩; exact u'.total_nonneg h'.2.2.2⟩
        ⟨(x, u), hxu, rfl⟩)
    rintro _ ⟨⟨x', u'⟩, hxu', rfl⟩
    have hle := hzOpt.le_dotProduct (isPrimalFeasible_stdLp_of_nonnegViolation hxu')
    rw [stdLpCost_dotProduct, stdLpCost_dotProduct] at hle
    simpa only [u, Sum.elim_inl, Sum.elim_inr] using hle
  exact ⟨x, u, fun m ↦ y (.inl m), fun m ↦ y (.inr m), hxu,
    isDualFeasible_stdLp_iff.mp hyOpt.isDualFeasible, hutot,
    by rw [← stdLpRhs_dotProduct, ← hEq, stdLpCost_dotProduct, hutot]⟩

/-- Weak LP duality for `phiNonneg`: `dualMasObj M ξ μ ν ≤ phiNonneg M ξ`. -/
theorem dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral
    {M : ConstraintMatrices B Kx M₁ M₂} (ξ : B → ℝ) {μ : M₁ → ℝ} {ν : M₂ → ℝ}
    (hdual : IsDualMasFeasibleLiteral M μ ν) :
    dualMasObj M ξ μ ν ≤ phiNonneg M ξ := by
  obtain ⟨x, u, _, _, hxu, _, hutot, _⟩ :=
    exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M ξ
  have hwd := LinearProgramming.weak_duality (isPrimalFeasible_stdLp_of_nonnegViolation hxu)
    (isDualFeasible_stdLp_iff (y := Sum.elim μ ν).mpr hdual)
  rw [stdLpRhs_dotProduct, stdLpCost_dotProduct] at hwd
  simpa only [Sum.elim_inl, Sum.elim_inr, hutot] using hwd

/-- Strong LP attainment for `phiNonneg` under `IsDualMasFeasibleLiteral`. -/
theorem exists_isDualMasFeasibleLiteral_isGreatest
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    ∃ (μ : M₁ → ℝ) (ν : M₂ → ℝ), IsDualMasFeasibleLiteral M μ ν ∧
      IsGreatest ((fun p : (M₁ → ℝ) × (M₂ → ℝ) ↦ dualMasObj M ξ p.1 p.2) ''
        {p | IsDualMasFeasibleLiteral M p.1 p.2}) (phiNonneg M ξ) := by
  obtain ⟨_, _, μ, ν, _, hμν, _, hEq⟩ :=
    exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M ξ
  exact ⟨μ, ν, hμν, ⟨⟨(μ, ν), hμν, hEq⟩, by
    rintro _ ⟨⟨_, _⟩, h', rfl⟩; exact dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ h'⟩⟩

/-- Strong LP `sSup` identity for `phiNonneg` (`(3)` with `x ≥ 0` vs `(9)`). -/
theorem phiNonneg_eq_sSup_dualMasLiteral (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phiNonneg M ξ = sSup ((fun p : (M₁ → ℝ) × (M₂ → ℝ) ↦ dualMasObj M ξ p.1 p.2) ''
      {p | IsDualMasFeasibleLiteral M p.1 p.2}) :=
  let ⟨_, _, _, hGreat⟩ := exists_isDualMasFeasibleLiteral_isGreatest M ξ; hGreat.csSup_eq.symm

/-- Variable-splitting identity: `phiNonneg (splitFreeConstraintMatrices M) ξ = phi M ξ`. -/
theorem phiNonneg_splitFreeConstraintMatrices (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phiNonneg (splitFreeConstraintMatrices M) ξ = phi M ξ := by
  rw [phiNonneg_eq_sInf_pointwiseViolation, phi_eq_sInf_pointwiseViolation]
  have hbddL : BddBelow ((pointwiseViolation (splitFreeConstraintMatrices M) ξ) ''
      {x : Kx ⊕ Kx → ℝ | ∀ k, 0 ≤ x k}) :=
    ⟨0, Set.forall_mem_image.mpr fun x _ ↦ pointwiseViolation_nonneg _ ξ x⟩
  have hbddR : BddBelow (Set.range (pointwiseViolation M ξ)) :=
    ⟨0, Set.forall_mem_range.mpr fun x ↦ pointwiseViolation_nonneg M ξ x⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_)
    (le_csInf ⟨_, 0, fun _ ↦ le_rfl, rfl⟩ ?_)
  · rintro _ ⟨x, rfl⟩
    let xSplit : Kx ⊕ Kx → ℝ := Sum.elim (fun k ↦ max (x k) 0) (fun k ↦ max (-x k) 0)
    have hdiff : (fun k ↦ xSplit (.inl k) - xSplit (.inr k)) = x := funext fun k ↦ by
      simp only [xSplit, Sum.elim_inl, Sum.elim_inr]
      rcases le_total 0 (x k) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    exact (csInf_le hbddL ⟨xSplit, fun k ↦ by cases k <;> exact le_max_right _ _, rfl⟩).trans_eq
      (by simp only [pointwiseViolation_eq, splitFree_mulVec_A₁, splitFree_mulVec_A₂, hdiff,
        splitFreeConstraintMatrices_h₁, splitFreeConstraintMatrices_H₁,
        splitFreeConstraintMatrices_h₂, splitFreeConstraintMatrices_H₂])
  · rintro _ ⟨xSplit, _, rfl⟩
    exact (csInf_le hbddR ⟨fun k ↦ xSplit (.inl k) - xSplit (.inr k), rfl⟩).trans_eq
      (by simp only [pointwiseViolation_eq, splitFree_mulVec_A₁, splitFree_mulVec_A₂,
        splitFreeConstraintMatrices_h₁, splitFreeConstraintMatrices_H₁,
        splitFreeConstraintMatrices_h₂, splitFreeConstraintMatrices_H₂])

/-- **Simultaneous primal attainment and strong LP duality for `phi` (unrestricted `x`)**: for every
`M` and `ξ`, there exist primal feasible `(x, u)` and dual feasible `(μ, ν)` satisfying
`IsDualMasFeasibleEq M μ ν` with `u.total = phi M ξ` and `dualMasObj M ξ μ ν = phi M ξ`. -/
theorem exists_isViolationPrimalFeasible_and_dualMasEq_eq
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    ∃ (x : Kx → ℝ) (u : ViolationSlack M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ),
      IsViolationPrimalFeasible M ξ x u ∧ IsDualMasFeasibleEq M μ ν ∧
      u.total = phi M ξ ∧ dualMasObj M ξ μ ν = phi M ξ := by
  obtain ⟨xSplit, u, μ, ν, hxSplit, hμν, hutot, hdual⟩ :=
    exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq (splitFreeConstraintMatrices M) ξ
  rw [phiNonneg_splitFreeConstraintMatrices] at hutot hdual
  exact ⟨fun k ↦ xSplit (.inl k) - xSplit (.inr k), u, μ, ν, by
    simpa only [isViolationPrimalFeasible_iff, splitFree_mulVec_A₁, splitFree_mulVec_A₂,
      splitFreeConstraintMatrices_h₁, splitFreeConstraintMatrices_H₁,
      splitFreeConstraintMatrices_h₂, splitFreeConstraintMatrices_H₂] using hxSplit.2,
    isDualMasFeasibleLiteral_splitFreeConstraintMatrices_iff.mp hμν, hutot, hdual⟩

/-- Weak LP duality for `phi`: `dualMasObj M ξ μ ν ≤ phi M ξ`. -/
theorem dualMasObj_le_phi_of_isDualMasFeasibleEq
    {M : ConstraintMatrices B Kx M₁ M₂} (ξ : B → ℝ) {μ : M₁ → ℝ} {ν : M₂ → ℝ}
    (hdual : IsDualMasFeasibleEq M μ ν) :
    dualMasObj M ξ μ ν ≤ phi M ξ := by
  rw [← phiNonneg_splitFreeConstraintMatrices, ← dualMasObj_splitFreeConstraintMatrices]
  exact dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ
    (isDualMasFeasibleLiteral_splitFreeConstraintMatrices_iff.mpr hdual)

/-- Strong LP attainment for `phi` under `IsDualMasFeasibleEq`. -/
theorem exists_isDualMasFeasibleEq_isGreatest (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    ∃ (μ : M₁ → ℝ) (ν : M₂ → ℝ), IsDualMasFeasibleEq M μ ν ∧
      IsGreatest ((fun p : (M₁ → ℝ) × (M₂ → ℝ) ↦ dualMasObj M ξ p.1 p.2) ''
        {p | IsDualMasFeasibleEq M p.1 p.2}) (phi M ξ) := by
  obtain ⟨_, _, μ, ν, _, hμν, _, hEq⟩ := exists_isViolationPrimalFeasible_and_dualMasEq_eq M ξ
  exact ⟨μ, ν, hμν, ⟨⟨(μ, ν), hμν, hEq⟩, by
    rintro _ ⟨⟨_, _⟩, h', rfl⟩; exact dualMasObj_le_phi_of_isDualMasFeasibleEq ξ h'⟩⟩

/-- Strong LP `sSup` identity for `phi` (`(3)` vs exact dual `(9)`). -/
theorem phi_eq_sSup_dualMasEq (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phi M ξ = sSup ((fun p : (M₁ → ℝ) × (M₂ → ℝ) ↦ dualMasObj M ξ p.1 p.2) ''
      {p | IsDualMasFeasibleEq M p.1 p.2}) :=
  let ⟨_, _, _, hGreat⟩ := exists_isDualMasFeasibleEq_isGreatest M ξ; hGreat.csSup_eq.symm

/-- **Exact zero-violation characterization for `phi`**: `phi M ξ = 0` holds iff there exists
`x : Kx → ℝ` satisfying `A₁ x ≤ h₁ + H₁ ξ` and `A₂ x = h₂ + H₂ ξ` without slack. -/
theorem phi_eq_zero_iff {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ} :
    phi M ξ = 0 ↔
      ∃ x : Kx → ℝ, (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
        ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m := by
  refine ⟨fun h0 ↦ ?_, phi_eq_zero_of_feasible⟩
  obtain ⟨x, u, _, _, ⟨hineq, heq, hu⟩, _, hutot, _⟩ :=
    exists_isViolationPrimalFeasible_and_dualMasEq_eq M ξ
  obtain ⟨hu₁0, hu₂P0, hu₂N0⟩ := slack_eq_zero_of_total_eq_zero hu (hutot.trans h0)
  exact ⟨x, fun m ↦ by linarith [hineq m, hu₁0 m], fun m ↦ by linarith [heq m, hu₂P0 m, hu₂N0 m]⟩

/-- **Exact zero-violation characterization for `phiNonneg`**: `phiNonneg M ξ = 0` holds iff there
exists `x ≥ 0` satisfying `A₁ x ≤ h₁ + H₁ ξ` and `A₂ x = h₂ + H₂ ξ` without slack. -/
theorem phiNonneg_eq_zero_iff {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ} :
    phiNonneg M ξ = 0 ↔
      ∃ x : Kx → ℝ, (∀ k, 0 ≤ x k) ∧
        (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
        ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m := by
  refine ⟨fun h0 ↦ ?_, phiNonneg_eq_zero_of_feasible⟩
  obtain ⟨x, u, _, _, ⟨hx, hineq, heq, hu⟩, _, hutot, _⟩ :=
    exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M ξ
  obtain ⟨hu₁0, hu₂P0, hu₂N0⟩ := slack_eq_zero_of_total_eq_zero hu (hutot.trans h0)
  exact ⟨x, hx, fun m ↦ by linarith [hineq m, hu₁0 m],
    fun m ↦ by linarith [heq m, hu₂P0 m, hu₂N0 m]⟩

/-- Convexity of `phi M` on `B → ℝ`. -/
theorem convexOn_univ_phi (M : ConstraintMatrices B Kx M₁ M₂) : ConvexOn ℝ Set.univ (phi M) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨_, _, μStar, νStar, _, hμνStar, _, hStar⟩ :=
    exists_isViolationPrimalFeasible_and_dualMasEq_eq M (a • ξ₁ + b • ξ₂)
  rw [← hStar, dualMasObj_combo M ξ₁ ξ₂ a b hab μStar νStar]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (dualMasObj_le_phi_of_isDualMasFeasibleEq ξ₁ hμνStar) ha)
    (mul_le_mul_of_nonneg_left (dualMasObj_le_phi_of_isDualMasFeasibleEq ξ₂ hμνStar) hb)

/-- Convexity of `phiNonneg M` on `B → ℝ`. -/
theorem convexOn_univ_phiNonneg (M : ConstraintMatrices B Kx M₁ M₂) :
    ConvexOn ℝ Set.univ (phiNonneg M) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨_, _, μStar, νStar, _, hμνStar, _, hStar⟩ :=
    exists_isNonnegViolationPrimalFeasible_and_dualMasLiteral_eq M (a • ξ₁ + b • ξ₂)
  rw [← hStar, dualMasObj_combo M ξ₁ ξ₂ a b hab μStar νStar]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ₁ hμνStar) ha)
    (mul_le_mul_of_nonneg_left
      (dualMasObj_le_phiNonneg_of_isDualMasFeasibleLiteral ξ₂ hμνStar) hb)

/-- **Exact recourse feasibility characterization of `IsDetFlexFeasible`** (Eq. `(2)`). -/
theorem isDetFlexFeasible_iff_forall_exists {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsDetFlexFeasible M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, ∃ x : Kx → ℝ,
          (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
          ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m :=
  (isDetFlexFeasible_iff_forall_eq_zero hdelta).trans
    (and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ phi_eq_zero_iff)

/-- **Exact recourse feasibility characterization of `IsDetFlexFeasibleNonneg`**. -/
theorem isDetFlexFeasibleNonneg_iff_forall_exists {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsDetFlexFeasibleNonneg M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, ∃ x : Kx → ℝ, (∀ k, 0 ≤ x k) ∧
          (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
          ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m :=
  (isDetFlexFeasibleNonneg_iff_forall_eq_zero hdelta).trans
    (and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ phiNonneg_eq_zero_iff)

/-- Antitonicity of `IsDetFlexFeasible` in `lam` on `[0, lam₂]`. -/
theorem IsDetFlexFeasible.anti_lam {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam₁ lam₂ : ℝ} (hlam₀ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) (h₂ : IsDetFlexFeasible M dBar deltaD lam₂) :
    IsDetFlexFeasible M dBar deltaD lam₁ := by
  rw [isDetFlexFeasible_iff_forall_eq_zero hdelta] at h₂ ⊢
  exact ⟨⟨hlam₀, hlam.trans h₂.1.2⟩, fun ξ hξ ↦ h₂.2 ξ (netLoadHyperbox_mono_lam hlam hdelta hξ)⟩

/-- Antitonicity of `IsDetFlexFeasible` in the deviation profile `deltaD`. -/
theorem IsDetFlexFeasible.anti_deltaD {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD₁ deltaD₂ : B → ℝ} {lam : ℝ} (hdelta₁ : ∀ b, 0 ≤ deltaD₁ b)
    (hdelta : ∀ b, deltaD₁ b ≤ deltaD₂ b) (h₂ : IsDetFlexFeasible M dBar deltaD₂ lam) :
    IsDetFlexFeasible M dBar deltaD₁ lam := by
  rw [isDetFlexFeasible_iff_forall_eq_zero fun b ↦ (hdelta₁ b).trans (hdelta b)] at h₂
  rw [isDetFlexFeasible_iff_forall_eq_zero hdelta₁]
  exact ⟨h₂.1, fun ξ hξ ↦ h₂.2 ξ (netLoadHyperbox_mono_deltaD h₂.1.1 hdelta hξ)⟩

end StdLpMain

private lemma isGreatest_zero_hyperbox_of_coordLip {B : Type*} [Fintype B]
    {φ : (B → ℝ) → ℝ} {L dBar deltaD : B → ℝ} {P : ℝ → Prop}
    (hP : ∀ lam, P lam ↔ lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, φ ξ = 0)
    (hφ0 : ∀ ξ, 0 ≤ φ ξ) (hL0 : ∀ b, 0 ≤ L b)
    (hLip : ∀ ξ η, |φ ξ - φ η| ≤ ∑ b, L b * |ξ b - η b|)
    (hdBar : φ dBar = 0) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsGreatest {lam : ℝ | P lam} (sSup {lam : ℝ | P lam}) := by
  let S := {lam : ℝ | P lam}
  have h0 : (0 : ℝ) ∈ S := (hP 0).mpr ⟨⟨le_rfl, zero_le_one⟩, fun ξ hξ ↦ by
    rw [netLoadHyperbox_zero] at hξ; rwa [Set.mem_singleton_iff.mp hξ]⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove S := ⟨1, fun lam h ↦ ((hP lam).mp h).1.2⟩
  have hsup : sSup S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hbdd h0, csSup_le hne fun l h ↦ ((hP l).mp h).1.2⟩
  refine ⟨(hP (sSup S)).mpr ⟨hsup, fun ξ hξ ↦ ?_⟩, fun _ h ↦ le_csSup hbdd h⟩
  by_cases hpos : 0 < sSup S
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hφ0 ξ)
    rw [zero_add]
    let Lsum : ℝ := ∑ b, L b * deltaD b
    have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun b _ ↦ mul_nonneg (hL0 b) (hdelta b)
    let δ : ℝ := min (sSup S) (ε / (Lsum + 1))
    have hδ : 0 < δ := lt_min hpos (div_pos hε (by linarith))
    obtain ⟨lam, hlamS, hlam_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hδ)
    have hlamP := (hP lam).mp hlamS
    let t : ℝ := lam / sSup S
    have ht0 : 0 ≤ t := div_nonneg hlamP.1.1 hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (le_csSup hbdd hlamS)
    let η : B → ℝ := dBar + t • (ξ - dBar)
    have hη_mem : η ∈ netLoadHyperbox dBar deltaD lam := fun b ↦ by
      have hts : t * (sSup S * deltaD b) = lam * deltaD b := by dsimp [t]; field_simp [hpos.ne']
      have hmL := mul_le_mul_of_nonneg_left
        (show -(sSup S * deltaD b) ≤ ξ b - dBar b by linarith [(hξ b).1]) ht0
      have hmU := mul_le_mul_of_nonneg_left
        (show ξ b - dBar b ≤ sSup S * deltaD b by linarith [(hξ b).2]) ht0
      simp only [η, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact ⟨by linarith, by linarith⟩
    have hlip := (le_abs_self _).trans (hLip ξ η)
    rw [hlamP.2 η hη_mem, sub_zero] at hlip
    have hsum_le : ∑ b, L b * |ξ b - η b| ≤ δ * Lsum := by
      refine (Finset.sum_le_sum (g := fun b ↦ L b * (δ * deltaD b)) fun b _ ↦
        mul_le_mul_of_nonneg_left ?_ (hL0 b)).trans_eq
        (by dsimp [Lsum]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      have h1mt : 1 - t ≤ δ / sSup S := by
        dsimp [t]; rw [one_sub_div hpos.ne']
        exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)
      calc |ξ b - η b| = |(1 - t) * (ξ b - dBar b)| := by
            simp only [η, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring_nf
        _ = (1 - t) * |ξ b - dBar b| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
        _ ≤ (δ / sSup S) * (sSup S * deltaD b) := mul_le_mul h1mt
            (abs_le.mpr ⟨by linarith [(hξ b).1], by linarith [(hξ b).2]⟩)
            (abs_nonneg _) (div_nonneg hδ.le hpos.le)
        _ = δ * deltaD b := by field_simp [hpos.ne']
    have hδL : δ * Lsum ≤ ε := calc
      δ * Lsum ≤ (ε / (Lsum + 1)) * Lsum := mul_le_mul_of_nonneg_right (min_le_right _ _) hLsum
      _ ≤ (ε / (Lsum + 1)) * (Lsum + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
    exact hlip.trans (hsum_le.trans hδL)
  · rw [le_antisymm (not_lt.mp hpos) hsup.1, netLoadHyperbox_zero] at hξ
    rwa [Set.mem_singleton_iff.mp hξ]

/-- **Attainment of optimal deterministic flexibility `detFlexOpt`**: when `phi M dBar = 0` and
`∀ b, 0 ≤ deltaD b`, `detFlexOpt M dBar deltaD` is the greatest feasible level. -/
theorem isGreatest_detFlexOpt {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx]
    [Fintype M₁] [Fintype M₂] {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ}
    (hdBar : phi M dBar = 0) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsGreatest {lam : ℝ | IsDetFlexFeasible M dBar deltaD lam} (detFlexOpt M dBar deltaD) := by
  rw [detFlexOpt_def]
  exact isGreatest_zero_hyperbox_of_coordLip
    (fun _ ↦ isDetFlexFeasible_iff_forall_eq_zero hdelta)
    (phi_nonneg M) (coordLipBound_nonneg M) (abs_phi_sub_le M) hdBar hdelta

/-- **Attainment of optimal sign-constrained deterministic flexibility `detFlexOptNonneg`**. -/
theorem isGreatest_detFlexOptNonneg {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx]
    [Fintype M₁] [Fintype M₂] {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ}
    (hdBar : phiNonneg M dBar = 0) (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsGreatest {lam : ℝ | IsDetFlexFeasibleNonneg M dBar deltaD lam}
      (detFlexOptNonneg M dBar deltaD) := by
  rw [detFlexOptNonneg_def]
  exact isGreatest_zero_hyperbox_of_coordLip
    (fun _ ↦ isDetFlexFeasibleNonneg_iff_forall_eq_zero hdelta)
    (phiNonneg_nonneg M) (coordLipBound_nonneg M) (abs_phiNonneg_sub_le M) hdBar hdelta

end InnerLPDuality

end Papers.arxiv_2407_14947
