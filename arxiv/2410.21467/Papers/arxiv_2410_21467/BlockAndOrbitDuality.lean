module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2410_21467.LagrangianAndGenerators

/-!
# Block-Structured Conic MIPs and `(R, G)`-Finitely Generated Integer Conic Duals

Formalization of Sections 3.3–3.4 of `main.tex` (`arXiv:2410.21467`),
proved unconditionally under standard Lean axioms:
- **Section 3.3 (lines 1116–1182)**: `blockConstraintMap`, `blockPrimalObj`, `blockMonoid`,
  `blockPrimalFeasible`, `blockPrimalOptVal`, `blockInnerObj`, `blockGeneratorFun`,
  `inactiveBlockSet`, `activeBlockSet`, Proposition 8 (`blockGeneratorFun_eq_restricted`,
  `blockGenerator_inner_isGreatest_zeroInactive_iff`, `blockGenerator_inner_isGreatest_iff`,
  `blockGenerator_inner_isGreatest_restricted_iff`),
  and 2-block witness `blockGeneratorFun_two_block_example`.
- **Section 3.4 (lines 1216–1243)**: `pureIntMonoid`, `pureIntConeMonoid`, `glConeAct`,
  `glConeAct_one`, `glConeAct_mul`, `abs_det_gl_eq_one`, `ConeMatrixAction`
  (`ConeMatrixAction.orbit_cone_eq`, `ConeMatrixAction.orbit_pureIntMonoid_eq`),
  `IsRGFinitelyGenerated`, `isIntegralGeneratingSet_orbitImage`,
  `isIntegralGeneratingSet_pureIntConeMonoid_orbitImage`, `IsRGSubadditiveDualFeasible`,
  `rgSubadditiveDualOptVal`, `isSubadditiveDualFeasible_iff_isRGSubadditiveDualFeasible`,
  `rgSubadditiveDualOptVal_eq_subadditiveDualOptVal`, and
  `rgSubadditiveDual_swap_orthant_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21467

open Matrix

/-! ### 1. Section 3.3: Conic MIPs with block structure and Proposition 8 -/

section BlockStructure

/-- Block-structured linear constraint map `∑ ℓ, (A ℓ x^ℓ + G ℓ y^ℓ)`. -/
def blockConstraintMap {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) : Fin m → ℝ :=
  ∑ ℓ, constraintMap (A ℓ) (G ℓ) (p ℓ)
lemma blockConstraintMap_def {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) :
    blockConstraintMap A G p = ∑ ℓ, constraintMap (A ℓ) (G ℓ) (p ℓ) := by rfl

/-- Block-structured primal objective `∑ ℓ, ((c ℓ)ᵀ x^ℓ + (d ℓ)ᵀ y^ℓ)`. -/
def blockPrimalObj {ι : Type*} [Fintype ι] {n₁ n₂ : ι → ℕ} (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ)
    (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ) (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) : ℝ :=
  ∑ ℓ, primalObj (c ℓ) (d ℓ) (p ℓ)
lemma blockPrimalObj_def {ι : Type*} [Fintype ι] {n₁ n₂ : ι → ℕ} (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ)
    (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ) (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) :
    blockPrimalObj c d p = ∑ ℓ, primalObj (c ℓ) (d ℓ) (p ℓ) := by rfl

/-- Block-product mixed-integer conic monoid `∏ ℓ, (K ℓ ∩ (ℤ^{n₁ ℓ} × ℝ^{n₂ ℓ}))`. -/
def blockMonoid {ι : Type*} {n₁ n₂ : ι → ℕ}
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) :
    AddSubmonoid (∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) where
  carrier := { p | ∀ ℓ, p ℓ ∈ conicMixedIntMonoid (K ℓ) }
  zero_mem' ℓ := (conicMixedIntMonoid (K ℓ)).zero_mem
  add_mem' {_ _} hp hq ℓ := (conicMixedIntMonoid (K ℓ)).add_mem (hp ℓ) (hq ℓ)
lemma blockMonoid_def {ι : Type*} {n₁ n₂ : ι → ℕ}
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) :
    (blockMonoid K : Set (∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ))) =
      { p | ∀ ℓ, p ℓ ∈ conicMixedIntMonoid (K ℓ) } := by rfl
@[simp, grind =] lemma mem_blockMonoid_iff {ι : Type*} {n₁ n₂ : ι → ℕ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))}
    {p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)} :
    p ∈ blockMonoid K ↔ ∀ ℓ, p ℓ ∈ conicMixedIntMonoid (K ℓ) := by rfl

/-- Feasible set of the block-structured conic MIP. -/
def blockPrimalFeasible {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (b : Fin m → ℝ) (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) :
    Set (∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) :=
  { p ∈ blockMonoid K | blockConstraintMap A G p = b }
lemma blockPrimalFeasible_def {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (b : Fin m → ℝ) (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) :
    blockPrimalFeasible A G b K = { p ∈ blockMonoid K | blockConstraintMap A G p = b } := by rfl
@[simp, grind =] lemma mem_blockPrimalFeasible_iff {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {b : Fin m → ℝ} {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))}
    {p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)} :
    p ∈ blockPrimalFeasible A G b K ↔ p ∈ blockMonoid K ∧ blockConstraintMap A G p = b := by rfl

/-- Optimal value `z*` of the block-structured conic MIP. -/
noncomputable def blockPrimalOptVal {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (b : Fin m → ℝ) (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) : EReal :=
  sInf ((fun p ↦ (blockPrimalObj c d p : EReal)) '' blockPrimalFeasible A G b K)
lemma blockPrimalOptVal_def {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (b : Fin m → ℝ) (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) :
    blockPrimalOptVal A G b c d K =
      sInf ((fun p ↦ (blockPrimalObj c d p : EReal)) '' blockPrimalFeasible A G b K) := by rfl

/-- Inner maximization objective `∑ ℓ, (((A ℓ)ᵀ α - c ℓ)ᵀ x^ℓ + ((G ℓ)ᵀ α - d ℓ)ᵀ y^ℓ)`. -/
def blockInnerObj {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (α : Fin m → ℝ) (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) : ℝ :=
  ∑ ℓ, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) + dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2)
lemma blockInnerObj_def {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (α : Fin m → ℝ) (p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)) :
    blockInnerObj A G c d α p = ∑ ℓ, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
      dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) := by rfl

/-- Generator subadditive function `F_α(ω)` for a block-structured conic MIP. -/
noncomputable def blockGeneratorFun {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α ω : Fin m → ℝ) : EReal :=
  ((dotProduct α ω : ℝ) : EReal) -
    sSup ((fun p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) ↦
      ((∑ ℓ, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
        dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) : ℝ) : EReal)) ''
      { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω })
lemma blockGeneratorFun_def {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α ω : Fin m → ℝ) :
    blockGeneratorFun A G c d K α ω = ((dotProduct α ω : ℝ) : EReal) -
      sSup ((fun p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) ↦
        ((∑ ℓ, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
          dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) : ℝ) : EReal)) ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω }) := by rfl

/-- Inactive block set `E'` (`\label{prop:generatorLinear-withE-block}`, `main.tex:1135-1150`). -/
def inactiveBlockSet {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α : Fin m → ℝ) : Set ι :=
  { ℓ | joinEucl (c ℓ - (A ℓ)ᵀ *ᵥ α) (d ℓ - (G ℓ)ᵀ *ᵥ α) ∈
          ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) ∧
        ∀ i : Fin m, joinEucl (A ℓ i) (G ℓ i) ∈
          ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) }
lemma inactiveBlockSet_def {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α : Fin m → ℝ) :
    inactiveBlockSet A G c d K α =
      { ℓ | joinEucl (c ℓ - (A ℓ)ᵀ *ᵥ α) (d ℓ - (G ℓ)ᵀ *ᵥ α) ∈
              ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) ∧
            ∀ i : Fin m, joinEucl (A ℓ i) (G ℓ i) ∈
              ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) } := by rfl
@[simp, grind =] lemma mem_inactiveBlockSet_iff {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {c : ∀ ℓ, Fin (n₁ ℓ) → ℝ} {d : ∀ ℓ, Fin (n₂ ℓ) → ℝ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))} {α : Fin m → ℝ} {ℓ : ι} :
    ℓ ∈ inactiveBlockSet A G c d K α ↔
      joinEucl (c ℓ - (A ℓ)ᵀ *ᵥ α) (d ℓ - (G ℓ)ᵀ *ᵥ α) ∈
          ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) ∧
        ∀ i : Fin m, joinEucl (A ℓ i) (G ℓ i) ∈
          ProperCone.innerDual (K ℓ : Set (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) := by rfl

/-- Active block set `E = (E')ᶜ`. -/
def activeBlockSet {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α : Fin m → ℝ) : Set ι :=
  (inactiveBlockSet A G c d K α)ᶜ
lemma activeBlockSet_def {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α : Fin m → ℝ) :
    activeBlockSet A G c d K α = (inactiveBlockSet A G c d K α)ᶜ := by rfl
@[simp, grind =] lemma mem_activeBlockSet_iff {ι : Type*} {m : ℕ} {n₁ n₂ : ι → ℕ}
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {c : ∀ ℓ, Fin (n₁ ℓ) → ℝ} {d : ∀ ℓ, Fin (n₂ ℓ) → ℝ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))} {α : Fin m → ℝ} {ℓ : ι} :
    ℓ ∈ activeBlockSet A G c d K α ↔ ℓ ∉ inactiveBlockSet A G c d K α := by rfl

private lemma inner_joinEucl_eq {n₁ n₂ : ℕ} (x₁ x₂ : Fin n₁ → ℝ) (y₁ y₂ : Fin n₂ → ℝ) :
    inner ℝ (joinEucl x₁ y₁) (joinEucl x₂ y₂) = dotProduct x₁ x₂ + dotProduct y₁ y₂ := by
  rw [joinEucl_def, joinEucl_def, inner_toEucl_eq_dotProduct, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private lemma inactive_block_nonneg_constraint_and_nonpos_gain {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))} {α : Fin m → ℝ}
    (hcost : joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α) ∈ ProperCone.innerDual (K : Set _))
    (hrow : ∀ i : Fin m, joinEucl (A i) (G i) ∈ ProperCone.innerDual (K : Set _))
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hp : p ∈ conicMixedIntMonoid K) :
    0 ≤ constraintMap A G p ∧
      dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α - d) p.2 ≤ 0 := by
  have hzK : joinEucl (intVec p.1) p.2 ∈ K := mem_conicMixedIntMonoid_iff.mp hp
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : 0 ≤ inner ℝ (joinEucl (intVec p.1) p.2) (joinEucl (A i) (G i)) := hrow i hzK
    rw [inner_joinEucl_eq, dotProduct_comm (intVec p.1), dotProduct_comm p.2] at hi
    rw [constraintMap_def, Pi.zero_apply, Pi.add_apply, mulVec, mulVec]; exact hi
  · have hc : 0 ≤ inner ℝ (joinEucl (intVec p.1) p.2)
        (joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α)) := hcost hzK
    rw [inner_joinEucl_eq, dotProduct_comm (intVec p.1), dotProduct_comm p.2,
      sub_dotProduct, sub_dotProduct] at hc
    rw [sub_dotProduct, sub_dotProduct]; linarith

section BlockTheorems

variable {ι : Type*} [Fintype ι] {m : ℕ} {n₁ n₂ : ι → ℕ}

private lemma exists_zeroInactiveBlocks
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {c : ∀ ℓ, Fin (n₁ ℓ) → ℝ} {d : ∀ ℓ, Fin (n₂ ℓ) → ℝ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))}
    {α : Fin m → ℝ} {p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)} (hp : p ∈ blockMonoid K) :
    ∃ p' ∈ blockMonoid K, (∀ r ∈ inactiveBlockSet A G c d K α, (p' r).1 = 0 ∧ (p' r).2 = 0) ∧
      blockConstraintMap A G p' ≤ blockConstraintMap A G p ∧
      blockInnerObj A G c d α p ≤ blockInnerObj A G c d α p' := by
  classical
  let p' : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) :=
    fun ℓ ↦ if ℓ ∈ inactiveBlockSet A G c d K α then 0 else p ℓ
  refine ⟨p', fun ℓ ↦ ?_, fun r hr ↦ by dsimp only [p']; simp [hr], ?_, ?_⟩
  · dsimp only [p']; split_ifs; exacts [(conicMixedIntMonoid (K ℓ)).zero_mem, hp ℓ]
  · rw [blockConstraintMap_def, blockConstraintMap_def]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    dsimp only [p']; split_ifs with hℓ
    · rw [constraintMap_zero]
      exact (inactive_block_nonneg_constraint_and_nonpos_gain hℓ.1 hℓ.2 (hp ℓ)).1
    · exact le_rfl
  · rw [blockInnerObj_def, blockInnerObj_def]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    dsimp only [p']; split_ifs with hℓ
    · simp only [Prod.fst_zero, Prod.snd_zero, intVec_zero, dotProduct_zero, add_zero]
      exact (inactive_block_nonneg_constraint_and_nonpos_gain hℓ.1 hℓ.2 (hp ℓ)).2
    · exact le_rfl

private lemma active_sums_of_zero_inactive
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {c : ∀ ℓ, Fin (n₁ ℓ) → ℝ} {d : ∀ ℓ, Fin (n₂ ℓ) → ℝ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))}
    {α : Fin m → ℝ} {E : Finset ι} (hE : ∀ ℓ, ℓ ∈ E ↔ ℓ ∈ activeBlockSet A G c d K α)
    {q : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)}
    (hq0 : ∀ r ∈ inactiveBlockSet A G c d K α, (q r).1 = 0 ∧ (q r).2 = 0) :
    ∑ ℓ ∈ E, constraintMap (A ℓ) (G ℓ) (q ℓ) = blockConstraintMap A G q ∧
      ∑ ℓ ∈ E, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (q ℓ).1) +
        dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (q ℓ).2) = blockInnerObj A G c d α q := by
  refine ⟨?_, ?_⟩
  · rw [blockConstraintMap_def]; refine Finset.sum_subset (Finset.subset_univ E) fun ℓ _ hℓE ↦ ?_
    have hℓI : ℓ ∈ inactiveBlockSet A G c d K α := by by_contra hnot; exact hℓE ((hE ℓ).mpr hnot)
    have hqℓ : q ℓ = 0 := Prod.ext (hq0 ℓ hℓI).1 (hq0 ℓ hℓI).2
    rw [hqℓ, constraintMap_zero]
  · rw [blockInnerObj_def]; refine Finset.sum_subset (Finset.subset_univ E) fun ℓ _ hℓE ↦ ?_
    have hℓI : ℓ ∈ inactiveBlockSet A G c d K α := by by_contra hnot; exact hℓE ((hE ℓ).mpr hnot)
    rw [(hq0 ℓ hℓI).1, (hq0 ℓ hℓI).2]; simp

private lemma restrictToActive_props [DecidableEq ι]
    {A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ} {G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ}
    {c : ∀ ℓ, Fin (n₁ ℓ) → ℝ} {d : ∀ ℓ, Fin (n₂ ℓ) → ℝ}
    {K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))}
    {α : Fin m → ℝ} {E : Finset ι} (hE : ∀ ℓ, ℓ ∈ E ↔ ℓ ∈ activeBlockSet A G c d K α)
    {p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ)} (hpM : p ∈ blockMonoid K) :
    let p' : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) := fun ℓ ↦ if ℓ ∈ E then p ℓ else 0
    p' ∈ blockMonoid K ∧ (∀ r ∈ inactiveBlockSet A G c d K α, (p' r).1 = 0 ∧ (p' r).2 = 0) ∧
      blockConstraintMap A G p' = ∑ ℓ ∈ E, constraintMap (A ℓ) (G ℓ) (p ℓ) ∧
      blockInnerObj A G c d α p' = ∑ ℓ ∈ E, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
        dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) := by
  intro p'
  have hp'M : p' ∈ blockMonoid K := fun ℓ ↦ by
    dsimp only [p']; split_ifs; exacts [hpM ℓ, (conicMixedIntMonoid (K ℓ)).zero_mem]
  have hp'0 : ∀ r ∈ inactiveBlockSet A G c d K α, (p' r).1 = 0 ∧ (p' r).2 = 0 := by
    intro r hr; have hrE : r ∉ E := fun h ↦ ((hE r).mp h) hr; simp [p', hrE]
  obtain ⟨hcon, hobj⟩ := active_sums_of_zero_inactive hE hp'0
  exact ⟨hp'M, hp'0, hcon.symm.trans (Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [p', hℓ]),
    hobj.symm.trans (Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [p', hℓ])⟩

/-- **Proposition 8 (`\label{prop:generatorLinear-withE-block}`, supremum form,
`main.tex:1132-1182`)**: in a block-structured conic MIP, `F_α(ω)` is unchanged when restricting
the objective sum and inequality constraint sum to the active blocks `E`. -/
theorem blockGeneratorFun_eq_restricted
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ))))
    (α ω : Fin m → ℝ) (E : Finset ι) (hE : ∀ ℓ, ℓ ∈ E ↔ ℓ ∈ activeBlockSet A G c d K α) :
    blockGeneratorFun A G c d K α ω = ((dotProduct α ω : ℝ) : EReal) -
      sSup ((fun p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) ↦
        ((∑ ℓ ∈ E, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
          dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) : ℝ) : EReal)) ''
        { p ∈ blockMonoid K | ∑ ℓ ∈ E, constraintMap (A ℓ) (G ℓ) (p ℓ) ≤ ω }) := by
  classical
  rw [blockGeneratorFun_def]; congr 1; refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨p, ⟨hpM, hpLe⟩, rfl⟩
    obtain ⟨p', hp'M, hp'0, hp'Con, hp'Obj⟩ :=
      exists_zeroInactiveBlocks (A := A) (G := G) (c := c) (d := d) (α := α) hpM
    obtain ⟨hcon, hobj⟩ := active_sums_of_zero_inactive hE hp'0
    refine le_sSup_of_le ⟨p', ⟨hp'M, hcon.trans_le (hp'Con.trans hpLe)⟩, rfl⟩ ?_
    rw [EReal.coe_le_coe_iff, hobj, ← blockInnerObj_def]; exact hp'Obj
  · rintro _ ⟨p, ⟨hpM, hpLe⟩, rfl⟩
    obtain ⟨hp'M, _, hcon, hobj⟩ := restrictToActive_props hE hpM
    refine le_sSup ⟨_, ⟨hp'M, hcon.trans_le hpLe⟩, ?_⟩
    dsimp only; rw [← blockInnerObj_def]; exact congrArg Real.toEReal hobj

/-- **Proposition 8 (`\label{prop:generatorLinear-withE-block}`, `IsGreatest` value equivalence,
`main.tex:1152-1180`)**. -/
theorem blockGenerator_inner_isGreatest_zeroInactive_iff
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α ω : Fin m → ℝ) (v : ℝ) :
    IsGreatest (blockInnerObj A G c d α ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω }) v ↔
      IsGreatest (blockInnerObj A G c d α ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω ∧
          ∀ r ∈ inactiveBlockSet A G c d K α, (p r).1 = 0 ∧ (p r).2 = 0 }) v := by
  refine ⟨fun ⟨⟨p, ⟨hpM, hpLe⟩, hpv⟩, hub⟩ ↦ ?_, fun ⟨⟨p, ⟨hpM, hpLe, _⟩, hpv⟩, hub⟩ ↦ ?_⟩
  · obtain ⟨p', hp'M, hp'0, hp'Con, hp'Obj⟩ :=
      exists_zeroInactiveBlocks (A := A) (G := G) (c := c) (d := d) (α := α) hpM
    have hp'v := le_antisymm (hub ⟨p', ⟨hp'M, hp'Con.trans hpLe⟩, rfl⟩) (hpv ▸ hp'Obj)
    refine ⟨⟨p', ⟨hp'M, hp'Con.trans hpLe, hp'0⟩, hp'v⟩, ?_⟩
    rintro _ ⟨q, ⟨hqM, hqLe, _⟩, rfl⟩; exact hub ⟨q, ⟨hqM, hqLe⟩, rfl⟩
  · refine ⟨⟨p, ⟨hpM, hpLe⟩, hpv⟩, ?_⟩
    rintro _ ⟨q, ⟨hqM, hqLe⟩, rfl⟩
    obtain ⟨q', hq'M, hq'0, hq'Con, hq'Obj⟩ :=
      exists_zeroInactiveBlocks (A := A) (G := G) (c := c) (d := d) (α := α) hqM
    exact hq'Obj.trans (hub ⟨q', ⟨hq'M, hq'Con.trans hqLe, hq'0⟩, rfl⟩)

/-- **Proposition 8 (`\label{prop:generatorLinear-withE-block}`, maximum-attainment equivalence,
`main.tex:1152-1180`)**: attainment of the inner maximization in `blockGeneratorFun` over the full
block monoid slice is equivalent to attainment over the active-block restriction with
`(p r).1 = 0 ∧ (p r).2 = 0` on all `r ∈ inactiveBlockSet A G c d K α`. -/
theorem blockGenerator_inner_isGreatest_iff
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α ω : Fin m → ℝ) :
    (∃ p ∈ { q ∈ blockMonoid K | blockConstraintMap A G q ≤ ω },
      IsGreatest (blockInnerObj A G c d α ''
        { q ∈ blockMonoid K | blockConstraintMap A G q ≤ ω }) (blockInnerObj A G c d α p)) ↔
    (∃ p ∈ { q ∈ blockMonoid K | blockConstraintMap A G q ≤ ω ∧
        ∀ r ∈ inactiveBlockSet A G c d K α, (q r).1 = 0 ∧ (q r).2 = 0 },
      IsGreatest (blockInnerObj A G c d α ''
        { q ∈ blockMonoid K | blockConstraintMap A G q ≤ ω ∧
          ∀ r ∈ inactiveBlockSet A G c d K α, (q r).1 = 0 ∧ (q r).2 = 0 })
        (blockInnerObj A G c d α p)) := by
  refine ⟨fun ⟨_, _, hmax⟩ ↦ ?_, fun ⟨p, hp, hmax⟩ ↦ ?_⟩
  · have hmax' := (blockGenerator_inner_isGreatest_zeroInactive_iff A G c d K α ω _).mp hmax
    obtain ⟨p', hp', hp'eq⟩ := hmax'.1; exact ⟨p', hp', hp'eq.symm ▸ hmax'⟩
  · exact ⟨p, ⟨hp.1, hp.2.1⟩,
      (blockGenerator_inner_isGreatest_zeroInactive_iff A G c d K α ω _).mpr hmax⟩

/-- **Proposition 8 (`\label{eq:generatorFuncLinear-block}`, restricted-sum `IsGreatest`
equivalence)**. -/
theorem blockGenerator_inner_isGreatest_restricted_iff
    (A : ∀ ℓ, Matrix (Fin m) (Fin (n₁ ℓ)) ℝ) (G : ∀ ℓ, Matrix (Fin m) (Fin (n₂ ℓ)) ℝ)
    (c : ∀ ℓ, Fin (n₁ ℓ) → ℝ) (d : ∀ ℓ, Fin (n₂ ℓ) → ℝ)
    (K : ∀ ℓ, ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ ℓ + n₂ ℓ)))) (α ω : Fin m → ℝ)
    (E : Finset ι) (hE : ∀ ℓ, ℓ ∈ E ↔ ℓ ∈ activeBlockSet A G c d K α) (v : ℝ) :
    IsGreatest (blockInnerObj A G c d α ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω }) v ↔
      IsGreatest ((fun p : ∀ ℓ, (Fin (n₁ ℓ) → ℤ) × (Fin (n₂ ℓ) → ℝ) ↦
          ∑ ℓ ∈ E, (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
            dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2)) ''
        { p ∈ blockMonoid K | ∑ ℓ ∈ E, constraintMap (A ℓ) (G ℓ) (p ℓ) ≤ ω }) v := by
  classical
  rw [blockGenerator_inner_isGreatest_zeroInactive_iff]
  refine ⟨fun ⟨⟨p, ⟨hpM, hpLe, hp0⟩, hpv⟩, hub⟩ ↦ ?_, fun ⟨⟨p, ⟨hpM, hpLe⟩, hpv⟩, hub⟩ ↦ ?_⟩
  · obtain ⟨hcon_p, hobj_p⟩ := active_sums_of_zero_inactive hE hp0
    refine ⟨⟨p, ⟨hpM, hcon_p.trans_le hpLe⟩, hobj_p.trans hpv⟩, ?_⟩
    rintro _ ⟨q, ⟨hqM, hqLe⟩, rfl⟩
    obtain ⟨hq'M, hq'0, hcon_q', hobj_q'⟩ := restrictToActive_props hE hqM
    dsimp only; rw [← hobj_q']; exact hub ⟨_, ⟨hq'M, hcon_q'.trans_le hqLe, hq'0⟩, rfl⟩
  · obtain ⟨hp'M, hp'0, hcon_p', hobj_p'⟩ := restrictToActive_props hE hpM
    refine ⟨⟨_, ⟨hp'M, hcon_p'.trans_le hpLe, hp'0⟩, hobj_p'.trans hpv⟩, ?_⟩
    rintro _ ⟨q, ⟨hqM, hqLe, hq0⟩, rfl⟩
    obtain ⟨hcon_q, hobj_q⟩ := active_sums_of_zero_inactive hE hq0
    rw [← hobj_q]; exact hub ⟨q, ⟨hqM, hcon_q.trans_le hqLe⟩, rfl⟩

end BlockTheorems

/-- Concrete 2-block intended-domain non-vacuity check for Proposition 8: block `0` is active
(`α₀ = 2 > 1 = c⁰_0`) and block `1` is genuinely inactive (`c¹_0 - α₀ = 1 ≥ 0`, `A¹_{0, 0} = 1`),
preserving `F_α(![1]) = 1` and inner maximum attainment at `1`. -/
theorem blockGeneratorFun_two_block_example :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1]]
    let G : Fin 2 → Matrix (Fin 1) (Fin 0) ℝ := fun _ ↦ Matrix.of ![![ ]]
    let c : Fin 2 → (Fin 1 → ℝ) := ![![1], ![3]]
    let d : Fin 2 → (Fin 0 → ℝ) := fun _ ↦ ![]
    let K : Fin 2 → ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + 0))) :=
      fun _ ↦ ProperCone.nonnegOrthant (Fin (1 + 0))
    let α : Fin 1 → ℝ := ![2]
    let ω : Fin 1 → ℝ := ![1]
    0 ∈ activeBlockSet A G c d K α ∧ 1 ∈ inactiveBlockSet A G c d K α ∧
      blockGeneratorFun A G c d K α ω = (1 : EReal) ∧
      IsGreatest (blockInnerObj A G c d α ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω ∧
          ∀ r ∈ inactiveBlockSet A G c d K α, (p r).1 = 0 ∧ (p r).2 = 0 }) 1 ∧
      IsGreatest (blockInnerObj A G c d α ''
        { p ∈ blockMonoid K | blockConstraintMap A G p ≤ ω }) 1 := by
  intro A G c d K α ω
  have hsd := (ProperCone.isSelfDual_nonnegOrthant (Fin (1 + 0))).innerDual_eq
  have h0_act : (0 : Fin 2) ∈ activeBlockSet A G c d K α := by
    rw [mem_activeBlockSet_iff, mem_inactiveBlockSet_iff, hsd, ProperCone.mem_nonnegOrthant_iff]
    rintro ⟨hcost, _⟩; have hk := hcost (Fin.castAdd 0 0)
    change (0 : ℝ) ≤ Fin.append (c 0 - (A 0)ᵀ *ᵥ α) (d 0 - (G 0)ᵀ *ᵥ α) (Fin.castAdd 0 0) at hk
    rw [Fin.append_left] at hk; simp [A, c, α] at hk
  have h1_inact : (1 : Fin 2) ∈ inactiveBlockSet A G c d K α := by
    rw [mem_inactiveBlockSet_iff, hsd]; refine ⟨?_, fun i ↦ ?_⟩
    · rw [ProperCone.mem_nonnegOrthant_iff]; intro k; fin_cases k
      change (0 : ℝ) ≤ Fin.append (c 1 - (A 1)ᵀ *ᵥ α) (d 1 - (G 1)ᵀ *ᵥ α) (Fin.castAdd 0 0)
      rw [Fin.append_left]; simp [A, c, α]; norm_num
    · rw [ProperCone.mem_nonnegOrthant_iff]; intro k; fin_cases k
      change (0 : ℝ) ≤ Fin.append (A 1 i) (G 1 i) (Fin.castAdd 0 0)
      rw [Fin.append_left]; simp [A]
  have hE : ∀ ℓ : Fin 2, ℓ ∈ ({0} : Finset (Fin 2)) ↔ ℓ ∈ activeBlockSet A G c d K α := by
    intro ℓ; fin_cases ℓ <;> simp [mem_activeBlockSet_iff, h0_act, h1_inact]
  let p_star : Fin 2 → (Fin 1 → ℤ) × (Fin 0 → ℝ) := ![ (![1], ![]), (![0], ![]) ]
  have hp_star_M : p_star ∈ blockMonoid K := by
    intro ℓ; rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff]
    intro k; fin_cases k
    change (0 : ℝ) ≤ Fin.append (intVec (p_star ℓ).1) (p_star ℓ).2 (Fin.castAdd 0 0)
    rw [Fin.append_left]; fin_cases ℓ <;> simp [p_star]
  have hcoef : ((A 0)ᵀ *ᵥ α - c 0) 0 = 1 := by simp [A, c, α]; ring
  have hmax_restr : IsGreatest
      ((fun p : Fin 2 → (Fin 1 → ℤ) × (Fin 0 → ℝ) ↦
          ∑ ℓ ∈ ({0} : Finset (Fin 2)), (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
            dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2)) ''
        { p ∈ blockMonoid K | ∑ ℓ ∈ ({0} : Finset (Fin 2)), constraintMap (A ℓ) (G ℓ) (p ℓ) ≤ ω })
      1 := by
    refine ⟨⟨p_star, ⟨hp_star_M, fun i ↦ ?_⟩,
      by simp [A, G, c, d, α, p_star, dotProduct]; ring⟩, ?_⟩
    · fin_cases i; simp [constraintMap_def, A, G, ω, p_star, dotProduct]
    · rintro _ ⟨p, ⟨_, hpLe⟩, rfl⟩
      dsimp only; simp only [Finset.sum_singleton, G, d, dotProduct, Fin.sum_univ_one,
        Fin.sum_univ_zero, add_zero, intVec_apply, hcoef, one_mul]
      simpa [constraintMap_def, A, G, ω, dotProduct] using hpLe 0
  have hmax_full :=
    (blockGenerator_inner_isGreatest_restricted_iff A G c d K α ω {0} hE 1).mpr hmax_restr
  have hmax_zero :=
    (blockGenerator_inner_isGreatest_zeroInactive_iff A G c d K α ω 1).mp hmax_full
  have hgen_val : blockGeneratorFun A G c d K α ω = (1 : EReal) := by
    rw [blockGeneratorFun_eq_restricted A G c d K α ω {0} hE]
    have hsup : sSup ((fun p : Fin 2 → (Fin 1 → ℤ) × (Fin 0 → ℝ) ↦
        ((∑ ℓ ∈ ({0} : Finset (Fin 2)), (dotProduct ((A ℓ)ᵀ *ᵥ α - c ℓ) (intVec (p ℓ).1) +
          dotProduct ((G ℓ)ᵀ *ᵥ α - d ℓ) (p ℓ).2) : ℝ) : EReal)) ''
        { p ∈ blockMonoid K |
          ∑ ℓ ∈ ({0} : Finset (Fin 2)), constraintMap (A ℓ) (G ℓ) (p ℓ) ≤ ω }) = (1 : EReal) := by
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨p, hpS, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmax_restr.2 ⟨p, hpS, rfl⟩)
      · obtain ⟨p, hpS, hp1⟩ := hmax_restr.1; exact le_sSup ⟨p, hpS, congrArg Real.toEReal hp1⟩
    rw [hsup, show dotProduct α ω = 2 by simp [α, ω, dotProduct], ← EReal.coe_one, ← EReal.coe_sub]
    norm_num
  exact ⟨h0_act, h1_inact, hgen_val, hmax_zero, hmax_full⟩

end BlockStructure

/-! ### 2. Section 3.4: `(R, G)`-finitely generated conic integer programs -/

section RGFinitelyGenerated

/-- Pure-integer conic submonoid `K ∩ ℤ^n` inside `Fin n → ℤ`. -/
def pureIntMonoid {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    AddSubmonoid (Fin n → ℤ) where
  carrier := { z | toEucl (intVec z) ∈ K }
  zero_mem' := by simp
  add_mem' {_ _} hx hy := by
    change toEucl (intVec (_ + _)) ∈ K; rw [intVec_add, toEucl_add]; exact K.add_mem hx hy
lemma pureIntMonoid_def {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    (pureIntMonoid K : Set (Fin n → ℤ)) = { z | toEucl (intVec z) ∈ K } := by rfl
@[simp, grind =] lemma mem_pureIntMonoid_iff {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {z : Fin n → ℤ} :
    z ∈ pureIntMonoid K ↔ toEucl (intVec z) ∈ K := by rfl

/-- Pure-integer mixed-integer monoid `(K ∩ ℤ^n) × {0} ⊆ ℤ^n × ℝ^0` (`n₁ = n, n₂ = 0`). -/
def pureIntConeMonoid {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    AddSubmonoid ((Fin n → ℤ) × (Fin 0 → ℝ)) where
  carrier := { p | toEucl (intVec p.1) ∈ K }
  zero_mem' := by simp
  add_mem' {_ _} hp hq := by
    change toEucl (intVec (_ + _)) ∈ K; rw [intVec_add, toEucl_add]; exact K.add_mem hp hq
lemma pureIntConeMonoid_def {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    (pureIntConeMonoid K : Set ((Fin n → ℤ) × (Fin 0 → ℝ))) = { p | toEucl (intVec p.1) ∈ K } :=
  by rfl
@[simp, grind =] lemma mem_pureIntConeMonoid_iff {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {p : (Fin n → ℤ) × (Fin 0 → ℝ)} :
    p ∈ pureIntConeMonoid K ↔ toEucl (intVec p.1) ∈ K := by rfl

/-- Linear action `g · x` of `g ∈ GL_n(ℤ)` on `EuclideanSpace ℝ (Fin n)` (`main.tex:1224-1226`). -/
def glConeAct {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toEucl ((g.1.map (Int.cast : ℤ → ℝ)) *ᵥ x.ofLp)
lemma glConeAct_def {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glConeAct g x = toEucl ((g.1.map (Int.cast : ℤ → ℝ)) *ᵥ x.ofLp) := by rfl

/-- Group-action identity law `1 · x = x` (`main.tex:1224`). -/
@[simp] lemma glConeAct_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : glConeAct 1 x = x := by
  rw [glConeAct_def, Units.val_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one, one_mulVec]
  rfl

/-- Group-action compatibility `(g₂ * g₁) · x = g₂ · (g₁ · x)` (`main.tex:1224-1225`). -/
@[simp] lemma glConeAct_mul {n : ℕ} (g₂ g₁ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glConeAct (g₂ * g₁) x = glConeAct g₂ (glConeAct g₁ x) := by
  rw [glConeAct_def, glConeAct_def, glConeAct_def, toEucl_ofLp]
  have hmul : ((g₂ * g₁).1.map (Int.cast : ℤ → ℝ)) =
      (g₂.1.map (Int.cast : ℤ → ℝ)) * (g₁.1.map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul, mulVec_mulVec]

/-- Elements of `GL_n(ℤ)` satisfy `|det(U)| = 1` (`main.tex:1226`). -/
theorem abs_det_gl_eq_one {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    |Matrix.det g.1| = 1 :=
  Int.isUnit_iff_abs_eq.mp (Matrix.GeneralLinearGroup.det g).isUnit

/-- Linear invariance of a proper cone `K ⊆ ℝ^n` under `G ≤ GL_n(ℤ)`. -/
def ConeMatrixAction {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) : Prop :=
  ∀ g ∈ G, ∀ x ∈ K, glConeAct g x ∈ K
lemma coneMatrixAction_def {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) :
    ConeMatrixAction K G = ∀ g ∈ G, ∀ x ∈ K, glConeAct g x ∈ K := by rfl
@[simp, grind =] lemma coneMatrixAction_iff {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} :
    ConeMatrixAction K G ↔ ∀ g ∈ G, ∀ x ∈ K, glConeAct g x ∈ K := by rfl

lemma ConeMatrixAction.mulVec_mem_pureIntMonoid {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} (hact : ConeMatrixAction K G)
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ} (hg : g ∈ G)
    {r : Fin n → ℤ} (hr : r ∈ pureIntMonoid K) : g.1 *ᵥ r ∈ pureIntMonoid K := by
  rw [mem_pureIntMonoid_iff] at hr ⊢
  have heq : intVec (g.1 *ᵥ r) = (g.1.map (Int.cast : ℤ → ℝ)) *ᵥ (toEucl (intVec r)).ofLp := by
    ext i; simp [intVec_def, mulVec, dotProduct]
  have h := hact g hg (toEucl (intVec r)) hr; rwa [glConeAct_def, ← heq] at h

/-- Set-invariance identity `G · K = K` (`main.tex:1228`, item 1). -/
theorem ConeMatrixAction.orbit_cone_eq {n : ℕ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} (hact : ConeMatrixAction K G) :
    { y | ∃ g ∈ G, ∃ x ∈ K, glConeAct g x = y } = (K : Set (EuclideanSpace ℝ (Fin n))) := by
  ext y; exact ⟨fun ⟨g, hg, x, hx, hy⟩ ↦ hy ▸ hact g hg x hx,
    fun hy ↦ ⟨1, G.one_mem, y, hy, glConeAct_one y⟩⟩

/-- Set-invariance identity `G · (K ∩ ℤ^n) = K ∩ ℤ^n` (`main.tex:1228`, item 1). -/
theorem ConeMatrixAction.orbit_pureIntMonoid_eq {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} (hact : ConeMatrixAction K G) :
    { z | ∃ g ∈ G, ∃ r ∈ pureIntMonoid K, g.1 *ᵥ r = z } =
      (pureIntMonoid K : Set (Fin n → ℤ)) := by
  ext z; exact ⟨fun ⟨g, hg, r, hr, hz⟩ ↦ hz ▸ hact.mulVec_mem_pureIntMonoid hg hr,
    fun hz ↦ ⟨1, G.one_mem, z, hz, one_mulVec z⟩⟩

/-- Definition 6 (`\label{sec:pure_integer_(R,G)}`, `main.tex:1226-1231`): `K ∩ ℤ^n` is
`(R, G)`-finitely generated if `R ⊆ K ∩ ℤ^n` is finite, `G ≤ GL_n(ℤ)` is finitely generated and
leaves `K` invariant, and `K ∩ ℤ^n` is generated over `ℤ_+` by `{ g · r : g ∈ G, r ∈ R }`. -/
def IsRGFinitelyGenerated {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (R : Finset (Fin n → ℤ)) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) : Prop :=
  (R : Set (Fin n → ℤ)) ⊆ (pureIntMonoid K : Set (Fin n → ℤ)) ∧ Subgroup.FG G ∧
    ConeMatrixAction K G ∧
    pureIntMonoid K ≤ AddSubmonoid.closure { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z }
lemma isRGFinitelyGenerated_def {n : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (R : Finset (Fin n → ℤ)) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) :
    IsRGFinitelyGenerated K R G = ((R : Set (Fin n → ℤ)) ⊆ (pureIntMonoid K : Set (Fin n → ℤ)) ∧
      Subgroup.FG G ∧ ConeMatrixAction K G ∧
      pureIntMonoid K ≤ AddSubmonoid.closure { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z }) := by rfl
@[simp, grind =] lemma isRGFinitelyGenerated_iff {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {R : Finset (Fin n → ℤ)}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} :
    IsRGFinitelyGenerated K R G ↔ (R : Set (Fin n → ℤ)) ⊆ (pureIntMonoid K : Set (Fin n → ℤ)) ∧
      Subgroup.FG G ∧ ConeMatrixAction K G ∧
      pureIntMonoid K ≤ AddSubmonoid.closure { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z } := by rfl

/-- If `K ∩ ℤ^n` is `(R, G)`-finitely generated, `{ g · r : g ∈ G, r ∈ R }` is an integral
generating set of `pureIntMonoid K` (`main.tex:1233`). -/
theorem isIntegralGeneratingSet_orbitImage {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {R : Finset (Fin n → ℤ)}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} (hRG : IsRGFinitelyGenerated K R G) :
    IsIntegralGeneratingSet (pureIntMonoid K) { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z } := by
  rw [isRGFinitelyGenerated_iff] at hRG; rcases hRG with ⟨hR, _, hact, hgen⟩
  have hsub : { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z } ⊆ (pureIntMonoid K : Set (Fin n → ℤ)) :=
    fun _ ⟨_, hg, _, hr, h⟩ ↦ h ▸ hact.mulVec_mem_pureIntMonoid hg (hR hr)
  exact ⟨hsub, le_antisymm (AddSubmonoid.closure_le.mpr hsub) hgen⟩

/-- Orbit integral generating set lifted to `pureIntConeMonoid K ⊆ ℤ^n × ℝ^0`. -/
theorem isIntegralGeneratingSet_pureIntConeMonoid_orbitImage {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {R : Finset (Fin n → ℤ)}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)} (hRG : IsRGFinitelyGenerated K R G) :
    IsIntegralGeneratingSet (pureIntConeMonoid K)
      { p | ∃ g ∈ G, ∃ r ∈ R, p = (g.1 *ᵥ r, Fin.elim0) } := by
  have horb := isIntegralGeneratingSet_orbitImage hRG
  set S : Set ((Fin n → ℤ) × (Fin 0 → ℝ)) := { p | ∃ g ∈ G, ∃ r ∈ R, p = (g.1 *ᵥ r, Fin.elim0) }
  have hsub : S ⊆ (pureIntConeMonoid K : Set ((Fin n → ℤ) × (Fin 0 → ℝ))) := by
    rintro _ ⟨g, hg, r, hr, rfl⟩; exact mem_pureIntMonoid_iff.mp (horb.1 ⟨g, hg, r, hr, rfl⟩)
  refine ⟨hsub, le_antisymm (AddSubmonoid.closure_le.mpr hsub) fun ⟨x, y⟩ hx ↦ ?_⟩
  rw [show y = Fin.elim0 from funext fun j ↦ Fin.elim0 j]
  have hx_cl : x ∈ AddSubmonoid.closure { z | ∃ g ∈ G, ∃ r ∈ R, g.1 *ᵥ r = z } :=
    horb.2.symm ▸ mem_pureIntConeMonoid_iff.mp hx
  clear hx y
  induction hx_cl using AddSubmonoid.closure_induction with
  | mem _ hz =>
    rcases hz with ⟨g, hg, r, hr, rfl⟩; exact AddSubmonoid.subset_closure ⟨g, hg, r, hr, rfl⟩
  | zero =>
    rw [show ((0 : Fin n → ℤ), (Fin.elim0 : Fin 0 → ℝ)) = 0 from
      Prod.ext rfl (funext fun j ↦ Fin.elim0 j)]
    exact (AddSubmonoid.closure S).zero_mem
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    rw [show (z₁ + z₂, (Fin.elim0 : Fin 0 → ℝ)) = (z₁, Fin.elim0) + (z₂, Fin.elim0) from
      Prod.ext rfl (funext fun j ↦ Fin.elim0 j)]
    exact (AddSubmonoid.closure S).add_mem ih₁ ih₂

/-- Subadditive dual feasibility for `(R, G)`-finitely generated pure-integer conic programs
(`\label{eq:dualGeneric_(R,G)fg}`, `main.tex:1234-1240`). -/
def IsRGSubadditiveDualFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : Finset (Fin n → ℤ)) (G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ))
    (D : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) : Prop :=
  IsSubadditiveOn D f ∧ f 0 = 0 ∧
    ∀ r ∈ R, ∀ g ∈ G_grp, f (A *ᵥ intVec (g.1 *ᵥ r)) ≤ dotProduct c (intVec (g.1 *ᵥ r))
lemma isRGSubadditiveDualFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : Finset (Fin n → ℤ)) (G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ))
    (D : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) :
    IsRGSubadditiveDualFeasible A c R G_grp D f = (IsSubadditiveOn D f ∧ f 0 = 0 ∧
      ∀ r ∈ R, ∀ g ∈ G_grp, f (A *ᵥ intVec (g.1 *ᵥ r)) ≤ dotProduct c (intVec (g.1 *ᵥ r))) := by rfl
@[simp, grind =] lemma isRGSubadditiveDualFeasible_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {c : Fin n → ℝ}
    {R : Finset (Fin n → ℤ)} {G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)}
    {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} :
    IsRGSubadditiveDualFeasible A c R G_grp D f ↔ IsSubadditiveOn D f ∧ f 0 = 0 ∧
      ∀ r ∈ R, ∀ g ∈ G_grp, f (A *ᵥ intVec (g.1 *ᵥ r)) ≤ dotProduct c (intVec (g.1 *ᵥ r)) := by rfl

/-- Subadditive dual optimal value `ρ*` of `\eqref{eq:dualGeneric_(R,G)fg}`. -/
noncomputable def rgSubadditiveDualOptVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (R : Finset (Fin n → ℤ))
    (G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) (D : Set (Fin m → ℝ)) : EReal :=
  sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
    { f | IsRGSubadditiveDualFeasible A c R G_grp D f })
lemma rgSubadditiveDualOptVal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (R : Finset (Fin n → ℤ))
    (G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) (D : Set (Fin m → ℝ)) :
    rgSubadditiveDualOptVal A b c R G_grp D = sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
      { f | IsRGSubadditiveDualFeasible A c R G_grp D f }) := by rfl

/-- Equivalence of pure-integer subadditive dual feasibility `\eqref{eq:dual_genX_MIP}` (for any
integral generating set `I` of `pureIntConeMonoid K`) with `\eqref{eq:dualGeneric_(R,G)fg}` when
`OmegaEq A G_zero (pureIntConeMonoid K) ⊆ D` (`main.tex:1233-1240`). -/
theorem isSubadditiveDualFeasible_iff_isRGSubadditiveDualFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {G_zero : Matrix (Fin m) (Fin 0) ℝ}
    {c : Fin n → ℝ} {d_zero : Fin 0 → ℝ} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {R : Finset (Fin n → ℤ)} {G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)}
    {I : Set ((Fin n → ℤ) × (Fin 0 → ℝ))} {D : Set (Fin m → ℝ)}
    (hΩ : OmegaEq A G_zero (pureIntConeMonoid K) ⊆ D)
    (hRG : IsRGFinitelyGenerated K R G_grp)
    (hI : IsIntegralGeneratingSet (pureIntConeMonoid K) I) {f : (Fin m → ℝ) → ℝ} :
    IsSubadditiveDualFeasible A G_zero c d_zero I D f ↔
      IsRGSubadditiveDualFeasible A c R G_grp D f := by
  have horb := isIntegralGeneratingSet_pureIntConeMonoid_orbitImage hRG
  rw [isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet A G_zero c d_zero hΩ hI horb f,
    isSubadditiveDualFeasible_iff, isRGSubadditiveDualFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcon : ∀ x : Fin n → ℤ, constraintMap A G_zero (x, Fin.elim0) = A *ᵥ intVec x := by
    intro x; ext i; simp [constraintMap_def, mulVec, dotProduct]
  have hobj : ∀ x : Fin n → ℤ, primalObj c d_zero (x, Fin.elim0) = dotProduct c (intVec x) := by
    intro x; simp [primalObj_def, dotProduct]
  refine ⟨fun h r hr g hg ↦ ?_, fun h _ ⟨g, hg, r, hr, hp⟩ ↦ ?_⟩
  · simpa only [hcon, hobj] using h (g.1 *ᵥ r, Fin.elim0) ⟨g, hg, r, hr, rfl⟩
  · subst hp; simpa only [hcon, hobj] using h r hr g hg

/-- Equality of subadditive dual optimal values between `\eqref{eq:dualGeneric_(R,G)fg}` and
`\eqref{eq:dual_genX_MIP}` for any integral generating set `I` of `pureIntConeMonoid K` when
`OmegaEq A G_zero (pureIntConeMonoid K) ⊆ D` (`main.tex:1233-1240`). -/
theorem rgSubadditiveDualOptVal_eq_subadditiveDualOptVal {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {G_zero : Matrix (Fin m) (Fin 0) ℝ}
    (b : Fin m → ℝ) {c : Fin n → ℝ} {d_zero : Fin 0 → ℝ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))}
    {R : Finset (Fin n → ℤ)} {G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)}
    {I : Set ((Fin n → ℤ) × (Fin 0 → ℝ))} {D : Set (Fin m → ℝ)}
    (hΩ : OmegaEq A G_zero (pureIntConeMonoid K) ⊆ D)
    (hRG : IsRGFinitelyGenerated K R G_grp)
    (hI : IsIntegralGeneratingSet (pureIntConeMonoid K) I) :
    rgSubadditiveDualOptVal A b c R G_grp D =
      subadditiveDualOptVal A G_zero b c d_zero I D := by
  rw [rgSubadditiveDualOptVal_def, subadditiveDualOptVal_def]; congr 2; ext f
  exact (isSubadditiveDualFeasible_iff_isRGSubadditiveDualFeasible hΩ hRG hI).symm

/-- Concrete intended-domain non-vacuity check for `IsRGFinitelyGenerated` and
`rgSubadditiveDualOptVal_eq_subadditiveDualOptVal` on `ProperCone.nonnegOrthant (Fin 2)` with a
nontrivial coordinate-swap subgroup `G_grp ≤ GL_2(ℤ)` and singleton seed `R = {![1, 0]}`. -/
theorem rgSubadditiveDual_swap_orthant_example :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let R : Finset (Fin 2 → ℤ) := {![1, 0]}
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let G_zero : Matrix (Fin 1) (Fin 0) ℝ := Matrix.of ![![ ]]
    let b : Fin 1 → ℝ := ![2]
    let c : Fin 2 → ℝ := ![3, 5]
    let d_zero : Fin 0 → ℝ := ![]
    ∃ G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ),
      G_grp ≠ ⊥ ∧ IsRGFinitelyGenerated K R G_grp ∧
      rgSubadditiveDualOptVal A b c R G_grp Set.univ =
        subadditiveDualOptVal A G_zero b c d_zero (pureIntConeMonoid K : Set _) Set.univ := by
  intro K R A G_zero b c d_zero
  let swapMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  have hmul_self : swapMat * swapMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]
  let swapGL : Matrix.GeneralLinearGroup (Fin 2) ℤ := ⟨swapMat, swapMat, hmul_self, hmul_self⟩
  let G_grp : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
    Subgroup.closure ({swapGL} : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ))
  have hne_bot : G_grp ≠ ⊥ := by
    intro hbot
    have hmem : swapGL ∈ (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ)) :=
      hbot ▸ Subgroup.subset_closure (Set.mem_singleton swapGL)
    have h00 : swapGL.1 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 0 0 := by
      rw [Subgroup.mem_bot.mp hmem]
    simp [swapGL, swapMat] at h00
  have hR_sub : (R : Set (Fin 2 → ℤ)) ⊆ (pureIntMonoid K : Set (Fin 2 → ℤ)) := by
    intro z hz
    rw [show z = ![1, 0] by simpa [R] using hz, SetLike.mem_coe, mem_pureIntMonoid_iff,
      ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp
  have hswap_act : ∀ x ∈ K, glConeAct swapGL x ∈ K := by
    intro x hx; rw [ProperCone.mem_nonnegOrthant_iff] at hx ⊢; intro i; fin_cases i
    · simpa [glConeAct_def, swapGL, swapMat, mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    · simpa [glConeAct_def, swapGL, swapMat, mulVec, dotProduct, Fin.sum_univ_two] using hx 0
  have hact_both : ∀ g ∈ G_grp,
      (∀ x ∈ K, glConeAct g x ∈ K) ∧ (∀ x ∈ K, glConeAct g⁻¹ x ∈ K) := by
    intro g hg; induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases Set.mem_singleton_iff.mp hu with rfl
      have hinv : swapGL⁻¹ = swapGL := Units.ext rfl
      exact ⟨hswap_act, fun x hx ↦ hinv.symm ▸ hswap_act x hx⟩
    | one => exact ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
    | mul _ _ _ _ ihu ihv =>
      exact ⟨fun x hx ↦ by rw [glConeAct_mul]; exact ihu.1 _ (ihv.1 x hx),
        fun x hx ↦ by rw [_root_.mul_inv_rev, glConeAct_mul]; exact ihv.2 _ (ihu.2 x hx)⟩
    | inv _ _ ih => exact ⟨ih.2, fun x hx ↦ by simpa using ih.1 x hx⟩
  have hgen : pureIntMonoid K ≤
      AddSubmonoid.closure { z | ∃ g ∈ G_grp, ∃ r ∈ R, g.1 *ᵥ r = z } := by
    intro z hz; rw [mem_pureIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff] at hz
    have hz0 : 0 ≤ z 0 := by have h := hz 0; rw [toEucl_ofLp, intVec_apply] at h; exact_mod_cast h
    have hz1 : 0 ≤ z 1 := by have h := hz 1; rw [toEucl_ofLp, intVec_apply] at h; exact_mod_cast h
    have he1 : (![1, 0] : Fin 2 → ℤ) ∈
        AddSubmonoid.closure { w | ∃ g ∈ G_grp, ∃ r ∈ R, g.1 *ᵥ r = w } :=
      AddSubmonoid.subset_closure ⟨1, G_grp.one_mem, ![1, 0], by simp [R], one_mulVec _⟩
    have he2 : (![0, 1] : Fin 2 → ℤ) ∈
        AddSubmonoid.closure { w | ∃ g ∈ G_grp, ∃ r ∈ R, g.1 *ᵥ r = w } := by
      refine AddSubmonoid.subset_closure ⟨swapGL,
        Subgroup.subset_closure (Set.mem_singleton swapGL), ![1, 0], by simp [R], ?_⟩
      ext i; fin_cases i <;> simp [swapGL, swapMat, mulVec, dotProduct, Fin.sum_univ_two]
    rw [show z = (z 0).toNat • (![1, 0] : Fin 2 → ℤ) + (z 1).toNat • (![0, 1] : Fin 2 → ℤ) by
      ext i; fin_cases i <;> simp [Int.toNat_of_nonneg hz0, Int.toNat_of_nonneg hz1]]
    exact add_mem (nsmul_mem he1 _) (nsmul_mem he2 _)
  have hRG : IsRGFinitelyGenerated K R G_grp :=
    ⟨hR_sub, (Subgroup.fg_iff G_grp).mpr ⟨{swapGL}, by simp [G_grp], Set.finite_singleton swapGL⟩,
      fun g hg x hx ↦ (hact_both g hg).1 x hx, hgen⟩
  exact ⟨G_grp, hne_bot, hRG, rgSubadditiveDualOptVal_eq_subadditiveDualOptVal b
    (Set.subset_univ _) hRG (isIntegralGeneratingSet_self (pureIntConeMonoid K))⟩

end RGFinitelyGenerated

end Papers.arxiv_2410_21467
