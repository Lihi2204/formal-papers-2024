module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner,
"A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP",
arXiv:2408.00718 (2024-08-01), https://arxiv.org/abs/2408.00718.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_00718.MRENSComparison

/-!
# Lagromory Reference Generation and Three-Reference Selection

Formalization of the Lagromory cutting-plane reference generation routine (valid cuts, Gomory
mixed-integer tableau cuts, Lagrangian relaxation dual bounds, Lagromory steps and runs) and the
three-reference selection rule from Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark
Turner, *A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP*
(`arXiv:2408.00718`, 2024-08-01, Subsection 2.2).

## Main declarations

- **Valid MILP cuts, GMI split cuts, and Lagrangian relaxation**: `LinearCut`,
  `LinearCut.IsValidFor`, `LinearCut.Separates`, `LinearCut.notMem_feasibleSet_of_separates`,
  `LinearCut.not_forall_isIntegralAt_of_separates_of_isLPFeasible`, `gmiRowCut`,
  `gmiRowCut_isValidFor`, `gmiRowCut_separates`, `lagrangianObj`, `lagrangianObj_zero`,
  `lagrangianObj_le_obj`, `lagrangianObj_opt_le_milp_obj`,
  `isOptimal_of_lagrangian_complementary_slackness`.
- **Lagromory separator runs**: `LagromoryStep`, `LagromoryStep.IsValid`, `LagromoryRun`,
  `LagromoryRun.iterates`, `LagromoryRun.IsValid`, `LagromoryRun.IsValid.mem_lpFeasibleSet`,
  `LagromoryRun.IsValid.mem_feasibleSet_of_mem_mixedIntPoints`,
  `LagromoryRun.IsValid.lagrangianObj_le_milp_obj`,
  `LagromoryRun.IsValid.isOptimal_of_complementary_slackness`.
- **Three-reference selection**: `selectThreeIndex`, `selectThreeRefs`,
  `card_selectThreeRefs_le_three`, `selectThreeRefs_zero`, `selectThreeRefs_one_of_one`,
  `selectThreeRefs_one_of_ge_two`, `selectThreeRefs_two_of_ge_two`, `selectThreeRefs_last`,
  `mrensFeasibleSet_selectThreeRefs_zero`,
  `mrensFeasibleSet_selectThreeRefs_subset_full_of_hasUnitSpanIntBounds`,
  `rensFeasibleSet_subset_selectThreeRefs_of_hasUnitSpanIntBounds`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Subsection 2.2 (`\label{sec:sol-gen}`, lines 154–173).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### Valid MILP cuts and Lagromory Lagrangian relaxation -/

section CutsAndLagrangian

/-- A linear inequality cut `normal ⬝ᵥ x ≥ rhs` in `n → ℝ`. -/
@[ext] structure LinearCut (n : Type*) where
  /-- Normal vector of the linear inequality cut. -/
  normal : n → ℝ
  /-- Right-hand side threshold of the linear inequality cut (`normal ⬝ᵥ x ≥ rhs`). -/
  rhs : ℝ

namespace LinearCut

/-- Validity of a linear cut for `P`: `cut.rhs ≤ cut.normal ⬝ᵥ x` on `P.feasibleSet`. -/
def IsValidFor {m n : Type*} [Fintype n] (cut : LinearCut n) (P : MILPInstance m n) : Prop :=
  ∀ x ∈ P.feasibleSet, cut.rhs ≤ cut.normal ⬝ᵥ x
lemma isValidFor_def {m n : Type*} [Fintype n] (cut : LinearCut n) (P : MILPInstance m n) :
    cut.IsValidFor P = ∀ x ∈ P.feasibleSet, cut.rhs ≤ cut.normal ⬝ᵥ x := rfl
@[simp, grind =] lemma isValidFor_iff {m n : Type*} [Fintype n] {cut : LinearCut n}
    {P : MILPInstance m n} : cut.IsValidFor P ↔ ∀ x ∈ P.feasibleSet, cut.rhs ≤ cut.normal ⬝ᵥ x :=
  Iff.rfl
/-- Separation predicate: `cut` separates `x` when `cut.normal ⬝ᵥ x < cut.rhs`. -/
def Separates {n : Type*} [Fintype n] (cut : LinearCut n) (x : n → ℝ) : Prop :=
  cut.normal ⬝ᵥ x < cut.rhs
lemma separates_def {n : Type*} [Fintype n] (cut : LinearCut n) (x : n → ℝ) :
    cut.Separates x = (cut.normal ⬝ᵥ x < cut.rhs) := rfl
@[simp, grind =] lemma separates_iff {n : Type*} [Fintype n] {cut : LinearCut n} {x : n → ℝ} :
    cut.Separates x ↔ cut.normal ⬝ᵥ x < cut.rhs := Iff.rfl
/-- Any vector separated by a valid cut of `P` is excluded from `P.feasibleSet`. -/
theorem notMem_feasibleSet_of_separates {m n : Type*} [Fintype n] {cut : LinearCut n}
    {P : MILPInstance m n} {x : n → ℝ} (hvalid : cut.IsValidFor P) (hsep : cut.Separates x) :
    x ∉ P.feasibleSet := fun hx ↦ not_le_of_gt hsep (hvalid x hx)
/-- An LP-feasible point separated by a valid cut of `P` cannot be integral on every variable in
`P.intVars`, certifying fractionality that triggers another Lagromory separation round. -/
theorem not_forall_isIntegralAt_of_separates_of_isLPFeasible {m n : Type*} [Fintype n]
    {cut : LinearCut n} {P : MILPInstance m n} {x : n → ℝ} (hvalid : cut.IsValidFor P)
    (hsep : cut.Separates x) (hlp : P.IsLPFeasible x) : ¬ ∀ j ∈ P.intVars, IsIntegralAt x j := by
  intro hint
  have hxInt : x ∈ mixedIntPoints (P.intVars : Set n) :=
    mem_mixedIntPoints_iff.mpr fun j hj ↦ isIntegralAt_iff.mp (hint j (Finset.mem_coe.mp hj))
  exact notMem_feasibleSet_of_separates hvalid hsep
    (MILPInstance.mem_feasibleSet_iff.mpr ⟨hlp, hxInt⟩)
end LinearCut

/-- Gomory mixed-integer (GMI) cut derived from a simplex tableau row
`x j + (aPos ⬝ᵥ x - bPos) - (aNeg ⬝ᵥ x - bNeg) = r₀` at basic integer variable `j`,
with fractional part `f₀ = r₀ - (⌊r₀⌋ : ℝ)`:
`(1 / f₀) * (aPos ⬝ᵥ x - bPos) + (1 / (1 - f₀)) * (aNeg ⬝ᵥ x - bNeg) ≥ 1`. -/
noncomputable def gmiRowCut {n : Type*} (aPos aNeg : n → ℝ) (bPos bNeg r₀ : ℝ) :
    LinearCut n where
  normal := let f₀ := r₀ - (⌊r₀⌋ : ℝ); (1 / f₀) • aPos + (1 / (1 - f₀)) • aNeg
  rhs := let f₀ := r₀ - (⌊r₀⌋ : ℝ); 1 + (1 / f₀) * bPos + (1 / (1 - f₀)) * bNeg
lemma gmiRowCut_def {n : Type*} (aPos aNeg : n → ℝ) (bPos bNeg r₀ : ℝ) :
    gmiRowCut aPos aNeg bPos bNeg r₀ =
      { normal := let f₀ := r₀ - (⌊r₀⌋ : ℝ); (1 / f₀) • aPos + (1 / (1 - f₀)) • aNeg
        rhs := let f₀ := r₀ - (⌊r₀⌋ : ℝ); 1 + (1 / f₀) * bPos + (1 / (1 - f₀)) * bNeg } := rfl
@[simp, grind =] lemma gmiRowCut_normal {n : Type*} (aPos aNeg : n → ℝ) (bPos bNeg r₀ : ℝ) :
    (gmiRowCut aPos aNeg bPos bNeg r₀).normal =
      (1 / (r₀ - (⌊r₀⌋ : ℝ))) • aPos + (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) • aNeg := rfl
@[simp, grind =] lemma gmiRowCut_rhs {n : Type*} (aPos aNeg : n → ℝ) (bPos bNeg r₀ : ℝ) :
    (gmiRowCut aPos aNeg bPos bNeg r₀).rhs =
      1 + (1 / (r₀ - (⌊r₀⌋ : ℝ))) * bPos + (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) * bNeg := rfl

/-- Validity of `gmiRowCut`: whenever `x j + (aPos ⬝ᵥ x - bPos) - (aNeg ⬝ᵥ x - bNeg) = r₀` on
`P.feasibleSet` for an integer variable `j ∈ P.intVars`, with nonnegative slack terms
`aPos ⬝ᵥ x - bPos ≥ 0` and `aNeg ⬝ᵥ x - bNeg ≥ 0` and non-integral `r₀`, the GMI cut is valid for
`P`. -/
theorem gmiRowCut_isValidFor {m n : Type*} [Fintype n] {P : MILPInstance m n}
    {aPos aNeg : n → ℝ} {bPos bNeg r₀ : ℝ} {j : n} (hj : j ∈ P.intVars)
    (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = r₀)
    (hsPos : ∀ x ∈ P.feasibleSet, bPos ≤ aPos ⬝ᵥ x)
    (hsNeg : ∀ x ∈ P.feasibleSet, bNeg ≤ aNeg ⬝ᵥ x)
    (hrow : ∀ x ∈ P.feasibleSet, x j + (aPos ⬝ᵥ x - bPos) - (aNeg ⬝ᵥ x - bNeg) = r₀) :
    (gmiRowCut aPos aNeg bPos bNeg r₀).IsValidFor P := by
  intro x hx
  have hfPos : 0 < r₀ - (⌊r₀⌋ : ℝ) := sub_pos.mpr
    (lt_of_le_of_ne (Int.floor_le r₀) fun heq ↦ hfrac ⟨⌊r₀⌋, heq⟩)
  have hfLt : r₀ - (⌊r₀⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r₀)
  have hfSubPos : 0 < 1 - (r₀ - (⌊r₀⌋ : ℝ)) := sub_pos.mpr hfLt
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp
    (MILPInstance.mem_feasibleSet_iff.mp hx).mem_mixedIntPoints j hj
  have hS1 : 0 ≤ aPos ⬝ᵥ x - bPos := sub_nonneg.mpr (hsPos x hx)
  have hS2 : 0 ≤ aNeg ⬝ᵥ x - bNeg := sub_nonneg.mpr (hsNeg x hx)
  have hdot : (gmiRowCut aPos aNeg bPos bNeg r₀).normal ⬝ᵥ x -
      (gmiRowCut aPos aNeg bPos bNeg r₀).rhs =
      (1 / (r₀ - (⌊r₀⌋ : ℝ))) * (aPos ⬝ᵥ x - bPos) +
        (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) * (aNeg ⬝ᵥ x - bNeg) - 1 := by
    simp only [gmiRowCut_normal, gmiRowCut_rhs, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  suffices hge : 1 ≤ (1 / (r₀ - (⌊r₀⌋ : ℝ))) * (aPos ⬝ᵥ x - bPos) +
      (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) * (aNeg ⬝ᵥ x - bNeg) by linarith
  have hrx := hrow x hx
  rcases le_or_gt z ⌊r₀⌋ with hzLe | hzGt
  · have hxLe : x j ≤ (⌊r₀⌋ : ℝ) := by rw [← hz]; exact_mod_cast hzLe
    have hGe1 : 1 ≤ (1 / (r₀ - (⌊r₀⌋ : ℝ))) * (aPos ⬝ᵥ x - bPos) := by
      rw [one_div, inv_mul_eq_div, one_le_div hfPos]
      linarith
    have hNonneg2 : 0 ≤ (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) * (aNeg ⬝ᵥ x - bNeg) :=
      mul_nonneg (one_div_nonneg.mpr hfSubPos.le) hS2
    linarith
  · have hzGe : ⌊r₀⌋ + 1 ≤ z := hzGt
    have hxGe : (⌊r₀⌋ : ℝ) + 1 ≤ x j := by rw [← hz]; exact_mod_cast hzGe
    have hGe2 : 1 ≤ (1 / (1 - (r₀ - (⌊r₀⌋ : ℝ)))) * (aNeg ⬝ᵥ x - bNeg) := by
      rw [one_div, inv_mul_eq_div, one_le_div hfSubPos]
      linarith
    have hNonneg1 : 0 ≤ (1 / (r₀ - (⌊r₀⌋ : ℝ))) * (aPos ⬝ᵥ x - bPos) :=
      mul_nonneg (one_div_nonneg.mpr hfPos.le) hS1
    linarith

/-- Separation of a basis solution `x₀` at which both nonbasic slack sums vanish when `r₀` is
non-integral: `gmiRowCut` strictly separates `x₀`. -/
theorem gmiRowCut_separates {n : Type*} [Fintype n] {aPos aNeg : n → ℝ} {bPos bNeg r₀ : ℝ}
    {x₀ : n → ℝ} (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = r₀)
    (hZeroPos : aPos ⬝ᵥ x₀ = bPos) (hZeroNeg : aNeg ⬝ᵥ x₀ = bNeg) :
    (gmiRowCut aPos aNeg bPos bNeg r₀).Separates x₀ := by
  have hfPos : 0 < r₀ - (⌊r₀⌋ : ℝ) := sub_pos.mpr
    (lt_of_le_of_ne (Int.floor_le r₀) fun heq ↦ hfrac ⟨⌊r₀⌋, heq⟩)
  have hOne : 0 < (r₀ - (⌊r₀⌋ : ℝ)) / (r₀ - (⌊r₀⌋ : ℝ)) := div_pos hfPos hfPos
  rw [LinearCut.separates_iff, gmiRowCut_normal, gmiRowCut_rhs, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, hZeroPos, hZeroNeg]
  rw [div_self hfPos.ne'] at hOne
  linarith

/-- Lagrangian relaxation objective dualizing cuts `cuts` with multipliers `lam`:
`P.obj x + ∑ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x)`. -/
def lagrangianObj {m n r : Type*} [Fintype n] [Fintype r] (P : MILPInstance m n)
    (cuts : r → LinearCut n) (lam : r → ℝ) (x : n → ℝ) : ℝ :=
  P.obj x + ∑ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x)
lemma lagrangianObj_def {m n r : Type*} [Fintype n] [Fintype r] (P : MILPInstance m n)
    (cuts : r → LinearCut n) (lam : r → ℝ) (x : n → ℝ) : lagrangianObj P cuts lam x =
      P.obj x + ∑ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x) := rfl
@[simp, grind =] lemma lagrangianObj_apply {m n r : Type*} [Fintype n] [Fintype r]
    (P : MILPInstance m n) (cuts : r → LinearCut n) (lam : r → ℝ) (x : n → ℝ) :
    lagrangianObj P cuts lam x =
      P.obj x + ∑ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x) := rfl
/-- With zero multipliers, the Lagrangian objective reduces to `P.obj`. -/
theorem lagrangianObj_zero {m n r : Type*} [Fintype n] [Fintype r] (P : MILPInstance m n)
    (cuts : r → LinearCut n) (x : n → ℝ) : lagrangianObj P cuts 0 x = P.obj x := by
  simp [lagrangianObj_apply]
/-- Pointwise Lagrangian lower bound: for nonnegative multipliers and valid cuts of `P`,
`lagrangianObj P cuts lam x ≤ P.obj x` at every `x ∈ P.feasibleSet`. -/
theorem lagrangianObj_le_obj {m n r : Type*} [Fintype n] [Fintype r] {P : MILPInstance m n}
    {cuts : r → LinearCut n} {lam : r → ℝ} {x : n → ℝ} (hlam : ∀ s, 0 ≤ lam s)
    (hcuts : ∀ s, (cuts s).IsValidFor P) (hx : x ∈ P.feasibleSet) :
    lagrangianObj P cuts lam x ≤ P.obj x := by
  rw [lagrangianObj_apply]
  have hsum : ∑ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x) ≤ 0 :=
    Finset.sum_nonpos fun s _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam s) (sub_nonpos.mpr (hcuts s x hx))
  linarith
/-- Weak Lagrangian duality: any minimizer `xLag` of `lagrangianObj P cuts lam` over
`P.lpFeasibleSet` bounds `P.obj xIP` from below for every `xIP ∈ P.feasibleSet`. -/
theorem lagrangianObj_opt_le_milp_obj {m n r : Type*} [Fintype n] [Fintype r]
    {P : MILPInstance m n} {cuts : r → LinearCut n} {lam : r → ℝ} {xLag xIP : n → ℝ}
    (hmin : IsMinOn (lagrangianObj P cuts lam) P.lpFeasibleSet xLag)
    (hlam : ∀ s, 0 ≤ lam s) (hcuts : ∀ s, (cuts s).IsValidFor P) (hxIP : xIP ∈ P.feasibleSet) :
    lagrangianObj P cuts lam xLag ≤ P.obj xIP :=
  le_trans (hmin (P.feasibleSet_subset_lpFeasibleSet hxIP)) (lagrangianObj_le_obj hlam hcuts hxIP)
/-- Lagrangian optimality certificate: an MILP-feasible point `x` minimizing `lagrangianObj` on
`P.lpFeasibleSet` with nonnegative multipliers on valid cuts and complementary slackness is
optimal for `P`. -/
theorem isOptimal_of_lagrangian_complementary_slackness {m n r : Type*} [Fintype n] [Fintype r]
    {P : MILPInstance m n} {cuts : r → LinearCut n} {lam : r → ℝ} {x : n → ℝ}
    (hx : P.IsFeasible x) (hmin : IsMinOn (lagrangianObj P cuts lam) P.lpFeasibleSet x)
    (hlam : ∀ s, 0 ≤ lam s) (hcuts : ∀ s, (cuts s).IsValidFor P)
    (hcs : ∀ s, lam s * ((cuts s).rhs - (cuts s).normal ⬝ᵥ x) = 0) : P.IsOptimal x := by
  refine MILPInstance.isOptimal_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
  have hEq : lagrangianObj P cuts lam x = P.obj x := by
    rw [lagrangianObj_apply, Finset.sum_eq_zero (fun s _ ↦ hcs s), add_zero]
  exact hEq ▸ lagrangianObj_opt_le_milp_obj hmin hlam hcuts hy

/-- One iteration of the Lagromory cutting-plane separator: a finite family of cuts, Lagrangian
multipliers, and the optimal solution `sol` to the Lagrangian LP relaxation. -/
@[ext] structure LagromoryStep (n : Type*) where
  /-- Number of cuts dualized in this iteration. -/
  numCuts : ℕ
  /-- Family of linear cuts dualized into the Lagrangian objective. -/
  cuts : Fin numCuts → LinearCut n
  /-- Lagrangian multipliers associated with `cuts`. -/
  lam : Fin numCuts → ℝ
  /-- Optimal solution of the Lagrangian LP relaxation in this iteration. -/
  sol : n → ℝ

namespace LagromoryStep

/-- Validity of a Lagromory iteration for `P`: `step.sol` is LP-feasible, all cuts are valid for
`P`, all multipliers are nonnegative, and `step.sol` minimizes `lagrangianObj` over
`P.lpFeasibleSet`. -/
def IsValid {m n : Type*} [Fintype n] (step : LagromoryStep n) (P : MILPInstance m n) : Prop :=
  P.IsLPFeasible step.sol ∧ (∀ s, (step.cuts s).IsValidFor P) ∧ (∀ s, 0 ≤ step.lam s) ∧
    IsMinOn (lagrangianObj P step.cuts step.lam) P.lpFeasibleSet step.sol
lemma isValid_def {m n : Type*} [Fintype n] (step : LagromoryStep n) (P : MILPInstance m n) :
    step.IsValid P = (P.IsLPFeasible step.sol ∧ (∀ s, (step.cuts s).IsValidFor P) ∧
      (∀ s, 0 ≤ step.lam s) ∧
      IsMinOn (lagrangianObj P step.cuts step.lam) P.lpFeasibleSet step.sol) := rfl
@[simp, grind =] lemma isValid_iff {m n : Type*} [Fintype n] {step : LagromoryStep n}
    {P : MILPInstance m n} :
    step.IsValid P ↔ P.IsLPFeasible step.sol ∧ (∀ s, (step.cuts s).IsValidFor P) ∧
      (∀ s, 0 ≤ step.lam s) ∧
      IsMinOn (lagrangianObj P step.cuts step.lam) P.lpFeasibleSet step.sol := Iff.rfl
/-- The iterate of a valid Lagromory step is LP-feasible for `P`. -/
theorem IsValid.isLPFeasible {m n : Type*} [Fintype n] {step : LagromoryStep n}
    {P : MILPInstance m n} (h : step.IsValid P) : P.IsLPFeasible step.sol := h.1
/-- Every cut used in a valid Lagromory step is valid for `P`. -/
theorem IsValid.isValidFor {m n : Type*} [Fintype n] {step : LagromoryStep n}
    {P : MILPInstance m n} (h : step.IsValid P) (s : Fin step.numCuts) :
    (step.cuts s).IsValidFor P := h.2.1 s
/-- Every multiplier in a valid Lagromory step is nonnegative. -/
theorem IsValid.lam_nonneg {m n : Type*} [Fintype n] {step : LagromoryStep n}
    {P : MILPInstance m n} (h : step.IsValid P) (s : Fin step.numCuts) : 0 ≤ step.lam s := h.2.2.1 s
/-- The iterate of a valid Lagromory step minimizes its Lagrangian objective on
`P.lpFeasibleSet`. -/
theorem IsValid.isMinOn {m n : Type*} [Fintype n] {step : LagromoryStep n}
    {P : MILPInstance m n} (h : step.IsValid P) :
    IsMinOn (lagrangianObj P step.cuts step.lam) P.lpFeasibleSet step.sol := h.2.2.2
end LagromoryStep

/-- A `k`-step Lagromory separator run starting from base LP solution `baseSol`. -/
@[ext] structure LagromoryRun (n : Type*) (k : ℕ) where
  /-- Initial LP relaxation optimum $\bar{x}^{(0)}$. -/
  baseSol : n → ℝ
  /-- Sequence of `k` Lagromory Lagrangian iterations. -/
  steps : Fin k → LagromoryStep n

namespace LagromoryRun
/-- The `(k + 1)`-point sequence of iterates `0 ↦ run.baseSol`, `t.succ ↦ (run.steps t).sol`. -/
def iterates {n : Type*} {k : ℕ} (run : LagromoryRun n k) : Fin (k + 1) → (n → ℝ) :=
  Fin.cases run.baseSol fun t ↦ (run.steps t).sol
lemma iterates_def {n : Type*} {k : ℕ} (run : LagromoryRun n k) :
    run.iterates = Fin.cases run.baseSol fun t ↦ (run.steps t).sol := rfl
@[simp, grind =] lemma iterates_zero {n : Type*} {k : ℕ} (run : LagromoryRun n k) :
    run.iterates 0 = run.baseSol := by simp [iterates_def]
@[simp, grind =] lemma iterates_succ {n : Type*} {k : ℕ} (run : LagromoryRun n k) (t : Fin k) :
    run.iterates t.succ = (run.steps t).sol := by simp [iterates_def]
/-- Validity of a Lagromory run for `P`: `run.baseSol` is LP-optimal for `P` and every step
`run.steps t` is valid for `P`. -/
def IsValid {m n : Type*} [Fintype n] {k : ℕ} (run : LagromoryRun n k)
    (P : MILPInstance m n) : Prop := P.IsLPOptimal run.baseSol ∧ ∀ t, (run.steps t).IsValid P
lemma isValid_def {m n : Type*} [Fintype n] {k : ℕ} (run : LagromoryRun n k)
    (P : MILPInstance m n) :
    run.IsValid P = (P.IsLPOptimal run.baseSol ∧ ∀ t, (run.steps t).IsValid P) := rfl
@[simp, grind =] lemma isValid_iff {m n : Type*} [Fintype n] {k : ℕ} {run : LagromoryRun n k}
    {P : MILPInstance m n} :
    run.IsValid P ↔ P.IsLPOptimal run.baseSol ∧ ∀ t, (run.steps t).IsValid P := Iff.rfl
/-- The base solution of a valid Lagromory run is LP-optimal for `P`. -/
theorem IsValid.isLPOptimal_base {m n : Type*} [Fintype n] {k : ℕ} {run : LagromoryRun n k}
    {P : MILPInstance m n} (h : run.IsValid P) : P.IsLPOptimal run.baseSol := h.1
/-- Every step of a valid Lagromory run is valid for `P`. -/
theorem IsValid.step_isValid {m n : Type*} [Fintype n] {k : ℕ} {run : LagromoryRun n k}
    {P : MILPInstance m n} (h : run.IsValid P) (t : Fin k) : (run.steps t).IsValid P := h.2 t
/-- Every iterate of a valid Lagromory run is LP-feasible for `P`. -/
theorem IsValid.isLPFeasible {m n : Type*} [Fintype n] {k : ℕ} {run : LagromoryRun n k}
    {P : MILPInstance m n} (h : run.IsValid P) (i : Fin (k + 1)) :
    P.IsLPFeasible (run.iterates i) :=
  Fin.cases (by rw [iterates_zero]; exact h.1.isLPFeasible)
    (fun t ↦ by rw [iterates_succ]; exact (h.2 t).isLPFeasible) i
/-- Every iterate of a valid Lagromory run stays within `P.lpFeasibleSet`. -/
theorem IsValid.mem_lpFeasibleSet {m n : Type*} [Fintype n] {k : ℕ} {run : LagromoryRun n k}
    {P : MILPInstance m n} (h : run.IsValid P) (i : Fin (k + 1)) :
    run.iterates i ∈ P.lpFeasibleSet := MILPInstance.mem_lpFeasibleSet_iff.mpr (h.isLPFeasible i)
/-- Any iterate of a valid Lagromory run in `mixedIntPoints (P.intVars : Set n)` is in
`P.feasibleSet`. -/
theorem IsValid.mem_feasibleSet_of_mem_mixedIntPoints {m n : Type*} [Fintype n] {k : ℕ}
    {run : LagromoryRun n k} {P : MILPInstance m n} (h : run.IsValid P) {i : Fin (k + 1)}
    (hi : run.iterates i ∈ mixedIntPoints (P.intVars : Set n)) :
    run.iterates i ∈ P.feasibleSet := MILPInstance.mem_feasibleSet_iff.mpr ⟨h.isLPFeasible i, hi⟩
/-- Every step of a valid Lagromory run yields a Lagrangian lower bound on `P.feasibleSet`. -/
theorem IsValid.lagrangianObj_le_milp_obj {m n : Type*} [Fintype n] {k : ℕ}
    {run : LagromoryRun n k} {P : MILPInstance m n} (h : run.IsValid P) (t : Fin k)
    {x : n → ℝ} (hx : x ∈ P.feasibleSet) :
    lagrangianObj P (run.steps t).cuts (run.steps t).lam (run.steps t).sol ≤ P.obj x :=
  lagrangianObj_opt_le_milp_obj (h.2 t).isMinOn (h.2 t).lam_nonneg (h.2 t).isValidFor hx
/-- If step `t` of a valid Lagromory run yields an integral iterate satisfying complementary
slackness, then that iterate is globally optimal for `P`. -/
theorem IsValid.isOptimal_of_complementary_slackness {m n : Type*} [Fintype n] {k : ℕ}
    {run : LagromoryRun n k} {P : MILPInstance m n} (h : run.IsValid P) (t : Fin k)
    (htInt : run.iterates t.succ ∈ mixedIntPoints (P.intVars : Set n))
    (hcs : ∀ s, (run.steps t).lam s *
      (((run.steps t).cuts s).rhs - ((run.steps t).cuts s).normal ⬝ᵥ run.iterates t.succ) = 0) :
    P.IsOptimal (run.iterates t.succ) := by
  have hFeas := MILPInstance.mem_feasibleSet_iff.mp (h.mem_feasibleSet_of_mem_mixedIntPoints htInt)
  rw [iterates_succ] at hFeas hcs ⊢
  exact isOptimal_of_lagrangian_complementary_slackness hFeas (h.2 t).isMinOn
    (h.2 t).lam_nonneg (h.2 t).isValidFor hcs
end LagromoryRun

end CutsAndLagrangian

/-! ### Three-reference selection -/

section ThreeReferenceSelection

/-- `min (k + 1) 3` is always nonzero, giving `Nonempty (Fin (min (k + 1) 3))` and `0`. -/
local instance instNeZeroMinAddOneThree (k : ℕ) : NeZero (min (k + 1) 3) := ⟨by omega⟩

/-- Index selection for at most three reference solutions from a `(k + 1)`-element sequence:
`0 ↦ 0`; when `k = 1`, `1 ↦ 1`; when `k ≥ 2`, `1 ↦ k - 1` and `2 ↦ k`. -/
def selectThreeIndex (k : ℕ) (i : Fin (min (k + 1) 3)) : Fin (k + 1) :=
  if i.val = 0 then 0 else if k ≤ 1 then ⟨i.val, by omega⟩
  else if i.val = 1 then ⟨k - 1, by omega⟩ else ⟨k, by omega⟩
lemma selectThreeIndex_def (k : ℕ) (i : Fin (min (k + 1) 3)) :
    selectThreeIndex k i = if i.val = 0 then 0 else if k ≤ 1 then ⟨i.val, by omega⟩
      else if i.val = 1 then ⟨k - 1, by omega⟩ else ⟨k, by omega⟩ := rfl
@[simp, grind =] lemma selectThreeIndex_zero (k : ℕ) : selectThreeIndex k 0 = 0 := by
  simp [selectThreeIndex_def]
lemma selectThreeIndex_one_of_one : selectThreeIndex 1 1 = 1 := by decide
lemma selectThreeIndex_one_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    selectThreeIndex k ⟨1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  simp [selectThreeIndex_def, show ¬ k ≤ 1 by omega]
lemma selectThreeIndex_two_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    selectThreeIndex k ⟨2, by omega⟩ = ⟨k, by omega⟩ := by
  simp [selectThreeIndex_def, show ¬ k ≤ 1 by omega]
lemma selectThreeIndex_last (k : ℕ) :
    selectThreeIndex k ⟨min (k + 1) 3 - 1, by omega⟩ = Fin.last k := by
  ext; rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
  · simp [selectThreeIndex_def]
  · simp [selectThreeIndex_def]
  · simp [selectThreeIndex_def, show ¬ k ≤ 1 by omega, show min (k + 1) 3 - 1 = 2 by omega]
/-- Subsequence selecting at most three reference solutions (`seq 0` and the last two elements)
from `seq : Fin (k + 1) → (n → ℝ)`. -/
def selectThreeRefs {n : Type*} {k : ℕ} (seq : Fin (k + 1) → (n → ℝ)) :
    Fin (min (k + 1) 3) → (n → ℝ) := seq ∘ selectThreeIndex k
lemma selectThreeRefs_def {n : Type*} {k : ℕ} (seq : Fin (k + 1) → (n → ℝ)) :
    selectThreeRefs seq = seq ∘ selectThreeIndex k := rfl
@[simp, grind =] lemma selectThreeRefs_apply {n : Type*} {k : ℕ} (seq : Fin (k + 1) → (n → ℝ))
    (i : Fin (min (k + 1) 3)) : selectThreeRefs seq i = seq (selectThreeIndex k i) := rfl

/-- `selectThreeRefs` selects at most three reference solutions. -/
theorem card_selectThreeRefs_le_three (k : ℕ) : Fintype.card (Fin (min (k + 1) 3)) ≤ 3 := by
  rw [Fintype.card_fin]; exact min_le_right (k + 1) 3
/-- The first selected reference is always `seq 0`. -/
theorem selectThreeRefs_zero {n : Type*} {k : ℕ} (seq : Fin (k + 1) → (n → ℝ)) :
    selectThreeRefs seq 0 = seq 0 := by rw [selectThreeRefs_apply, selectThreeIndex_zero]
/-- For a two-element sequence (`k = 1`), the second selected reference is `seq 1`. -/
theorem selectThreeRefs_one_of_one {n : Type*} (seq : Fin 2 → (n → ℝ)) :
    selectThreeRefs seq 1 = seq 1 := by rw [selectThreeRefs_apply, selectThreeIndex_one_of_one]
/-- When `k ≥ 2`, the second selected reference is `seq ⟨k - 1, _⟩`. -/
theorem selectThreeRefs_one_of_ge_two {n : Type*} {k : ℕ} (hk : 2 ≤ k)
    (seq : Fin (k + 1) → (n → ℝ)) :
    selectThreeRefs seq ⟨1, by omega⟩ = seq ⟨k - 1, by omega⟩ := by
  rw [selectThreeRefs_apply, selectThreeIndex_one_of_ge_two hk]
/-- When `k ≥ 2`, the third selected reference is `seq ⟨k, _⟩`. -/
theorem selectThreeRefs_two_of_ge_two {n : Type*} {k : ℕ} (hk : 2 ≤ k)
    (seq : Fin (k + 1) → (n → ℝ)) :
    selectThreeRefs seq ⟨2, by omega⟩ = seq ⟨k, by omega⟩ := by
  rw [selectThreeRefs_apply, selectThreeIndex_two_of_ge_two hk]
/-- The last selected reference is always `seq (Fin.last k)`. -/
theorem selectThreeRefs_last {n : Type*} {k : ℕ} (seq : Fin (k + 1) → (n → ℝ)) :
    selectThreeRefs seq ⟨min (k + 1) 3 - 1, by omega⟩ = seq (Fin.last k) := by
  rw [selectThreeRefs_apply, selectThreeIndex_last]

/-- When `k = 0`, `selectThreeRefs seq` recovers the RENS feasible set around `seq 0`. -/
theorem mrensFeasibleSet_selectThreeRefs_zero {m n : Type*} (P : MILPInstance m n) [Fintype n]
    (seq : Fin 1 → (n → ℝ)) :
    P.mrensFeasibleSet (selectThreeRefs seq) = P.rensFeasibleSet (seq 0) :=
  P.mrensFeasibleSet_eq_rensFeasibleSet_of_const fun i ↦ by fin_cases i; simp

/-- Under `HasUnitSpanIntBounds` and box bounds on `seq`, the three-reference MRENS neighborhood
is contained in the full-sequence MRENS neighborhood. -/
theorem mrensFeasibleSet_selectThreeRefs_subset_full_of_hasUnitSpanIntBounds {m n : Type*}
    {P : MILPInstance m n} [Fintype n] {k : ℕ} (hSpan : P.HasUnitSpanIntBounds)
    {seq : Fin (k + 1) → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ seq i j ∧ seq i j ≤ P.u j) :
    P.mrensFeasibleSet (selectThreeRefs seq) ⊆ P.mrensFeasibleSet seq :=
  P.mrensFeasibleSet_comp_subset_of_hasUnitSpanIntBounds hSpan hBound (selectThreeIndex k)

/-- Under `HasUnitSpanIntBounds` and box bounds on `seq`, the RENS neighborhood around `seq 0` is
contained in the three-reference MRENS neighborhood. -/
theorem rensFeasibleSet_subset_selectThreeRefs_of_hasUnitSpanIntBounds {m n : Type*}
    {P : MILPInstance m n} [Fintype n] {k : ℕ} (hSpan : P.HasUnitSpanIntBounds)
    {seq : Fin (k + 1) → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ seq i j ∧ seq i j ≤ P.u j) :
    P.rensFeasibleSet (seq 0) ⊆ P.mrensFeasibleSet (selectThreeRefs seq) := by
  have h := P.rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds hSpan
    (refs := selectThreeRefs seq) (fun i j hj ↦ hBound (selectThreeIndex k i) j hj) 0
  simpa [selectThreeRefs_zero] using h

/-- For a valid Lagromory run on a `HasUnitSpanIntBounds` MILP, the three-reference MRENS
feasible set sits inside the full-run MRENS feasible set. -/
theorem LagromoryRun.IsValid.mrensFeasibleSet_selectThreeRefs_subset_full {m n : Type*}
    [Fintype n] {k : ℕ} {run : LagromoryRun n k} {P : MILPInstance m n}
    (hrun : run.IsValid P) (hSpan : P.HasUnitSpanIntBounds) :
    P.mrensFeasibleSet (selectThreeRefs run.iterates) ⊆ P.mrensFeasibleSet run.iterates :=
  mrensFeasibleSet_selectThreeRefs_subset_full_of_hasUnitSpanIntBounds hSpan
    fun i j _ ↦ ⟨(hrun.isLPFeasible i).lower_le j, (hrun.isLPFeasible i).le_upper j⟩

/-- For a valid Lagromory run on a `HasUnitSpanIntBounds` MILP, the RENS feasible set around
`run.baseSol` is contained in the three-reference MRENS feasible set. -/
theorem LagromoryRun.IsValid.rensFeasibleSet_subset_selectThreeRefs {m n : Type*}
    [Fintype n] {k : ℕ} {run : LagromoryRun n k} {P : MILPInstance m n}
    (hrun : run.IsValid P) (hSpan : P.HasUnitSpanIntBounds) :
    P.rensFeasibleSet run.baseSol ⊆ P.mrensFeasibleSet (selectThreeRefs run.iterates) := by
  simpa [LagromoryRun.iterates_zero] using
    rensFeasibleSet_subset_selectThreeRefs_of_hasUnitSpanIntBounds hSpan
      fun i j _ ↦ ⟨(hrun.isLPFeasible i).lower_le j, (hrun.isLPFeasible i).le_upper j⟩

end ThreeReferenceSelection

end Papers.arxiv_2408_00718
