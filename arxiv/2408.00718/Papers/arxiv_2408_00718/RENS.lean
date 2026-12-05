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

public import Papers.arxiv_2408_00718.MILP
public import Papers.arxiv_2408_00718.MILPExamples

/-!
# Single-Reference RENS Sub-MILP Neighborhood

Formalization of the single-reference Relaxation Enforced Neighborhood Search (RENS) sub-MILP
from Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner, *A Multi-Reference
Relaxation Enforced Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`, 2024-08-01,
Section 2.1), including coordinate fixing, binary branching on fractional coordinates, pure-binary
recovery, and an infeasibility witness.

## Main declarations

- **RENS sub-MILP**: `MILPInstance.rensLower`, `MILPInstance.rensUpper`,
  `MILPInstance.rensSubMILP`, `MILPInstance.IsRENSFeasible`, `MILPInstance.rensFeasibleSet`,
  `MILPInstance.rensSubMILP_feasibleSet_eq`, `MILPInstance.IsRENSOptimal`,
  `MILPInstance.rens_optimal_obj_ge_lp_obj`, `MILPInstance.rensSubMILP_isOptimal_iff`.
- **Coordinate integrality, fixing, and pure-binary recovery**: `IsIntegralAt`,
  `isIntegralAt_iff_floor_eq_ceil`, `IsFullyFractionalOn`,
  `MILPInstance.rens_eq_of_isIntegralAt`, `MILPInstance.rens_mem_pair_of_not_isIntegralAt`,
  `MILPInstance.isPureBinary_isFullyFractionalOn_iff_mem_Ioo`,
  `MILPInstance.rensFeasibleSet_eq_feasibleSet_of_isPureBinary`,
  `exists_rensFeasibleSet_ssubset_of_isPureBinary_not_fullyFractional`,
  `rensInfeasibleExample`, `rensInfeasibleExample_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01):
- `\label{sec:main}` and `\label{sec:mrens}`: Section 2 and Subsection 2.1 overview of RENS.
- `\label{eq:milp-rens}`: `MILPInstance.rensSubMILP`, `MILPInstance.IsRENSFeasible`,
  `MILPInstance.rensFeasibleSet`, `MILPInstance.IsRENSOptimal`,
  `MILPInstance.rens_eq_of_isIntegralAt`, `MILPInstance.rens_mem_pair_of_not_isIntegralAt`,
  `MILPInstance.rensFeasibleSet_eq_feasibleSet_of_isPureBinary`, `rensInfeasibleExample_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### RENS sub-MILP neighborhood -/

namespace MILPInstance

section RENSSubMILP

variable {m n : Type*} (P : MILPInstance m n) [DecidableEq n]

/-- Coordinatewise RENS lower bound: `⌊x₀ j⌋` on integer-constrained variables `j ∈ P.intVars`,
and `P.l j` on continuous variables. -/
noncomputable def rensLower (x₀ : n → ℝ) (j : n) : ℝ :=
  if j ∈ P.intVars then (⌊x₀ j⌋ : ℝ) else P.l j
lemma rensLower_def (x₀ : n → ℝ) (j : n) :
    P.rensLower x₀ j = if j ∈ P.intVars then (⌊x₀ j⌋ : ℝ) else P.l j := rfl
@[simp, grind =] lemma rensLower_apply (x₀ : n → ℝ) (j : n) :
    P.rensLower x₀ j = if j ∈ P.intVars then (⌊x₀ j⌋ : ℝ) else P.l j := rfl

/-- On an integer variable `j ∈ P.intVars`, `P.rensLower x₀ j = ⌊x₀ j⌋`. -/
theorem rensLower_of_mem (x₀ : n → ℝ) {j : n} (hj : j ∈ P.intVars) :
    P.rensLower x₀ j = (⌊x₀ j⌋ : ℝ) := by simp [rensLower_apply, hj]

/-- On a continuous variable `j ∉ P.intVars`, `P.rensLower x₀ j = P.l j`. -/
theorem rensLower_of_notMem (x₀ : n → ℝ) {j : n} (hj : j ∉ P.intVars) :
    P.rensLower x₀ j = P.l j := by simp [rensLower_apply, hj]

/-- Coordinatewise RENS upper bound: `⌈x₀ j⌉` on integer-constrained variables `j ∈ P.intVars`,
and `P.u j` on continuous variables. -/
noncomputable def rensUpper (x₀ : n → ℝ) (j : n) : ℝ :=
  if j ∈ P.intVars then (⌈x₀ j⌉ : ℝ) else P.u j
lemma rensUpper_def (x₀ : n → ℝ) (j : n) :
    P.rensUpper x₀ j = if j ∈ P.intVars then (⌈x₀ j⌉ : ℝ) else P.u j := rfl
@[simp, grind =] lemma rensUpper_apply (x₀ : n → ℝ) (j : n) :
    P.rensUpper x₀ j = if j ∈ P.intVars then (⌈x₀ j⌉ : ℝ) else P.u j := rfl

/-- On an integer variable `j ∈ P.intVars`, `P.rensUpper x₀ j = ⌈x₀ j⌉`. -/
theorem rensUpper_of_mem (x₀ : n → ℝ) {j : n} (hj : j ∈ P.intVars) :
    P.rensUpper x₀ j = (⌈x₀ j⌉ : ℝ) := by simp [rensUpper_apply, hj]

/-- On a continuous variable `j ∉ P.intVars`, `P.rensUpper x₀ j = P.u j`. -/
theorem rensUpper_of_notMem (x₀ : n → ℝ) {j : n} (hj : j ∉ P.intVars) :
    P.rensUpper x₀ j = P.u j := by simp [rensUpper_apply, hj]

/-- The RENS sub-MILP around a reference point `x₀`, obtained by restricting variable bounds of `P`
to `[P.rensLower x₀, P.rensUpper x₀]`. -/
noncomputable def rensSubMILP (x₀ : n → ℝ) : MILPInstance m n :=
  P.restrictBounds (P.rensLower x₀) (P.rensUpper x₀)
lemma rensSubMILP_def (x₀ : n → ℝ) :
    P.rensSubMILP x₀ = P.restrictBounds (P.rensLower x₀) (P.rensUpper x₀) := rfl
@[simp, grind =] lemma rensSubMILP_A (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).A = P.A := by rw [rensSubMILP_def, restrictBounds_A]
@[simp, grind =] lemma rensSubMILP_b (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).b = P.b := by rw [rensSubMILP_def, restrictBounds_b]
@[simp, grind =] lemma rensSubMILP_c (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).c = P.c := by rw [rensSubMILP_def, restrictBounds_c]
@[simp, grind =] lemma rensSubMILP_l (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).l = fun j ↦ max (P.l j) (P.rensLower x₀ j) := by
  rw [rensSubMILP_def, restrictBounds_l]
@[simp, grind =] lemma rensSubMILP_u (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).u = fun j ↦ min (P.u j) (P.rensUpper x₀ j) := by
  rw [rensSubMILP_def, restrictBounds_u]
@[simp, grind =] lemma rensSubMILP_intVars (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).intVars = P.intVars := by rw [rensSubMILP_def, restrictBounds_intVars]
lemma rensSubMILP_obj [Fintype n] (x₀ x : n → ℝ) :
    (P.rensSubMILP x₀).obj x = P.obj x := by rw [obj_apply, obj_apply, rensSubMILP_c]

end RENSSubMILP

section RENSFeasibility

variable {m n : Type*} [Fintype n]

/-- RENS sub-MILP feasibility around `x₀`: `x` is MILP-feasible for `P` and satisfies
`(⌊x₀ j⌋ : ℝ) ≤ x j ≤ (⌈x₀ j⌉ : ℝ)` for every integer variable `j ∈ P.intVars`. -/
def IsRENSFeasible (P : MILPInstance m n) (x₀ x : n → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ j ∈ P.intVars, (⌊x₀ j⌋ : ℝ) ≤ x j ∧ x j ≤ (⌈x₀ j⌉ : ℝ)
lemma isRENSFeasible_def (P : MILPInstance m n) (x₀ x : n → ℝ) :
    P.IsRENSFeasible x₀ x =
      (P.IsFeasible x ∧ ∀ j ∈ P.intVars, (⌊x₀ j⌋ : ℝ) ≤ x j ∧ x j ≤ (⌈x₀ j⌉ : ℝ)) := rfl
@[simp, grind =] lemma isRENSFeasible_iff {P : MILPInstance m n} {x₀ x : n → ℝ} :
    P.IsRENSFeasible x₀ x ↔
      P.IsFeasible x ∧ ∀ j ∈ P.intVars, (⌊x₀ j⌋ : ℝ) ≤ x j ∧ x j ≤ (⌈x₀ j⌉ : ℝ) := Iff.rfl

/-- Every RENS-feasible vector is MILP-feasible for `P`. -/
theorem IsRENSFeasible.isFeasible {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) : P.IsFeasible x := hx.1

/-- Every RENS-feasible vector is LP-feasible for `P`. -/
theorem IsRENSFeasible.isLPFeasible {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) : P.IsLPFeasible x := hx.1.isLPFeasible

/-- A RENS-feasible vector satisfies the floor lower bound on every integer variable. -/
theorem IsRENSFeasible.floor_le {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) {j : n} (hj : j ∈ P.intVars) : (⌊x₀ j⌋ : ℝ) ≤ x j :=
  (hx.2 j hj).1

/-- A RENS-feasible vector satisfies the ceiling upper bound on every integer variable. -/
theorem IsRENSFeasible.le_ceil {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) {j : n} (hj : j ∈ P.intVars) : x j ≤ (⌈x₀ j⌉ : ℝ) :=
  (hx.2 j hj).2

/-- The RENS neighborhood feasible set `{x | P.IsRENSFeasible x₀ x}`. -/
def rensFeasibleSet (P : MILPInstance m n) (x₀ : n → ℝ) : Set (n → ℝ) :=
  {x | P.IsRENSFeasible x₀ x}
lemma rensFeasibleSet_def (P : MILPInstance m n) (x₀ : n → ℝ) :
    P.rensFeasibleSet x₀ = {x | P.IsRENSFeasible x₀ x} := rfl
@[simp, grind =] lemma mem_rensFeasibleSet_iff {P : MILPInstance m n} {x₀ x : n → ℝ} :
    x ∈ P.rensFeasibleSet x₀ ↔ P.IsRENSFeasible x₀ x := Iff.rfl

/-- The RENS feasible set is contained in the MILP feasible set `P.feasibleSet`. -/
theorem rensFeasibleSet_subset_feasibleSet (P : MILPInstance m n) (x₀ : n → ℝ) :
    P.rensFeasibleSet x₀ ⊆ P.feasibleSet :=
  fun _ hx ↦ mem_feasibleSet_iff.mpr hx.isFeasible

/-- The RENS feasible set is contained in the LP relaxation feasible set `P.lpFeasibleSet`. -/
theorem rensFeasibleSet_subset_lpFeasibleSet (P : MILPInstance m n) (x₀ : n → ℝ) :
    P.rensFeasibleSet x₀ ⊆ P.lpFeasibleSet :=
  (P.rensFeasibleSet_subset_feasibleSet x₀).trans P.feasibleSet_subset_lpFeasibleSet

/-- Characterizes `(P.restrictBounds l' u').feasibleSet` when `l'` and `u'` agree with `P.l` and
`P.u` outside `P.intVars` and equal `low` and `up` on `P.intVars`. -/
theorem feasibleSet_restrictBounds_intVars_eq (P : MILPInstance m n) (l' u' low up : n → ℝ)
    (hlIn : ∀ j ∈ P.intVars, l' j = low j) (hlOut : ∀ j ∉ P.intVars, l' j = P.l j)
    (huIn : ∀ j ∈ P.intVars, u' j = up j) (huOut : ∀ j ∉ P.intVars, u' j = P.u j) :
    (P.restrictBounds l' u').feasibleSet =
      {x | P.IsFeasible x ∧ ∀ j ∈ P.intVars, low j ≤ x j ∧ x j ≤ up j} := by
  ext x
  simp only [feasibleSet_restrictBounds_eq, Set.mem_inter_iff, mem_feasibleSet_iff,
    Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨hx, hL, hU⟩
    exact ⟨hx, fun j hj ↦ ⟨(hlIn j hj).symm ▸ hL j, (huIn j hj).symm ▸ hU j⟩⟩
  · rintro ⟨hx, hB⟩
    refine ⟨hx, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j ∈ P.intVars
      · rw [hlIn j hj]; exact (hB j hj).1
      · rw [hlOut j hj]; exact hx.isLPFeasible.lower_le j
    · by_cases hj : j ∈ P.intVars
      · rw [huIn j hj]; exact (hB j hj).2
      · rw [huOut j hj]; exact hx.isLPFeasible.le_upper j

/-- The feasible set of the sub-MILP `P.rensSubMILP x₀` equals `P.rensFeasibleSet x₀`. -/
theorem rensSubMILP_feasibleSet_eq (P : MILPInstance m n) [DecidableEq n] (x₀ : n → ℝ) :
    (P.rensSubMILP x₀).feasibleSet = P.rensFeasibleSet x₀ := by
  rw [rensSubMILP_def, rensFeasibleSet_def]
  exact feasibleSet_restrictBounds_intVars_eq P _ _ _ _
    (fun _ hj ↦ P.rensLower_of_mem x₀ hj) (fun _ hj ↦ P.rensLower_of_notMem x₀ hj)
    (fun _ hj ↦ P.rensUpper_of_mem x₀ hj) (fun _ hj ↦ P.rensUpper_of_notMem x₀ hj)

/-- RENS sub-MILP optimality around `x₀`: `x` is RENS-feasible and minimizes `P.obj` over
`P.rensFeasibleSet x₀`. -/
def IsRENSOptimal (P : MILPInstance m n) (x₀ x : n → ℝ) : Prop :=
  P.IsRENSFeasible x₀ x ∧ IsMinOn P.obj (P.rensFeasibleSet x₀) x
lemma isRENSOptimal_def (P : MILPInstance m n) (x₀ x : n → ℝ) :
    P.IsRENSOptimal x₀ x = (P.IsRENSFeasible x₀ x ∧ IsMinOn P.obj (P.rensFeasibleSet x₀) x) := rfl
@[simp, grind =] lemma isRENSOptimal_iff {P : MILPInstance m n} {x₀ x : n → ℝ} :
    P.IsRENSOptimal x₀ x ↔ P.IsRENSFeasible x₀ x ∧ IsMinOn P.obj (P.rensFeasibleSet x₀) x :=
  Iff.rfl

/-- A RENS-optimal solution is RENS-feasible. -/
theorem IsRENSOptimal.isRENSFeasible {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSOptimal x₀ x) : P.IsRENSFeasible x₀ x := hx.1

/-- A RENS-optimal solution is MILP-feasible. -/
theorem IsRENSOptimal.isFeasible {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSOptimal x₀ x) : P.IsFeasible x := hx.1.isFeasible

/-- A RENS-optimal solution minimizes `P.obj` on `P.rensFeasibleSet x₀`. -/
theorem IsRENSOptimal.isMinOn {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSOptimal x₀ x) : IsMinOn P.obj (P.rensFeasibleSet x₀) x := hx.2

/-- A RENS-optimal solution has objective at most that of any RENS-feasible point. -/
theorem IsRENSOptimal.obj_le {P : MILPInstance m n} {x₀ x y : n → ℝ}
    (hx : P.IsRENSOptimal x₀ x) (hy : P.IsRENSFeasible x₀ y) : P.obj x ≤ P.obj y :=
  hx.2 (mem_rensFeasibleSet_iff.mpr hy)

/-- Any RENS-feasible solution has objective at least that of an LP-optimal reference `x₀`. -/
theorem rens_optimal_obj_ge_lp_obj {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hLP : P.IsLPOptimal x₀) (hRENS : P.IsRENSFeasible x₀ x) : P.obj x₀ ≤ P.obj x :=
  lp_obj_le_milp_obj hLP hRENS.isFeasible

/-- Optimality for the sub-MILP `P.rensSubMILP x₀` is equivalent to `P.IsRENSOptimal x₀ x`. -/
theorem rensSubMILP_isOptimal_iff {P : MILPInstance m n} [DecidableEq n] {x₀ x : n → ℝ} :
    (P.rensSubMILP x₀).IsOptimal x ↔ P.IsRENSOptimal x₀ x := by
  have hobj : (P.rensSubMILP x₀).obj = P.obj := funext fun y ↦ P.rensSubMILP_obj x₀ y
  rw [isOptimal_iff, isRENSOptimal_iff, ← mem_feasibleSet_iff, rensSubMILP_feasibleSet_eq,
    mem_rensFeasibleSet_iff, hobj]

end RENSFeasibility

end MILPInstance

/-! ### Coordinate integrality, fixing, and pure-binary recovery -/

section IntegralityAndFractionality

/-- Coordinate `j` of `x : n → ℝ` is integral if `x j` is the cast of some integer. -/
def IsIntegralAt {n : Type*} (x : n → ℝ) (j : n) : Prop :=
  ∃ z : ℤ, (z : ℝ) = x j
lemma isIntegralAt_def {n : Type*} (x : n → ℝ) (j : n) :
    IsIntegralAt x j = (∃ z : ℤ, (z : ℝ) = x j) := rfl
@[simp, grind =] lemma isIntegralAt_iff {n : Type*} {x : n → ℝ} {j : n} :
    IsIntegralAt x j ↔ ∃ z : ℤ, (z : ℝ) = x j := Iff.rfl

/-- Coordinate `j` of `x` is integral if and only if its floor equals its ceiling. -/
theorem isIntegralAt_iff_floor_eq_ceil {n : Type*} {x : n → ℝ} {j : n} :
    IsIntegralAt x j ↔ ⌊x j⌋ = ⌈x j⌉ := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Int.floor_intCast, Int.ceil_intCast]
  · intro h
    exact ⟨⌊x j⌋, le_antisymm (Int.floor_le (x j))
      ((Int.le_ceil (x j)).trans (by exact_mod_cast h.symm.le))⟩

/-- Coordinate `j` of `x` is integral if and only if `(⌊x j⌋ : ℝ) = x j`. -/
theorem isIntegralAt_iff_floor_eq {n : Type*} {x : n → ℝ} {j : n} :
    IsIntegralAt x j ↔ (⌊x j⌋ : ℝ) = x j :=
  ⟨fun ⟨z, hz⟩ ↦ by rw [← hz, Int.floor_intCast], fun h ↦ ⟨⌊x j⌋, h⟩⟩

/-- Coordinate `j` of `x` is integral if and only if `(⌈x j⌉ : ℝ) = x j`. -/
theorem isIntegralAt_iff_ceil_eq {n : Type*} {x : n → ℝ} {j : n} :
    IsIntegralAt x j ↔ (⌈x j⌉ : ℝ) = x j :=
  ⟨fun ⟨z, hz⟩ ↦ by rw [← hz, Int.ceil_intCast], fun h ↦ ⟨⌈x j⌉, h⟩⟩

/-- Coordinate `j` of `x` is fractional (not integral) if and only if `⌈x j⌉ = ⌊x j⌋ + 1`. -/
theorem not_isIntegralAt_iff_ceil_eq_floor_add_one {n : Type*} {x : n → ℝ} {j : n} :
    ¬ IsIntegralAt x j ↔ ⌈x j⌉ = ⌊x j⌋ + 1 := by
  constructor
  · intro hfrac
    have hflLt : (⌊x j⌋ : ℝ) < x j :=
      lt_of_le_of_ne (Int.floor_le (x j)) fun heq ↦ hfrac (isIntegralAt_iff_floor_eq.mpr heq)
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, (Int.lt_floor_add_one (x j)).le⟩
  · intro hceil hint
    have hflEq : ⌊x j⌋ = ⌈x j⌉ := isIntegralAt_iff_floor_eq_ceil.mp hint
    omega

/-- A vector `x : n → ℝ` is fully fractional on `I : Finset n` if none of its coordinates in `I`
is integral. -/
def IsFullyFractionalOn {n : Type*} (I : Finset n) (x : n → ℝ) : Prop :=
  ∀ j ∈ I, ¬ IsIntegralAt x j
lemma isFullyFractionalOn_def {n : Type*} (I : Finset n) (x : n → ℝ) :
    IsFullyFractionalOn I x = (∀ j ∈ I, ¬ IsIntegralAt x j) := rfl
@[simp, grind =] lemma isFullyFractionalOn_iff {n : Type*} {I : Finset n} {x : n → ℝ} :
    IsFullyFractionalOn I x ↔ ∀ j ∈ I, ¬ IsIntegralAt x j := Iff.rfl

end IntegralityAndFractionality

namespace MILPInstance

section RENSProperties

variable {m n : Type*} [Fintype n]

/-- Any integer variable `j ∈ P.intVars` taking an integral value in `x₀` is fixed to `x₀ j` in
every RENS-feasible solution `x`. -/
theorem rens_eq_of_isIntegralAt {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) {j : n} (hj : j ∈ P.intVars) (hint : IsIntegralAt x₀ j) :
    x j = x₀ j := by
  have hfl : (⌊x₀ j⌋ : ℝ) = x₀ j := isIntegralAt_iff_floor_eq.mp hint
  have hce : (⌈x₀ j⌉ : ℝ) = x₀ j := isIntegralAt_iff_ceil_eq.mp hint
  exact le_antisymm (hce ▸ hx.le_ceil hj) (hfl ▸ hx.floor_le hj)

/-- When `x₀` is LP-feasible and integral at `j ∈ P.intVars`, the RENS lower bound of
`P.rensSubMILP x₀` at `j` equals `x₀ j`. -/
theorem rensSubMILP_l_eq_of_isIntegralAt {P : MILPInstance m n} [DecidableEq n] {x₀ : n → ℝ}
    (hx₀ : P.IsLPFeasible x₀) {j : n} (hj : j ∈ P.intVars) (hint : IsIntegralAt x₀ j) :
    (P.rensSubMILP x₀).l j = x₀ j := by
  simp only [rensSubMILP_l, P.rensLower_of_mem x₀ hj, isIntegralAt_iff_floor_eq.mp hint]
  exact max_eq_right (hx₀.lower_le j)

/-- When `x₀` is LP-feasible and integral at `j ∈ P.intVars`, the RENS upper bound of
`P.rensSubMILP x₀` at `j` equals `x₀ j`. -/
theorem rensSubMILP_u_eq_of_isIntegralAt {P : MILPInstance m n} [DecidableEq n] {x₀ : n → ℝ}
    (hx₀ : P.IsLPFeasible x₀) {j : n} (hj : j ∈ P.intVars) (hint : IsIntegralAt x₀ j) :
    (P.rensSubMILP x₀).u j = x₀ j := by
  simp only [rensSubMILP_u, P.rensUpper_of_mem x₀ hj, isIntegralAt_iff_ceil_eq.mp hint]
  exact min_eq_right (hx₀.le_upper j)

/-- If an integer variable `j ∈ P.intVars` is fractional in `x₀`, then `⌈x₀ j⌉ = ⌊x₀ j⌋ + 1` and
every RENS-feasible `x` takes one of the two consecutive integer values `⌊x₀ j⌋` or `⌈x₀ j⌉` at
coordinate `j`. -/
theorem rens_mem_pair_of_not_isIntegralAt {P : MILPInstance m n} {x₀ x : n → ℝ}
    (hx : P.IsRENSFeasible x₀ x) {j : n} (hj : j ∈ P.intVars) (hfrac : ¬ IsIntegralAt x₀ j) :
    ⌈x₀ j⌉ = ⌊x₀ j⌋ + 1 ∧ (x j = (⌊x₀ j⌋ : ℝ) ∨ x j = (⌈x₀ j⌉ : ℝ)) := by
  have hceil : ⌈x₀ j⌉ = ⌊x₀ j⌋ + 1 := not_isIntegralAt_iff_ceil_eq_floor_add_one.mp hfrac
  refine ⟨hceil, ?_⟩
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hx.isFeasible.mem_mixedIntPoints j hj
  have hlow : ⌊x₀ j⌋ ≤ z := by exact_mod_cast hz.symm ▸ hx.floor_le hj
  have hup : z ≤ ⌊x₀ j⌋ + 1 := by
    have hupInt : z ≤ ⌈x₀ j⌉ := by exact_mod_cast hz.symm ▸ hx.le_ceil hj
    omega
  rcases (by omega : z = ⌊x₀ j⌋ ∨ z = ⌊x₀ j⌋ + 1) with rfl | hsucc
  · exact Or.inl hz.symm
  · exact Or.inr (by rw [← hz, hsucc, hceil])

/-- For an LP-feasible point `x₀` of a pure-binary MILP `P`, `x₀` is fully fractional on
`P.intVars` if and only if every coordinate lies strictly inside `(0, 1)`. -/
theorem isPureBinary_isFullyFractionalOn_iff_mem_Ioo {P : MILPInstance m n} (hbin : P.IsPureBinary)
    {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀) :
    IsFullyFractionalOn P.intVars x₀ ↔ ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [isFullyFractionalOn_iff, hbin.intVars_eq]
  constructor
  · intro hfrac j
    have h0 : 0 ≤ x₀ j := by simpa [hbin.l_eq] using hx₀.lower_le j
    have h1 : x₀ j ≤ 1 := by simpa [hbin.u_eq] using hx₀.le_upper j
    have hne0 : x₀ j ≠ 0 := fun h0eq ↦ hfrac j (Finset.mem_univ j) ⟨0, by simp [h0eq]⟩
    have hne1 : x₀ j ≠ 1 := fun h1eq ↦ hfrac j (Finset.mem_univ j) ⟨1, by simp [h1eq]⟩
    exact ⟨lt_of_le_of_ne h0 hne0.symm, lt_of_le_of_ne h1 hne1⟩
  · intro hIoo j _ ⟨z, hz⟩
    have hlt0 : (0 : ℤ) < z := by exact_mod_cast hz.symm ▸ (hIoo j).1
    have hlt1 : z < 1 := by exact_mod_cast hz.symm ▸ (hIoo j).2
    omega

/-- In a pure-binary MILP, the RENS neighborhood around a fully fractional LP-feasible point `x₀`
recovers the entire original MILP feasible set. -/
theorem rensFeasibleSet_eq_feasibleSet_of_isPureBinary {P : MILPInstance m n}
    (hbin : P.IsPureBinary) {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀)
    (hfrac : IsFullyFractionalOn P.intVars x₀) :
    P.rensFeasibleSet x₀ = P.feasibleSet := by
  have hIoo := (isPureBinary_isFullyFractionalOn_iff_mem_Ioo hbin hx₀).mp hfrac
  refine Set.Subset.antisymm (P.rensFeasibleSet_subset_feasibleSet x₀) fun x hx ↦ ?_
  have hxFeas : P.IsFeasible x := mem_feasibleSet_iff.mp hx
  refine mem_rensFeasibleSet_iff.mpr ⟨hxFeas, fun j _ ↦ ?_⟩
  have hjIoo := hIoo j
  have hfl : ⌊x₀ j⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hjIoo.1.le, hjIoo.2⟩
  have hce : ⌈x₀ j⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num; exact hjIoo.1, by push_cast; exact hjIoo.2.le⟩
  rw [hfl, hce]
  have h0 : 0 ≤ x j := by simpa [hbin.l_eq] using hxFeas.isLPFeasible.lower_le j
  have h1 : x j ≤ 1 := by simpa [hbin.u_eq] using hxFeas.isLPFeasible.le_upper j
  simpa using And.intro h0 h1

/-- In a pure-binary MILP, the RENS sub-MILP `P.rensSubMILP x₀` around a fully fractional
LP-feasible point `x₀` equals the original MILP `P`. -/
theorem rensSubMILP_eq_of_isPureBinary {P : MILPInstance m n} [DecidableEq n]
    (hbin : P.IsPureBinary) {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀)
    (hfrac : IsFullyFractionalOn P.intVars x₀) :
    P.rensSubMILP x₀ = P := by
  have hIoo := (isPureBinary_isFullyFractionalOn_iff_mem_Ioo hbin hx₀).mp hfrac
  ext i j
  · rw [rensSubMILP_A]
  · rw [rensSubMILP_b]
  · rw [rensSubMILP_c]
  · simp only [rensSubMILP_l, P.rensLower_of_mem x₀ (hbin.intVars_eq ▸ Finset.mem_univ _)]
    have hfl : ⌊x₀ i⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hIoo i).1.le, (hIoo i).2⟩
    rw [hfl]
    simp [hbin.l_eq]
  · simp only [rensSubMILP_u, P.rensUpper_of_mem x₀ (hbin.intVars_eq ▸ Finset.mem_univ _)]
    have hce : ⌈x₀ i⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num; exact (hIoo i).1, by push_cast; exact (hIoo i).2.le⟩
    rw [hce]
    simp [hbin.u_eq]
  · rw [rensSubMILP_intVars]

/-- In a pure-binary MILP, RENS optimality around a fully fractional LP-feasible point `x₀` is
equivalent to global MILP optimality. -/
theorem isRENSOptimal_iff_isOptimal_of_isPureBinary {P : MILPInstance m n}
    (hbin : P.IsPureBinary) {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀)
    (hfrac : IsFullyFractionalOn P.intVars x₀) {x : n → ℝ} :
    P.IsRENSOptimal x₀ x ↔ P.IsOptimal x := by
  rw [isRENSOptimal_iff, isOptimal_iff, ← mem_rensFeasibleSet_iff, ← mem_feasibleSet_iff,
    rensFeasibleSet_eq_feasibleSet_of_isPureBinary hbin hx₀ hfrac]

/-- Whenever `x₀` is integral at `j ∈ P.intVars` and some MILP-feasible point `y` differs from
`x₀` at coordinate `j`, the RENS feasible set around `x₀` is a strict subset of `P.feasibleSet`. -/
theorem rensFeasibleSet_ssubset_of_exists_ne_of_isIntegralAt {P : MILPInstance m n}
    {x₀ y : n → ℝ} {j : n} (hj : j ∈ P.intVars) (hint : IsIntegralAt x₀ j)
    (hy : y ∈ P.feasibleSet) (hne : y j ≠ x₀ j) :
    P.rensFeasibleSet x₀ ⊂ P.feasibleSet :=
  ⟨P.rensFeasibleSet_subset_feasibleSet x₀, fun hsub ↦
    hne (rens_eq_of_isIntegralAt (mem_rensFeasibleSet_iff.mp (hsub hy)) hj hint)⟩

end RENSProperties

end MILPInstance

section RENSExamples

/-- When the LP optimum of `pureBinaryExample` is not fully fractional, RENS strictly shrinks the
feasible set: at the LP optimum `(1, 1/2, 0)`, the feasible binary solution `(0, 1, 1)` is
excluded because coordinate `0` is fixed to `1`. -/
theorem exists_rensFeasibleSet_ssubset_of_isPureBinary_not_fullyFractional :
    ∃ x₀ : Fin 3 → ℝ, pureBinaryExample.IsPureBinary ∧ pureBinaryExample.IsLPOptimal x₀ ∧
      ¬ IsFullyFractionalOn pureBinaryExample.intVars x₀ ∧
      pureBinaryExample.rensFeasibleSet x₀ ⊂ pureBinaryExample.feasibleSet := by
  obtain ⟨hPure, _, hLPOpt, _, hIPOpt, _⟩ := pureBinaryExample_nondegenerate
  let xLP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 0
  let xIP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  let y : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1
  have h0Mem : (0 : Fin 3) ∈ pureBinaryExample.intVars := hPure.intVars_eq ▸ Finset.mem_univ 0
  have hint0 : IsIntegralAt xLP 0 := ⟨1, by simp [xLP]⟩
  have hNotFrac : ¬ IsFullyFractionalOn pureBinaryExample.intVars xLP :=
    fun h ↦ h 0 h0Mem hint0
  have hyLP : pureBinaryExample.IsLPFeasible y := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hA02 : pureBinaryExample.A i 0 = pureBinaryExample.A i 2 := rfl
      have hMulEq : (pureBinaryExample.A *ᵥ y) i = (pureBinaryExample.A *ᵥ xIP) i := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, y, xIP]
        rw [hA02]
        ring
      rw [hMulEq]
      exact hIPOpt.isLPFeasible.b_le_mulVec i
    · rw [hPure.l_eq]; fin_cases j <;> simp [y]
    · rw [hPure.u_eq]; fin_cases j <;> simp [y]
  have hyInt : y ∈ mixedIntPoints (pureBinaryExample.intVars : Set (Fin 3)) := by
    intro j _
    fin_cases j
    · exact ⟨0, by simp [y]⟩
    · exact ⟨1, by simp [y]⟩
    · exact ⟨1, by simp [y]⟩
  exact ⟨xLP, hPure, hLPOpt, hNotFrac,
    MILPInstance.rensFeasibleSet_ssubset_of_exists_ne_of_isIntegralAt h0Mem hint0
      (MILPInstance.mem_feasibleSet_iff.mpr ⟨hyLP, hyInt⟩) (by simp [y, xLP])⟩

/-- A feasible pure-integer `Fin 2` MILP instance whose unique LP relaxation optimum `(1/2, 0)`
causes RENS to produce an empty (infeasible) sub-MILP:
minimize `x₁` subject to `2 x₀ + 2 x₁ ≥ 1`, `-2 x₀ + 2 x₁ ≥ -1`, `0 ≤ x₀, x₁ ≤ 2`,
`x₀, x₁ ∈ ℤ`. -/
def rensInfeasibleExample : MILPInstance (Fin 2) (Fin 2) where
  A := Matrix.of fun i j ↦ if i = 0 then 2 else if j = 0 then -2 else 2
  b := fun i ↦ if i = 0 then 1 else -1
  c := fun j ↦ if j = 0 then 0 else 1
  l := 0
  u := fun _ ↦ 2
  intVars := Finset.univ

/-- Integer variable set of `rensInfeasibleExample`. -/
@[simp, grind =]
lemma rensInfeasibleExample_intVars : rensInfeasibleExample.intVars = Finset.univ :=
  rfl

private lemma rensInfeasibleExample_A_mulVec_zero (x : Fin 2 → ℝ) :
    (rensInfeasibleExample.A *ᵥ x) 0 = 2 * x 0 + 2 * x 1 := by
  simp only [rensInfeasibleExample, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

private lemma rensInfeasibleExample_A_mulVec_one (x : Fin 2 → ℝ) :
    (rensInfeasibleExample.A *ᵥ x) 1 = -2 * x 0 + 2 * x 1 := by
  simp only [rensInfeasibleExample, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

/-- Objective evaluation for `rensInfeasibleExample`. -/
lemma rensInfeasibleExample_obj (x : Fin 2 → ℝ) :
    rensInfeasibleExample.obj x = x 1 := by
  simp only [rensInfeasibleExample, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Characterization of LP feasibility for `rensInfeasibleExample`. -/
lemma rensInfeasibleExample_isLPFeasible_iff (x : Fin 2 → ℝ) :
    rensInfeasibleExample.IsLPFeasible x ↔
      (1 ≤ 2 * x 0 + 2 * x 1 ∧ -1 ≤ -2 * x 0 + 2 * x 1) ∧
        (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 2) := by
  rw [MILPInstance.isLPFeasible_iff, Pi.le_def, Pi.le_def, Pi.le_def, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, rensInfeasibleExample_A_mulVec_zero,
    rensInfeasibleExample_A_mulVec_one]
  dsimp [rensInfeasibleExample]
  norm_num
  tauto

/-- `rensInfeasibleExample` is MILP-feasible and admits a unique LP relaxation optimum
`xLP = (1/2, 0)`, yet its RENS neighborhood around `xLP` is empty (`rensFeasibleSet xLP = ∅`). -/
theorem rensInfeasibleExample_witness :
    let xLP : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0
    rensInfeasibleExample.feasibleSet.Nonempty ∧
      rensInfeasibleExample.IsLPOptimal xLP ∧
      (∀ y, rensInfeasibleExample.IsLPOptimal y → y = xLP) ∧
      rensInfeasibleExample.rensFeasibleSet xLP = ∅ := by
  let xLP : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0
  let xIP : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  have hIPFeas : rensInfeasibleExample.IsFeasible xIP := by
    refine ⟨(rensInfeasibleExample_isLPFeasible_iff xIP).mpr (by dsimp [xIP]; norm_num),
      fun j _ ↦ ?_⟩
    fin_cases j <;> [exact ⟨0, by simp [xIP]⟩; exact ⟨1, by simp [xIP]⟩]
  have hLPFeas : rensInfeasibleExample.IsLPFeasible xLP :=
    (rensInfeasibleExample_isLPFeasible_iff xLP).mpr (by dsimp [xLP]; norm_num)
  have hLPOpt : rensInfeasibleExample.IsLPOptimal xLP := by
    refine ⟨hLPFeas, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hy1 : 0 ≤ y 1 := (MILPInstance.mem_lpFeasibleSet_iff.mp hy).lower_le 1
    rw [rensInfeasibleExample_obj, rensInfeasibleExample_obj]
    dsimp [xLP]
    linarith
  have hUnique : ∀ y, rensInfeasibleExample.IsLPOptimal y → y = xLP := by
    intro y hyOpt
    have hyLP := (rensInfeasibleExample_isLPFeasible_iff y).mp hyOpt.isLPFeasible
    have hyObj : rensInfeasibleExample.obj y ≤ rensInfeasibleExample.obj xLP :=
      hyOpt.obj_le hLPFeas
    rw [rensInfeasibleExample_obj, rensInfeasibleExample_obj] at hyObj
    dsimp [xLP] at hyObj
    have hy1Eq : y 1 = 0 := by linarith [hyLP.2.2.1]
    have hy0Eq : y 0 = 1 / 2 := by linarith [hyLP.1.1, hyLP.1.2]
    ext j
    fin_cases j
    · simpa [xLP] using hy0Eq
    · simpa [xLP] using hy1Eq
  have hEmpty : rensInfeasibleExample.rensFeasibleSet xLP = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxR := MILPInstance.mem_rensFeasibleSet_iff.mp hx
    have hx1 : x 1 = 0 := by
      have h := MILPInstance.rens_eq_of_isIntegralAt hxR (j := 1)
        (by simp [rensInfeasibleExample]) ⟨0, by simp [xLP]⟩
      simpa [xLP] using h
    have hx0Pair := (MILPInstance.rens_mem_pair_of_not_isIntegralAt hxR (j := 0)
      (by simp [rensInfeasibleExample]) fun ⟨z, hz⟩ ↦ by
        have hhalf : (z : ℝ) = 1 / 2 := by simpa [xLP] using hz
        have hmul : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        have hint : 2 * z = 1 := Int.cast_injective hmul
        omega).2
    have hfl : ⌊xLP 0⌋ = 0 := Int.floor_eq_zero_iff.mpr (by dsimp [xLP]; norm_num)
    have hce : ⌈xLP 0⌉ = 1 := Int.ceil_eq_iff.mpr (by dsimp [xLP]; norm_num)
    rw [hfl, hce] at hx0Pair
    have hxLP := (rensInfeasibleExample_isLPFeasible_iff x).mp hxR.isLPFeasible
    rcases hx0Pair with hx0 | hx0 <;> push_cast at hx0 <;> linarith [hxLP.1.1, hxLP.1.2]
  exact ⟨⟨xIP, MILPInstance.mem_feasibleSet_iff.mpr hIPFeas⟩, hLPOpt, hUnique, hEmpty⟩

end RENSExamples

end Papers.arxiv_2408_00718
