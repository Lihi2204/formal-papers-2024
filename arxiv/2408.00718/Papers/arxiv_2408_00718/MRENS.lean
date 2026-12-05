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

public import Papers.arxiv_2408_00718.RENS

/-!
# Multi-Reference MRENS Sub-MILP Neighborhood

Formalization of the Multi-Reference Relaxation Enforced Neighborhood Search (MRENS) sub-MILP
from Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner, *A Multi-Reference
Relaxation Enforced Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`, 2024-08-01,
Section 2.1), including reference extrema, spread-dependent integer interval bounds, unconditional
interval nonemptiness, preservation of feasible references, and feasibility recovery on
`rensInfeasibleExample`.

## Main declarations

- **Reference extrema and MRENS integer bounds**: `refMin`, `refMax`, `mrensIntLower`,
  `mrensIntUpper`, `mrensIntLower_le_mrensIntUpper`, `mrensIntLower_le_of_mem_Icc`,
  `le_mrensIntUpper_of_mem_Icc`.
- **MRENS sub-MILP**: `MILPInstance.mrensLower`, `MILPInstance.mrensUpper`,
  `MILPInstance.mrensSubMILP`, `MILPInstance.IsMRENSFeasible`, `MILPInstance.mrensFeasibleSet`,
  `MILPInstance.mrensSubMILP_feasibleSet_eq`, `MILPInstance.IsMRENSOptimal`,
  `MILPInstance.mem_mrensFeasibleSet_of_isFeasible_of_mem_Icc_ref`,
  `MILPInstance.mem_mrensFeasibleSet_of_ref_isFeasible`, `MILPInstance.mrens_optimal_obj_ge_lp_obj`,
  `rensInfeasibleExample_mrens_nonempty`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Section 2.1.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### Reference extrema and MRENS integer bounds -/

section ReferenceExtrema

variable {ι n : Type*} [Fintype ι] [Nonempty ι]

/-- Coordinatewise minimum `min_{i ∈ ι} refs i j` across a nonempty finite reference family. -/
def refMin (refs : ι → (n → ℝ)) (j : n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ refs i j
lemma refMin_def (refs : ι → (n → ℝ)) (j : n) :
    refMin refs j = Finset.univ.inf' Finset.univ_nonempty fun i ↦ refs i j := rfl

/-- Coordinatewise maximum `max_{i ∈ ι} refs i j` across a nonempty finite reference family. -/
def refMax (refs : ι → (n → ℝ)) (j : n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ refs i j
lemma refMax_def (refs : ι → (n → ℝ)) (j : n) :
    refMax refs j = Finset.univ.sup' Finset.univ_nonempty fun i ↦ refs i j := rfl

/-- `refMin refs j` is at most `refs i j` for every reference index `i`. -/
theorem refMin_le (refs : ι → (n → ℝ)) (i : ι) (j : n) : refMin refs j ≤ refs i j :=
  Finset.inf'_le (fun k ↦ refs k j) (Finset.mem_univ i)
/-- `refs i j` is at most `refMax refs j` for every reference index `i`. -/
theorem le_refMax (refs : ι → (n → ℝ)) (i : ι) (j : n) : refs i j ≤ refMax refs j :=
  Finset.le_sup' (fun k ↦ refs k j) (Finset.mem_univ i)
/-- `refMin refs j` is always at most `refMax refs j`. -/
theorem refMin_le_refMax (refs : ι → (n → ℝ)) (j : n) : refMin refs j ≤ refMax refs j :=
  let i₀ := Classical.arbitrary ι; (refMin_le refs i₀ j).trans (le_refMax refs i₀ j)
/-- Universal lower-bound property for `refMin`: `a ≤ refMin refs j` when `∀ i, a ≤ refs i j`. -/
theorem le_refMin {refs : ι → (n → ℝ)} {j : n} {a : ℝ} (h : ∀ i, a ≤ refs i j) :
    a ≤ refMin refs j := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ h i
/-- Universal upper-bound property for `refMax`: `refMax refs j ≤ b` when `∀ i, refs i j ≤ b`. -/
theorem refMax_le {refs : ι → (n → ℝ)} {j : n} {b : ℝ} (h : ∀ i, refs i j ≤ b) :
    refMax refs j ≤ b := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i
/-- Equivalence characterization of `a ≤ refMin refs j`. -/
theorem le_refMin_iff {refs : ι → (n → ℝ)} {j : n} {a : ℝ} :
    a ≤ refMin refs j ↔ ∀ i, a ≤ refs i j :=
  ⟨fun h i ↦ h.trans (refMin_le refs i j), le_refMin⟩
/-- Equivalence characterization of `refMax refs j ≤ b`. -/
theorem refMax_le_iff {refs : ι → (n → ℝ)} {j : n} {b : ℝ} :
    refMax refs j ≤ b ↔ ∀ i, refs i j ≤ b :=
  ⟨fun h i ↦ (le_refMax refs i j).trans h, refMax_le⟩
/-- If every reference coordinate `refs i j` is at most `b`, then `refMin refs j ≤ b`. -/
theorem refMin_le_of_forall_le {refs : ι → (n → ℝ)} {j : n} {b : ℝ} (h : ∀ i, refs i j ≤ b) :
    refMin refs j ≤ b := let i₀ := Classical.arbitrary ι; (refMin_le refs i₀ j).trans (h i₀)
/-- If `a` is at most every reference coordinate `refs i j`, then `a ≤ refMax refs j`. -/
theorem le_refMax_of_forall_le {refs : ι → (n → ℝ)} {j : n} {a : ℝ} (h : ∀ i, a ≤ refs i j) :
    a ≤ refMax refs j := let i₀ := Classical.arbitrary ι; (h i₀).trans (le_refMax refs i₀ j)
/-- The minimum across a constant reference family `fun _ ↦ x` equals `x j`. -/
@[simp] theorem refMin_eq_const (x : n → ℝ) (j : n) : refMin (fun _ : ι ↦ x) j = x j :=
  le_antisymm (refMin_le (fun _ : ι ↦ x) (Classical.arbitrary ι) j) (le_refMin fun _ ↦ le_rfl)
/-- The maximum across a constant reference family `fun _ ↦ x` equals `x j`. -/
@[simp] theorem refMax_eq_const (x : n → ℝ) (j : n) : refMax (fun _ : ι ↦ x) j = x j :=
  le_antisymm (refMax_le fun _ ↦ le_rfl) (le_refMax (fun _ : ι ↦ x) (Classical.arbitrary ι) j)
/-- Reindexing a reference family along `f : ι' → ι` can only raise `refMin`. -/
theorem refMin_comp_le {ι' : Type*} [Fintype ι'] [Nonempty ι'] (refs : ι → (n → ℝ))
    (f : ι' → ι) (j : n) : refMin refs j ≤ refMin (refs ∘ f) j :=
  le_refMin fun i' ↦ refMin_le refs (f i') j
/-- Reindexing a reference family along `f : ι' → ι` can only lower `refMax`. -/
theorem le_refMax_comp {ι' : Type*} [Fintype ι'] [Nonempty ι'] (refs : ι → (n → ℝ))
    (f : ι' → ι) (j : n) : refMax (refs ∘ f) j ≤ refMax refs j :=
  refMax_le fun i' ↦ le_refMax refs (f i') j

/-- MRENS integer lower bound at coordinate `j`: `⌈refMin refs j⌉` when the reference spread
`refMax refs j - refMin refs j ≥ 1`, and `⌊refMin refs j⌋` otherwise. -/
noncomputable def mrensIntLower (refs : ι → (n → ℝ)) (j : n) : ℤ :=
  if 1 ≤ refMax refs j - refMin refs j then ⌈refMin refs j⌉ else ⌊refMin refs j⌋
lemma mrensIntLower_def (refs : ι → (n → ℝ)) (j : n) :
    mrensIntLower refs j =
      if 1 ≤ refMax refs j - refMin refs j then ⌈refMin refs j⌉ else ⌊refMin refs j⌋ := rfl

/-- MRENS integer upper bound at coordinate `j`: `⌊refMax refs j⌋` when the reference spread
`refMax refs j - refMin refs j ≥ 1`, and `⌈refMax refs j⌉` otherwise. -/
noncomputable def mrensIntUpper (refs : ι → (n → ℝ)) (j : n) : ℤ :=
  if 1 ≤ refMax refs j - refMin refs j then ⌊refMax refs j⌋ else ⌈refMax refs j⌉
lemma mrensIntUpper_def (refs : ι → (n → ℝ)) (j : n) :
    mrensIntUpper refs j =
      if 1 ≤ refMax refs j - refMin refs j then ⌊refMax refs j⌋ else ⌈refMax refs j⌉ := rfl

/-- When `1 ≤ refMax refs j - refMin refs j`, `mrensIntLower refs j = ⌈refMin refs j⌉`. -/
theorem mrensIntLower_of_spread_ge_one {refs : ι → (n → ℝ)} {j : n}
    (h : 1 ≤ refMax refs j - refMin refs j) :
    mrensIntLower refs j = ⌈refMin refs j⌉ := by simp [mrensIntLower_def, h]
/-- When `1 ≤ refMax refs j - refMin refs j`, `mrensIntUpper refs j = ⌊refMax refs j⌋`. -/
theorem mrensIntUpper_of_spread_ge_one {refs : ι → (n → ℝ)} {j : n}
    (h : 1 ≤ refMax refs j - refMin refs j) :
    mrensIntUpper refs j = ⌊refMax refs j⌋ := by simp [mrensIntUpper_def, h]
/-- When `refMax refs j - refMin refs j < 1`, `mrensIntLower refs j = ⌊refMin refs j⌋`. -/
theorem mrensIntLower_of_spread_lt_one {refs : ι → (n → ℝ)} {j : n}
    (h : refMax refs j - refMin refs j < 1) :
    mrensIntLower refs j = ⌊refMin refs j⌋ := by simp [mrensIntLower_def, not_le_of_gt h]
/-- When `refMax refs j - refMin refs j < 1`, `mrensIntUpper refs j = ⌈refMax refs j⌉`. -/
theorem mrensIntUpper_of_spread_lt_one {refs : ι → (n → ℝ)} {j : n}
    (h : refMax refs j - refMin refs j < 1) :
    mrensIntUpper refs j = ⌈refMax refs j⌉ := by simp [mrensIntUpper_def, not_le_of_gt h]

/-- The MRENS integer interval `[mrensIntLower refs j, mrensIntUpper refs j]` is always nonempty:
`mrensIntLower refs j ≤ mrensIntUpper refs j`. -/
theorem mrensIntLower_le_mrensIntUpper (refs : ι → (n → ℝ)) (j : n) :
    mrensIntLower refs j ≤ mrensIntUpper refs j := by
  rcases le_or_gt 1 (refMax refs j - refMin refs j) with hge | hlt
  · rw [mrensIntLower_of_spread_ge_one hge, mrensIntUpper_of_spread_ge_one hge]
    exact Int.le_floor.mpr ((Int.ceil_lt_add_one (refMin refs j)).le.trans (by linarith))
  · rw [mrensIntLower_of_spread_lt_one hlt, mrensIntUpper_of_spread_lt_one hlt]
    exact_mod_cast (Int.floor_le (refMin refs j)).trans
      ((refMin_le_refMax refs j).trans (Int.le_ceil (refMax refs j)))

/-- Every integer `z` in `[refMin refs j, refMax refs j]` satisfies `mrensIntLower refs j ≤ z`. -/
theorem mrensIntLower_le_of_mem_Icc {refs : ι → (n → ℝ)} {j : n} {z : ℤ}
    (hz : (z : ℝ) ∈ Set.Icc (refMin refs j) (refMax refs j)) :
    mrensIntLower refs j ≤ z := by
  rcases le_or_gt 1 (refMax refs j - refMin refs j) with hge | hlt
  · rw [mrensIntLower_of_spread_ge_one hge]; exact Int.ceil_le.mpr hz.1
  · rw [mrensIntLower_of_spread_lt_one hlt]
    exact_mod_cast (Int.floor_le (refMin refs j)).trans hz.1

/-- Every integer `z` in `[refMin refs j, refMax refs j]` satisfies `z ≤ mrensIntUpper refs j`. -/
theorem le_mrensIntUpper_of_mem_Icc {refs : ι → (n → ℝ)} {j : n} {z : ℤ}
    (hz : (z : ℝ) ∈ Set.Icc (refMin refs j) (refMax refs j)) :
    z ≤ mrensIntUpper refs j := by
  rcases le_or_gt 1 (refMax refs j - refMin refs j) with hge | hlt
  · rw [mrensIntUpper_of_spread_ge_one hge]; exact Int.le_floor.mpr hz.2
  · rw [mrensIntUpper_of_spread_lt_one hlt]
    exact_mod_cast hz.2.trans (Int.le_ceil (refMax refs j))

/-- Any integer value achieved at coordinate `j` by some reference point `refs i` satisfies
`mrensIntLower refs j ≤ z`. -/
theorem mrensIntLower_le_of_int {refs : ι → (n → ℝ)} {j : n} (i : ι) {z : ℤ}
    (hz : (z : ℝ) = refs i j) : mrensIntLower refs j ≤ z :=
  mrensIntLower_le_of_mem_Icc ⟨hz.symm ▸ refMin_le refs i j, hz.symm ▸ le_refMax refs i j⟩

/-- Any integer value achieved at coordinate `j` by some reference point `refs i` satisfies
`z ≤ mrensIntUpper refs j`. -/
theorem le_mrensIntUpper_of_int {refs : ι → (n → ℝ)} {j : n} (i : ι) {z : ℤ}
    (hz : (z : ℝ) = refs i j) : z ≤ mrensIntUpper refs j :=
  le_mrensIntUpper_of_mem_Icc ⟨hz.symm ▸ refMin_le refs i j, hz.symm ▸ le_refMax refs i j⟩

end ReferenceExtrema

/-! ### MRENS sub-MILP neighborhood -/

namespace MILPInstance

section MRENSSubMILP

variable {m n ι : Type*} (P : MILPInstance m n) [DecidableEq n] [Fintype ι] [Nonempty ι]

/-- Coordinatewise MRENS lower bound: `(mrensIntLower refs j : ℝ)` on `j ∈ P.intVars`, and
`P.l j` on continuous variables. -/
noncomputable def mrensLower (refs : ι → (n → ℝ)) (j : n) : ℝ :=
  if j ∈ P.intVars then (mrensIntLower refs j : ℝ) else P.l j
lemma mrensLower_def (refs : ι → (n → ℝ)) (j : n) :
    P.mrensLower refs j = if j ∈ P.intVars then (mrensIntLower refs j : ℝ) else P.l j := rfl
@[simp, grind =] lemma mrensLower_apply (refs : ι → (n → ℝ)) (j : n) :
    P.mrensLower refs j = if j ∈ P.intVars then (mrensIntLower refs j : ℝ) else P.l j := rfl

/-- On an integer variable `j ∈ P.intVars`, `P.mrensLower refs j = mrensIntLower refs j`. -/
theorem mrensLower_of_mem (refs : ι → (n → ℝ)) {j : n} (hj : j ∈ P.intVars) :
    P.mrensLower refs j = (mrensIntLower refs j : ℝ) := by simp [mrensLower_apply, hj]

/-- On a continuous variable `j ∉ P.intVars`, `P.mrensLower refs j = P.l j`. -/
theorem mrensLower_of_notMem (refs : ι → (n → ℝ)) {j : n} (hj : j ∉ P.intVars) :
    P.mrensLower refs j = P.l j := by simp [mrensLower_apply, hj]

/-- Coordinatewise MRENS upper bound: `(mrensIntUpper refs j : ℝ)` on `j ∈ P.intVars`, and
`P.u j` on continuous variables. -/
noncomputable def mrensUpper (refs : ι → (n → ℝ)) (j : n) : ℝ :=
  if j ∈ P.intVars then (mrensIntUpper refs j : ℝ) else P.u j
lemma mrensUpper_def (refs : ι → (n → ℝ)) (j : n) :
    P.mrensUpper refs j = if j ∈ P.intVars then (mrensIntUpper refs j : ℝ) else P.u j := rfl
@[simp, grind =] lemma mrensUpper_apply (refs : ι → (n → ℝ)) (j : n) :
    P.mrensUpper refs j = if j ∈ P.intVars then (mrensIntUpper refs j : ℝ) else P.u j := rfl

/-- On an integer variable `j ∈ P.intVars`, `P.mrensUpper refs j = mrensIntUpper refs j`. -/
theorem mrensUpper_of_mem (refs : ι → (n → ℝ)) {j : n} (hj : j ∈ P.intVars) :
    P.mrensUpper refs j = (mrensIntUpper refs j : ℝ) := by simp [mrensUpper_apply, hj]

/-- On a continuous variable `j ∉ P.intVars`, `P.mrensUpper refs j = P.u j`. -/
theorem mrensUpper_of_notMem (refs : ι → (n → ℝ)) {j : n} (hj : j ∉ P.intVars) :
    P.mrensUpper refs j = P.u j := by simp [mrensUpper_apply, hj]

/-- The MRENS sub-MILP induced by a nonempty finite reference family `refs`, obtained by
restricting variable bounds of `P` to `[P.mrensLower refs, P.mrensUpper refs]`. -/
noncomputable def mrensSubMILP (refs : ι → (n → ℝ)) : MILPInstance m n :=
  P.restrictBounds (P.mrensLower refs) (P.mrensUpper refs)
lemma mrensSubMILP_def (refs : ι → (n → ℝ)) :
    P.mrensSubMILP refs = P.restrictBounds (P.mrensLower refs) (P.mrensUpper refs) := rfl
@[simp, grind =] lemma mrensSubMILP_A (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).A = P.A := by rw [mrensSubMILP_def, restrictBounds_A]
@[simp, grind =] lemma mrensSubMILP_b (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).b = P.b := by rw [mrensSubMILP_def, restrictBounds_b]
@[simp, grind =] lemma mrensSubMILP_c (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).c = P.c := by rw [mrensSubMILP_def, restrictBounds_c]
@[simp, grind =] lemma mrensSubMILP_l (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).l = fun j ↦ max (P.l j) (P.mrensLower refs j) := by
  rw [mrensSubMILP_def, restrictBounds_l]
@[simp, grind =] lemma mrensSubMILP_u (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).u = fun j ↦ min (P.u j) (P.mrensUpper refs j) := by
  rw [mrensSubMILP_def, restrictBounds_u]
@[simp, grind =] lemma mrensSubMILP_intVars (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).intVars = P.intVars := by rw [mrensSubMILP_def, restrictBounds_intVars]
lemma mrensSubMILP_obj [Fintype n] (refs : ι → (n → ℝ)) (x : n → ℝ) :
    (P.mrensSubMILP refs).obj x = P.obj x := by rw [obj_apply, obj_apply, mrensSubMILP_c]

end MRENSSubMILP

section MRENSFeasibility

variable {m n ι : Type*} [Fintype n] [Fintype ι] [Nonempty ι]

/-- MRENS sub-MILP feasibility for reference family `refs`: `x` is MILP-feasible for `P` and
satisfies `(mrensIntLower refs j : ℝ) ≤ x j ≤ (mrensIntUpper refs j : ℝ)` for every
`j ∈ P.intVars`. -/
def IsMRENSFeasible (P : MILPInstance m n) (refs : ι → (n → ℝ)) (x : n → ℝ) : Prop :=
  P.IsFeasible x ∧
    ∀ j ∈ P.intVars, (mrensIntLower refs j : ℝ) ≤ x j ∧ x j ≤ (mrensIntUpper refs j : ℝ)
lemma isMRENSFeasible_def (P : MILPInstance m n) (refs : ι → (n → ℝ)) (x : n → ℝ) :
    P.IsMRENSFeasible refs x = (P.IsFeasible x ∧
      ∀ j ∈ P.intVars, (mrensIntLower refs j : ℝ) ≤ x j ∧ x j ≤ (mrensIntUpper refs j : ℝ)) :=
  rfl
@[simp, grind =] lemma isMRENSFeasible_iff {P : MILPInstance m n} {refs : ι → (n → ℝ)}
    {x : n → ℝ} :
    P.IsMRENSFeasible refs x ↔ P.IsFeasible x ∧
      ∀ j ∈ P.intVars, (mrensIntLower refs j : ℝ) ≤ x j ∧ x j ≤ (mrensIntUpper refs j : ℝ) :=
  Iff.rfl

/-- Every MRENS-feasible vector is MILP-feasible for `P`. -/
theorem IsMRENSFeasible.isFeasible {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSFeasible refs x) : P.IsFeasible x := hx.1

/-- Every MRENS-feasible vector is LP-feasible for `P`. -/
theorem IsMRENSFeasible.isLPFeasible {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSFeasible refs x) : P.IsLPFeasible x := hx.1.isLPFeasible

/-- An MRENS-feasible vector satisfies `mrensIntLower` on every integer variable. -/
theorem IsMRENSFeasible.lower_le {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSFeasible refs x) {j : n} (hj : j ∈ P.intVars) :
    (mrensIntLower refs j : ℝ) ≤ x j := (hx.2 j hj).1

/-- An MRENS-feasible vector satisfies `mrensIntUpper` on every integer variable. -/
theorem IsMRENSFeasible.le_upper {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSFeasible refs x) {j : n} (hj : j ∈ P.intVars) :
    x j ≤ (mrensIntUpper refs j : ℝ) := (hx.2 j hj).2

/-- The MRENS neighborhood feasible set `{x | P.IsMRENSFeasible refs x}`. -/
def mrensFeasibleSet (P : MILPInstance m n) (refs : ι → (n → ℝ)) : Set (n → ℝ) :=
  {x | P.IsMRENSFeasible refs x}
lemma mrensFeasibleSet_def (P : MILPInstance m n) (refs : ι → (n → ℝ)) :
    P.mrensFeasibleSet refs = {x | P.IsMRENSFeasible refs x} := rfl
@[simp, grind =] lemma mem_mrensFeasibleSet_iff {P : MILPInstance m n} {refs : ι → (n → ℝ)}
    {x : n → ℝ} : x ∈ P.mrensFeasibleSet refs ↔ P.IsMRENSFeasible refs x := Iff.rfl

/-- The MRENS feasible set is contained in the MILP feasible set `P.feasibleSet`. -/
theorem mrensFeasibleSet_subset_feasibleSet (P : MILPInstance m n) (refs : ι → (n → ℝ)) :
    P.mrensFeasibleSet refs ⊆ P.feasibleSet :=
  fun _ hx ↦ mem_feasibleSet_iff.mpr hx.isFeasible

/-- The MRENS feasible set is contained in the LP relaxation feasible set `P.lpFeasibleSet`. -/
theorem mrensFeasibleSet_subset_lpFeasibleSet (P : MILPInstance m n) (refs : ι → (n → ℝ)) :
    P.mrensFeasibleSet refs ⊆ P.lpFeasibleSet :=
  (P.mrensFeasibleSet_subset_feasibleSet refs).trans P.feasibleSet_subset_lpFeasibleSet

/-- The feasible set of the sub-MILP `P.mrensSubMILP refs` equals `P.mrensFeasibleSet refs`. -/
theorem mrensSubMILP_feasibleSet_eq (P : MILPInstance m n) [DecidableEq n]
    (refs : ι → (n → ℝ)) :
    (P.mrensSubMILP refs).feasibleSet = P.mrensFeasibleSet refs := by
  rw [mrensSubMILP_def, mrensFeasibleSet_def]
  exact feasibleSet_restrictBounds_intVars_eq P _ _ _ _
    (fun _ hj ↦ P.mrensLower_of_mem refs hj) (fun _ hj ↦ P.mrensLower_of_notMem refs hj)
    (fun _ hj ↦ P.mrensUpper_of_mem refs hj) (fun _ hj ↦ P.mrensUpper_of_notMem refs hj)

/-- MRENS sub-MILP optimality for reference family `refs`: `x` is MRENS-feasible and minimizes
`P.obj` over `P.mrensFeasibleSet refs`. -/
def IsMRENSOptimal (P : MILPInstance m n) (refs : ι → (n → ℝ)) (x : n → ℝ) : Prop :=
  P.IsMRENSFeasible refs x ∧ IsMinOn P.obj (P.mrensFeasibleSet refs) x
lemma isMRENSOptimal_def (P : MILPInstance m n) (refs : ι → (n → ℝ)) (x : n → ℝ) :
    P.IsMRENSOptimal refs x =
      (P.IsMRENSFeasible refs x ∧ IsMinOn P.obj (P.mrensFeasibleSet refs) x) := rfl
@[simp, grind =] lemma isMRENSOptimal_iff {P : MILPInstance m n} {refs : ι → (n → ℝ)}
    {x : n → ℝ} : P.IsMRENSOptimal refs x ↔
      P.IsMRENSFeasible refs x ∧ IsMinOn P.obj (P.mrensFeasibleSet refs) x := Iff.rfl

/-- An MRENS-optimal solution is MRENS-feasible. -/
theorem IsMRENSOptimal.isMRENSFeasible {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) : P.IsMRENSFeasible refs x := hx.1
/-- An MRENS-optimal solution is MILP-feasible. -/
theorem IsMRENSOptimal.isFeasible {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) : P.IsFeasible x := hx.1.isFeasible
/-- An MRENS-optimal solution minimizes `P.obj` on `P.mrensFeasibleSet refs`. -/
theorem IsMRENSOptimal.isMinOn {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) : IsMinOn P.obj (P.mrensFeasibleSet refs) x := hx.2
/-- An MRENS-optimal solution has objective at most that of any MRENS-feasible point. -/
theorem IsMRENSOptimal.obj_le {P : MILPInstance m n} {refs : ι → (n → ℝ)} {x y : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) (hy : P.IsMRENSFeasible refs y) : P.obj x ≤ P.obj y :=
  hx.2 (mem_mrensFeasibleSet_iff.mpr hy)

/-- Optimality for the sub-MILP `P.mrensSubMILP refs` is equivalent to
`P.IsMRENSOptimal refs x`. -/
theorem mrensSubMILP_isOptimal_iff {P : MILPInstance m n} [DecidableEq n] {refs : ι → (n → ℝ)}
    {x : n → ℝ} :
    (P.mrensSubMILP refs).IsOptimal x ↔ P.IsMRENSOptimal refs x := by
  have hobj : (P.mrensSubMILP refs).obj = P.obj := funext fun y ↦ P.mrensSubMILP_obj refs y
  rw [isOptimal_iff, isMRENSOptimal_iff, ← mem_feasibleSet_iff, mrensSubMILP_feasibleSet_eq,
    mem_mrensFeasibleSet_iff, hobj]

/-- Any MILP-feasible vector whose integer coordinates lie inside the reference bounding box
`[refMin refs j, refMax refs j]` belongs to `P.mrensFeasibleSet refs`. -/
theorem mem_mrensFeasibleSet_of_isFeasible_of_mem_Icc_ref {P : MILPInstance m n}
    {refs : ι → (n → ℝ)} {x : n → ℝ} (hx : P.IsFeasible x)
    (hIcc : ∀ j ∈ P.intVars, x j ∈ Set.Icc (refMin refs j) (refMax refs j)) :
    x ∈ P.mrensFeasibleSet refs := by
  refine mem_mrensFeasibleSet_iff.mpr ⟨hx, fun j hj ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hx.mem_mixedIntPoints j hj
  have hzIcc : (z : ℝ) ∈ Set.Icc (refMin refs j) (refMax refs j) := hz.symm ▸ hIcc j hj
  rw [← hz]
  exact ⟨by exact_mod_cast mrensIntLower_le_of_mem_Icc hzIcc,
    by exact_mod_cast le_mrensIntUpper_of_mem_Icc hzIcc⟩

/-- Whenever a reference vector `refs i` is MILP-feasible for `P`, it belongs to
`P.mrensFeasibleSet refs`. -/
theorem mem_mrensFeasibleSet_of_ref_isFeasible {P : MILPInstance m n} (refs : ι → (n → ℝ)) {i : ι}
    (hFeas : P.IsFeasible (refs i)) :
    refs i ∈ P.mrensFeasibleSet refs :=
  mem_mrensFeasibleSet_of_isFeasible_of_mem_Icc_ref (refs := refs) hFeas
    fun j _ ↦ ⟨refMin_le refs i j, le_refMax refs i j⟩

/-- Any MRENS-feasible solution has objective at least that of an LP-optimal reference `refs i₀`.
-/
theorem mrens_optimal_obj_ge_lp_obj {P : MILPInstance m n} {refs : ι → (n → ℝ)} {i₀ : ι}
    {x : n → ℝ} (hLP : P.IsLPOptimal (refs i₀)) (hMRENS : P.IsMRENSFeasible refs x) :
    P.obj (refs i₀) ≤ P.obj x :=
  lp_obj_le_milp_obj hLP hMRENS.isFeasible

end MRENSFeasibility

end MILPInstance

section MRENSExample

/-- On `rensInfeasibleExample`, pairing the unique LP optimum `x₀ = (1/2, 0)` (at which RENS is
infeasible) with a second LP-feasible fractional point `x₁ = (1/4, 3/4)` yields a nonempty MRENS
neighborhood containing the MILP optimum `(0, 1)`. -/
theorem rensInfeasibleExample_mrens_nonempty :
    let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0
    let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 4 else 3 / 4
    let refs : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then x₀ else x₁
    let xIP : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
    rensInfeasibleExample.IsLPOptimal x₀ ∧ rensInfeasibleExample.IsLPFeasible x₁ ∧
      rensInfeasibleExample.rensFeasibleSet x₀ = ∅ ∧
      rensInfeasibleExample.IsMRENSOptimal refs xIP := by
  obtain ⟨_, hLPOpt, _, hEmpty⟩ := rensInfeasibleExample_witness
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 0
  let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 4 else 3 / 4
  let refs : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then x₀ else x₁
  let xIP : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  have hx1LP : rensInfeasibleExample.IsLPFeasible x₁ :=
    (rensInfeasibleExample_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num)
  have hIPFeas : rensInfeasibleExample.IsFeasible xIP := by
    refine ⟨(rensInfeasibleExample_isLPFeasible_iff xIP).mpr (by dsimp [xIP]; norm_num),
      fun j _ ↦ ?_⟩
    fin_cases j <;> [exact ⟨0, by simp [xIP]⟩; exact ⟨1, by simp [xIP]⟩]
  have hMin0 : 0 ≤ refMin refs 0 :=
    le_refMin fun i ↦ by fin_cases i <;> dsimp [refs, x₀, x₁] <;> norm_num
  have hMax0 : refMax refs 0 ≤ 1 / 2 :=
    refMax_le fun i ↦ by fin_cases i <;> dsimp [refs, x₀, x₁] <;> norm_num
  have hMin1 : 0 ≤ refMin refs 1 :=
    le_refMin fun i ↦ by fin_cases i <;> dsimp [refs, x₀, x₁] <;> norm_num
  have hMax1 : refMax refs 1 ≤ 3 / 4 :=
    refMax_le fun i ↦ by fin_cases i <;> dsimp [refs, x₀, x₁] <;> norm_num
  have hSpread0 : refMax refs 0 - refMin refs 0 < 1 := by linarith
  have hSpread1 : refMax refs 1 - refMin refs 1 < 1 := by linarith
  have hLow0 : mrensIntLower refs 0 ≤ 0 := by
    rw [mrensIntLower_of_spread_lt_one hSpread0]
    exact Int.floor_le_iff.mpr (by
      have h : refMin refs 0 ≤ 1 / 2 := (refMin_le refs 0 0).trans (by dsimp [refs, x₀]; norm_num)
      norm_num; linarith)
  have hUp0 : 0 ≤ mrensIntUpper refs 0 := by
    rw [mrensIntUpper_of_spread_lt_one hSpread0]
    exact_mod_cast (hMin0.trans (refMin_le_refMax refs 0)).trans (Int.le_ceil (refMax refs 0))
  have hLow1 : mrensIntLower refs 1 ≤ 1 := by
    rw [mrensIntLower_of_spread_lt_one hSpread1]
    exact_mod_cast (Int.floor_le (refMin refs 1)).trans
      ((refMin_le_refMax refs 1).trans (by linarith : refMax refs 1 ≤ 1))
  have hUp1 : 1 ≤ mrensIntUpper refs 1 := by
    rw [mrensIntUpper_of_spread_lt_one hSpread1]
    have h34 : 3 / 4 ≤ refMax refs 1 :=
      (by dsimp [refs, x₁]; norm_num : (3 / 4 : ℝ) ≤ refs 1 1).trans (le_refMax refs 1 1)
    exact Int.le_ceil_iff.mpr (by push_cast; linarith)
  have hMRENSFeas : rensInfeasibleExample.IsMRENSFeasible refs xIP := by
    refine ⟨hIPFeas, fun j _ ↦ ?_⟩
    fin_cases j
    · exact ⟨by simpa [xIP] using (by exact_mod_cast hLow0 : (mrensIntLower refs 0 : ℝ) ≤ 0),
        by simpa [xIP] using (by exact_mod_cast hUp0 : (0 : ℝ) ≤ mrensIntUpper refs 0)⟩
    · exact ⟨by simpa [xIP] using (by exact_mod_cast hLow1 : (mrensIntLower refs 1 : ℝ) ≤ 1),
        by simpa [xIP] using (by exact_mod_cast hUp1 : (1 : ℝ) ≤ mrensIntUpper refs 1)⟩
  have hMRENSOpt : rensInfeasibleExample.IsMRENSOptimal refs xIP := by
    refine ⟨hMRENSFeas, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hyFeas := MILPInstance.mem_mrensFeasibleSet_iff.mp hy
    have hyLP := (rensInfeasibleExample_isLPFeasible_iff y).mp hyFeas.isLPFeasible
    obtain ⟨z0, hz0⟩ := mem_mixedIntPoints_iff.mp hyFeas.isFeasible.mem_mixedIntPoints 0
      (by rw [rensInfeasibleExample_intVars]; exact Finset.mem_univ 0)
    obtain ⟨z1, hz1⟩ := mem_mixedIntPoints_iff.mp hyFeas.isFeasible.mem_mixedIntPoints 1
      (by rw [rensInfeasibleExample_intVars]; exact Finset.mem_univ 1)
    have hzA0 : (1 : ℤ) ≤ 2 * z0 + 2 * z1 := by exact_mod_cast hz0 ▸ hz1 ▸ hyLP.1.1
    have hzA1 : (-1 : ℤ) ≤ -2 * z0 + 2 * z1 := by exact_mod_cast hz0 ▸ hz1 ▸ hyLP.1.2
    have hz1Ge : 1 ≤ z1 := by omega
    rw [rensInfeasibleExample_obj, rensInfeasibleExample_obj]
    dsimp [xIP]
    rw [← hz1]
    exact_mod_cast hz1Ge
  exact ⟨hLPOpt, hx1LP, hEmpty, hMRENSOpt⟩

end MRENSExample

end Papers.arxiv_2408_00718
