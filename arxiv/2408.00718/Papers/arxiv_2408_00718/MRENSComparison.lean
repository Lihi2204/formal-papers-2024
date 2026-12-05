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

public import Papers.arxiv_2408_00718.MRENS

/-!
# Comparison of MRENS and RENS Sub-MILPs

Formalization of the single-reference equivalence and sharp relaxation theorems comparing the
Multi-Reference Relaxation Enforced Neighborhood Search (MRENS) sub-MILP and the single-reference
RENS sub-MILP from Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner,
*A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP*
(`arXiv:2408.00718`, 2024-08-01, Section 2.1).

## Main declarations

- **Single-reference equivalence**: `mrensIntLower_eq_floor_of_const`,
  `mrensIntUpper_eq_ceil_of_const`, `mrensIntLower_eq_floor_of_subsingleton`,
  `mrensIntUpper_eq_ceil_of_subsingleton`, `MILPInstance.mrensLower_eq_rensLower_of_const`,
  `MILPInstance.mrensUpper_eq_rensUpper_of_const`,
  `MILPInstance.mrensSubMILP_eq_rensSubMILP_of_const`,
  `MILPInstance.isMRENSFeasible_iff_isRENSFeasible_of_const`,
  `MILPInstance.mrensFeasibleSet_eq_rensFeasibleSet_of_const`,
  `MILPInstance.isMRENSOptimal_iff_isRENSOptimal_of_const`,
  `MILPInstance.mrensLower_eq_rensLower_of_subsingleton`,
  `MILPInstance.mrensUpper_eq_rensUpper_of_subsingleton`,
  `MILPInstance.mrensSubMILP_eq_rensSubMILP_of_subsingleton`,
  `MILPInstance.isMRENSFeasible_iff_isRENSFeasible_of_subsingleton`,
  `MILPInstance.mrensFeasibleSet_eq_rensFeasibleSet_of_subsingleton`,
  `MILPInstance.isMRENSOptimal_iff_isRENSOptimal_of_subsingleton`.
- **Sharp repaired relaxation theorems**: `mrensInterval_contains_rensInterval_iff`,
  `mrensIntLower_le_floor_and_ceil_le_mrensIntUpper_of_spread_lt_one`,
  `MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_bounds`,
  `MILPInstance.mrens_obj_le_rens_obj_of_bounds`,
  `MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_spread_lt_one`,
  `MILPInstance.mrens_obj_le_rens_obj_of_spread_lt_one`,
  `MILPInstance.mrensFeasibleSet_comp_subset_of_hasUnitSpanIntBounds`,
  `MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds`,
  `MILPInstance.mrens_obj_le_rens_obj_of_hasUnitSpanIntBounds`,
  `MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_isPureBinary`,
  `MILPInstance.mrens_obj_le_rens_obj_of_isPureBinary`,
  `pureBinaryExample_rensFeasibleSet_ssubset_mrensFeasibleSet`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Section 2.1 (`\label{eq:milp-mrens}`, line 151):
- Single-reference equivalence (`\eqref{eq:milp-mrens}` equals `\eqref{eq:milp-rens}` when
  considering only a single reference solution `x₀`): formalized both for `[Subsingleton ι]` and
  for constant reference families `∀ i, refs i = x₀`.
- Relaxation claim (`\eqref{eq:milp-mrens}` is a relaxation of `\eqref{eq:milp-rens}`): sharp
  repaired versions under coordinatewise interval containment, coordinate spread `< 1`,
  `HasUnitSpanIntBounds` with bounded references, and `IsPureBinary` with LP-feasible references,
  plus monotonicity under reindexing `refs ∘ f` and a strict-inclusion witness on
  `pureBinaryExample`.

## Formalization Notes

See `MRENSCounterexamples` and `README.md#formalization-notes` for counterexamples to the
unqualified general-integer relaxation claim at Section 2.1, line 151.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### Single-reference equivalence -/

section SingleReference

variable {ι m n : Type*} [Fintype ι] [Nonempty ι]

private lemma refMin_eq_of_const {refs : ι → (n → ℝ)} {x₀ : n → ℝ}
    (hconst : ∀ i, refs i = x₀) (j : n) : refMin refs j = x₀ j := by
  have heq : refs = fun _ ↦ x₀ := funext hconst
  rw [heq, refMin_eq_const]

private lemma refMax_eq_of_const {refs : ι → (n → ℝ)} {x₀ : n → ℝ}
    (hconst : ∀ i, refs i = x₀) (j : n) : refMax refs j = x₀ j := by
  have heq : refs = fun _ ↦ x₀ := funext hconst
  rw [heq, refMax_eq_const]

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS integer lower bound equals
`⌊x₀ j⌋`. -/
theorem mrensIntLower_eq_floor_of_const {refs : ι → (n → ℝ)} {x₀ : n → ℝ}
    (hconst : ∀ i, refs i = x₀) (j : n) : mrensIntLower refs j = ⌊x₀ j⌋ := by
  have hmin : refMin refs j = x₀ j := refMin_eq_of_const hconst j
  have hmax : refMax refs j = x₀ j := refMax_eq_of_const hconst j
  rw [mrensIntLower_of_spread_lt_one (by linarith), hmin]

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS integer upper bound equals
`⌈x₀ j⌉`. -/
theorem mrensIntUpper_eq_ceil_of_const {refs : ι → (n → ℝ)} {x₀ : n → ℝ}
    (hconst : ∀ i, refs i = x₀) (j : n) : mrensIntUpper refs j = ⌈x₀ j⌉ := by
  have hmin : refMin refs j = x₀ j := refMin_eq_of_const hconst j
  have hmax : refMax refs j = x₀ j := refMax_eq_of_const hconst j
  rw [mrensIntUpper_of_spread_lt_one (by linarith), hmax]

/-- For a single-element reference index type (`Subsingleton ι`), the MRENS integer lower bound at
coordinate `j` equals `⌊refs i₀ j⌋`. -/
theorem mrensIntLower_eq_floor_of_subsingleton [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι)
    (j : n) : mrensIntLower refs j = ⌊refs i₀ j⌋ :=
  mrensIntLower_eq_floor_of_const (fun i ↦ congrArg refs (Subsingleton.elim i i₀)) j

/-- For a single-element reference index type (`Subsingleton ι`), the MRENS integer upper bound at
coordinate `j` equals `⌈refs i₀ j⌉`. -/
theorem mrensIntUpper_eq_ceil_of_subsingleton [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι)
    (j : n) : mrensIntUpper refs j = ⌈refs i₀ j⌉ :=
  mrensIntUpper_eq_ceil_of_const (fun i ↦ congrArg refs (Subsingleton.elim i i₀)) j

namespace MILPInstance

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS coordinate lower-bound vector
coincides with `P.rensLower x₀`. -/
theorem mrensLower_eq_rensLower_of_const (P : MILPInstance m n) [DecidableEq n]
    {refs : ι → (n → ℝ)} {x₀ : n → ℝ} (hconst : ∀ i, refs i = x₀) :
    P.mrensLower refs = P.rensLower x₀ := by
  ext j
  rw [mrensLower_apply, rensLower_apply, mrensIntLower_eq_floor_of_const hconst j]

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS coordinate upper-bound vector
coincides with `P.rensUpper x₀`. -/
theorem mrensUpper_eq_rensUpper_of_const (P : MILPInstance m n) [DecidableEq n]
    {refs : ι → (n → ℝ)} {x₀ : n → ℝ} (hconst : ∀ i, refs i = x₀) :
    P.mrensUpper refs = P.rensUpper x₀ := by
  ext j
  rw [mrensUpper_apply, rensUpper_apply, mrensIntUpper_eq_ceil_of_const hconst j]

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS sub-MILP equals
`P.rensSubMILP x₀`. -/
theorem mrensSubMILP_eq_rensSubMILP_of_const (P : MILPInstance m n) [DecidableEq n]
    {refs : ι → (n → ℝ)} {x₀ : n → ℝ} (hconst : ∀ i, refs i = x₀) :
    P.mrensSubMILP refs = P.rensSubMILP x₀ := by
  rw [mrensSubMILP_def, rensSubMILP_def, P.mrensLower_eq_rensLower_of_const hconst,
    P.mrensUpper_eq_rensUpper_of_const hconst]

/-- For a constant reference family `∀ i, refs i = x₀`, MRENS feasibility coincides with RENS
feasibility around `x₀`. -/
theorem isMRENSFeasible_iff_isRENSFeasible_of_const (P : MILPInstance m n) [Fintype n]
    {refs : ι → (n → ℝ)} {x₀ : n → ℝ} (hconst : ∀ i, refs i = x₀) (x : n → ℝ) :
    P.IsMRENSFeasible refs x ↔ P.IsRENSFeasible x₀ x := by
  simp only [isMRENSFeasible_iff, isRENSFeasible_iff, mrensIntLower_eq_floor_of_const hconst,
    mrensIntUpper_eq_ceil_of_const hconst]

/-- For a constant reference family `∀ i, refs i = x₀`, the MRENS feasible set equals
`P.rensFeasibleSet x₀`. -/
theorem mrensFeasibleSet_eq_rensFeasibleSet_of_const (P : MILPInstance m n) [Fintype n]
    {refs : ι → (n → ℝ)} {x₀ : n → ℝ} (hconst : ∀ i, refs i = x₀) :
    P.mrensFeasibleSet refs = P.rensFeasibleSet x₀ := by
  ext x
  rw [mem_mrensFeasibleSet_iff, mem_rensFeasibleSet_iff]
  exact P.isMRENSFeasible_iff_isRENSFeasible_of_const hconst x

/-- For a constant reference family `∀ i, refs i = x₀`, MRENS optimality coincides with RENS
optimality around `x₀`. -/
theorem isMRENSOptimal_iff_isRENSOptimal_of_const (P : MILPInstance m n) [Fintype n]
    {refs : ι → (n → ℝ)} {x₀ x : n → ℝ} (hconst : ∀ i, refs i = x₀) :
    P.IsMRENSOptimal refs x ↔ P.IsRENSOptimal x₀ x := by
  rw [isMRENSOptimal_iff, isRENSOptimal_iff,
    P.isMRENSFeasible_iff_isRENSFeasible_of_const hconst x,
    P.mrensFeasibleSet_eq_rensFeasibleSet_of_const hconst]

/-- For a single-element reference index type (`Subsingleton ι`), the MRENS lower-bound vector
coincides with `P.rensLower (refs i₀)`. -/
theorem mrensLower_eq_rensLower_of_subsingleton (P : MILPInstance m n) [DecidableEq n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) :
    P.mrensLower refs = P.rensLower (refs i₀) :=
  P.mrensLower_eq_rensLower_of_const fun i ↦ congrArg refs (Subsingleton.elim i i₀)

/-- For a single-element reference index type (`Subsingleton ι`), the MRENS upper-bound vector
coincides with `P.rensUpper (refs i₀)`. -/
theorem mrensUpper_eq_rensUpper_of_subsingleton (P : MILPInstance m n) [DecidableEq n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) :
    P.mrensUpper refs = P.rensUpper (refs i₀) :=
  P.mrensUpper_eq_rensUpper_of_const fun i ↦ congrArg refs (Subsingleton.elim i i₀)

/-- For a single-element reference index type (`Subsingleton ι`), `P.mrensSubMILP refs` equals
`P.rensSubMILP (refs i₀)`. -/
theorem mrensSubMILP_eq_rensSubMILP_of_subsingleton (P : MILPInstance m n) [DecidableEq n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) :
    P.mrensSubMILP refs = P.rensSubMILP (refs i₀) :=
  P.mrensSubMILP_eq_rensSubMILP_of_const fun i ↦ congrArg refs (Subsingleton.elim i i₀)

/-- For a single-element reference index type (`Subsingleton ι`), MRENS feasibility coincides with
RENS feasibility around `refs i₀`. -/
theorem isMRENSFeasible_iff_isRENSFeasible_of_subsingleton (P : MILPInstance m n) [Fintype n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) (x : n → ℝ) :
    P.IsMRENSFeasible refs x ↔ P.IsRENSFeasible (refs i₀) x :=
  P.isMRENSFeasible_iff_isRENSFeasible_of_const
    (fun i ↦ congrArg refs (Subsingleton.elim i i₀)) x

/-- For a single-element reference index type (`Subsingleton ι`), the MRENS feasible set equals
`P.rensFeasibleSet (refs i₀)`. -/
theorem mrensFeasibleSet_eq_rensFeasibleSet_of_subsingleton (P : MILPInstance m n) [Fintype n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) :
    P.mrensFeasibleSet refs = P.rensFeasibleSet (refs i₀) :=
  P.mrensFeasibleSet_eq_rensFeasibleSet_of_const fun i ↦ congrArg refs (Subsingleton.elim i i₀)

/-- For a single-element reference index type (`Subsingleton ι`), MRENS optimality coincides with
RENS optimality around `refs i₀`. -/
theorem isMRENSOptimal_iff_isRENSOptimal_of_subsingleton (P : MILPInstance m n) [Fintype n]
    [Subsingleton ι] (refs : ι → (n → ℝ)) (i₀ : ι) (x : n → ℝ) :
    P.IsMRENSOptimal refs x ↔ P.IsRENSOptimal (refs i₀) x :=
  P.isMRENSOptimal_iff_isRENSOptimal_of_const
    (fun i ↦ congrArg refs (Subsingleton.elim i i₀))

end MILPInstance

end SingleReference

/-! ### Sharp repaired relaxation theorems -/

section RepairedRelaxation

/-- Coordinatewise integer-interval containment characterization: the MRENS interval
`[mrensIntLower refs j, mrensIntUpper refs j]` contains every integer in
`[⌊refs i₀ j⌋, ⌈refs i₀ j⌉]` if and only if
`mrensIntLower refs j ≤ ⌊refs i₀ j⌋` and `⌈refs i₀ j⌉ ≤ mrensIntUpper refs j`. -/
theorem mrensInterval_contains_rensInterval_iff {ι n : Type*} [Fintype ι] [Nonempty ι]
    (refs : ι → (n → ℝ)) (i₀ : ι) (j : n) :
    (∀ z : ℤ, ⌊refs i₀ j⌋ ≤ z → z ≤ ⌈refs i₀ j⌉ →
      mrensIntLower refs j ≤ z ∧ z ≤ mrensIntUpper refs j) ↔
      (mrensIntLower refs j ≤ ⌊refs i₀ j⌋ ∧ ⌈refs i₀ j⌉ ≤ mrensIntUpper refs j) := by
  constructor
  · intro h
    have hfc : ⌊refs i₀ j⌋ ≤ ⌈refs i₀ j⌉ :=
      Int.cast_le.mp ((Int.floor_le (refs i₀ j)).trans (Int.le_ceil (refs i₀ j)))
    exact ⟨(h ⌊refs i₀ j⌋ le_rfl hfc).1, (h ⌈refs i₀ j⌉ hfc le_rfl).2⟩
  · rintro ⟨hL, hU⟩ z hzL hzU
    exact ⟨hL.trans hzL, hzU.trans hU⟩

/-- Whenever `refMax refs j - refMin refs j < 1`, the MRENS coordinate bounds bracket the RENS
interval `[⌊refs i₀ j⌋, ⌈refs i₀ j⌉]` for every `i₀ : ι`. -/
theorem mrensIntLower_le_floor_and_ceil_le_mrensIntUpper_of_spread_lt_one {ι n : Type*}
    [Fintype ι] [Nonempty ι] {refs : ι → (n → ℝ)} {j : n}
    (hspread : refMax refs j - refMin refs j < 1) (i₀ : ι) :
    mrensIntLower refs j ≤ ⌊refs i₀ j⌋ ∧ ⌈refs i₀ j⌉ ≤ mrensIntUpper refs j := by
  rw [mrensIntLower_of_spread_lt_one hspread, mrensIntUpper_of_spread_lt_one hspread]
  exact ⟨Int.floor_mono (refMin_le refs i₀ j), Int.ceil_mono (le_refMax refs i₀ j)⟩

namespace MILPInstance

variable {ι ι' m n : Type*} [Fintype n] [Fintype ι] [Nonempty ι]

/-- If the MRENS integer bounds bracket `[⌊refs i₀ j⌋, ⌈refs i₀ j⌉]` at every `j ∈ P.intVars`,
then `P.mrensFeasibleSet refs` is a relaxation of `P.rensFeasibleSet (refs i₀)`. -/
theorem rensFeasibleSet_subset_mrensFeasibleSet_of_bounds {P : MILPInstance m n}
    {refs : ι → (n → ℝ)} {i₀ : ι}
    (hbounds : ∀ j ∈ P.intVars,
      mrensIntLower refs j ≤ ⌊refs i₀ j⌋ ∧ ⌈refs i₀ j⌉ ≤ mrensIntUpper refs j) :
    P.rensFeasibleSet (refs i₀) ⊆ P.mrensFeasibleSet refs := by
  intro x hx
  have hxR := mem_rensFeasibleSet_iff.mp hx
  refine mem_mrensFeasibleSet_iff.mpr ⟨hxR.isFeasible, fun j hj ↦ ?_⟩
  have hL : (mrensIntLower refs j : ℝ) ≤ (⌊refs i₀ j⌋ : ℝ) :=
    Int.cast_le.mpr (hbounds j hj).1
  have hU : (⌈refs i₀ j⌉ : ℝ) ≤ (mrensIntUpper refs j : ℝ) :=
    Int.cast_le.mpr (hbounds j hj).2
  exact ⟨hL.trans (hxR.floor_le hj), (hxR.le_ceil hj).trans hU⟩

/-- Under coordinatewise bound containment, any MRENS-optimal solution `x` has objective at most
that of any RENS-feasible point `y` around `refs i₀`. -/
theorem mrens_obj_le_rens_obj_of_bounds {P : MILPInstance m n} {refs : ι → (n → ℝ)} {i₀ : ι}
    {x y : n → ℝ}
    (hbounds : ∀ j ∈ P.intVars,
      mrensIntLower refs j ≤ ⌊refs i₀ j⌋ ∧ ⌈refs i₀ j⌉ ≤ mrensIntUpper refs j)
    (hx : P.IsMRENSOptimal refs x) (hy : P.IsRENSFeasible (refs i₀) y) :
    P.obj x ≤ P.obj y :=
  hx.obj_le (mem_mrensFeasibleSet_iff.mp
    (rensFeasibleSet_subset_mrensFeasibleSet_of_bounds hbounds (mem_rensFeasibleSet_iff.mpr hy)))

/-- Whenever every integer variable has reference spread `refMax refs j - refMin refs j < 1`,
`P.mrensFeasibleSet refs` is a relaxation of `P.rensFeasibleSet (refs i₀)` for every `i₀`. -/
theorem rensFeasibleSet_subset_mrensFeasibleSet_of_spread_lt_one {P : MILPInstance m n}
    {refs : ι → (n → ℝ)} (hspread : ∀ j ∈ P.intVars, refMax refs j - refMin refs j < 1)
    (i₀ : ι) : P.rensFeasibleSet (refs i₀) ⊆ P.mrensFeasibleSet refs :=
  rensFeasibleSet_subset_mrensFeasibleSet_of_bounds fun j hj ↦
    mrensIntLower_le_floor_and_ceil_le_mrensIntUpper_of_spread_lt_one (hspread j hj) i₀

/-- Under reference spread `< 1` on `P.intVars`, any MRENS-optimal solution `x` has objective at
most that of any RENS-feasible point `y` around `refs i₀`. -/
theorem mrens_obj_le_rens_obj_of_spread_lt_one {P : MILPInstance m n} {refs : ι → (n → ℝ)}
    {i₀ : ι} {x y : n → ℝ}
    (hspread : ∀ j ∈ P.intVars, refMax refs j - refMin refs j < 1)
    (hx : P.IsMRENSOptimal refs x) (hy : P.IsRENSFeasible (refs i₀) y) :
    P.obj x ≤ P.obj y :=
  hx.obj_le (mem_mrensFeasibleSet_iff.mp
    (rensFeasibleSet_subset_mrensFeasibleSet_of_spread_lt_one hspread i₀
      (mem_rensFeasibleSet_iff.mpr hy)))

/-- Monotonicity in the reference family: when `P` has unit-span integer bounds and every
reference satisfies `P.l j ≤ refs i j ≤ P.u j` on `j ∈ P.intVars`, restricting or reindexing
`refs` along any `f : ι' → ι` shrinks the MRENS feasible set. -/
theorem mrensFeasibleSet_comp_subset_of_hasUnitSpanIntBounds {P : MILPInstance m n}
    [Fintype ι'] [Nonempty ι'] (hspan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hbdd : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) (f : ι' → ι) :
    P.mrensFeasibleSet (refs ∘ f) ⊆ P.mrensFeasibleSet refs := by
  intro x hxMem
  have hx := mem_mrensFeasibleSet_iff.mp hxMem
  refine mem_mrensFeasibleSet_iff.mpr ⟨hx.isFeasible, fun j hj ↦ ?_⟩
  rcases le_or_gt 1 (refMax refs j - refMin refs j) with hge | hlt
  · have hLmin : P.l j ≤ refMin refs j := le_refMin fun i ↦ (hbdd i j hj).1
    have hmaxU : refMax refs j ≤ P.u j := refMax_le fun i ↦ (hbdd i j hj).2
    have hspanj : P.u j - P.l j ≤ 1 := hspan j hj
    have hminEq : refMin refs j = P.l j := by linarith
    have hmaxEq : refMax refs j = P.u j := by linarith
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hx.isFeasible.mem_mixedIntPoints j hj
    have hzIcc : (z : ℝ) ∈ Set.Icc (refMin refs j) (refMax refs j) := by
      rw [hz, hminEq, hmaxEq]
      exact ⟨hx.isLPFeasible.lower_le j, hx.isLPFeasible.le_upper j⟩
    rw [← hz]
    exact ⟨Int.cast_le.mpr (mrensIntLower_le_of_mem_Icc hzIcc),
      Int.cast_le.mpr (le_mrensIntUpper_of_mem_Icc hzIcc)⟩
  · have hminComp : refMin refs j ≤ refMin (refs ∘ f) j := refMin_comp_le refs f j
    have hmaxComp : refMax (refs ∘ f) j ≤ refMax refs j := le_refMax_comp refs f j
    have hspreadComp : refMax (refs ∘ f) j - refMin (refs ∘ f) j < 1 := by linarith
    rw [mrensIntLower_of_spread_lt_one hlt, mrensIntUpper_of_spread_lt_one hlt]
    have hL : mrensIntLower (refs ∘ f) j = ⌊refMin (refs ∘ f) j⌋ :=
      mrensIntLower_of_spread_lt_one hspreadComp
    have hU : mrensIntUpper (refs ∘ f) j = ⌈refMax (refs ∘ f) j⌉ :=
      mrensIntUpper_of_spread_lt_one hspreadComp
    have hfl : (⌊refMin refs j⌋ : ℝ) ≤ (mrensIntLower (refs ∘ f) j : ℝ) := by
      rw [hL]
      exact Int.cast_le.mpr (Int.floor_mono hminComp)
    have hce : (mrensIntUpper (refs ∘ f) j : ℝ) ≤ (⌈refMax refs j⌉ : ℝ) := by
      rw [hU]
      exact Int.cast_le.mpr (Int.ceil_mono hmaxComp)
    exact ⟨hfl.trans (hx.lower_le hj), (hx.le_upper hj).trans hce⟩

/-- When `P` has unit-span integer bounds and all references satisfy `P.l j ≤ refs i j ≤ P.u j`
on `j ∈ P.intVars`, `P.mrensFeasibleSet refs` is a relaxation of `P.rensFeasibleSet (refs i₀)`. -/
theorem rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds {P : MILPInstance m n}
    (hspan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hbdd : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) (i₀ : ι) :
    P.rensFeasibleSet (refs i₀) ⊆ P.mrensFeasibleSet refs := by
  have hconst : P.mrensFeasibleSet (refs ∘ fun _ : Unit ↦ i₀) = P.rensFeasibleSet (refs i₀) :=
    P.mrensFeasibleSet_eq_rensFeasibleSet_of_const fun _ ↦ rfl
  rw [← hconst]
  exact mrensFeasibleSet_comp_subset_of_hasUnitSpanIntBounds hspan hbdd fun _ : Unit ↦ i₀

/-- Under unit-span integer bounds and bounded references, any MRENS-optimal solution `x` has
objective at most that of any RENS-feasible point `y` around `refs i₀`. -/
theorem mrens_obj_le_rens_obj_of_hasUnitSpanIntBounds {P : MILPInstance m n}
    (hspan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hbdd : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j)
    {i₀ : ι} {x y : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) (hy : P.IsRENSFeasible (refs i₀) y) :
    P.obj x ≤ P.obj y :=
  hx.obj_le (rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds hspan hbdd i₀
    (mem_rensFeasibleSet_iff.mpr hy))

/-- Pure-binary specialization: for a pure-binary MILP and LP-feasible reference vectors,
`P.mrensFeasibleSet refs` is a relaxation of `P.rensFeasibleSet (refs i₀)`. -/
theorem rensFeasibleSet_subset_mrensFeasibleSet_of_isPureBinary {P : MILPInstance m n}
    (hbin : P.IsPureBinary) {refs : ι → (n → ℝ)} (hrefs : ∀ i, P.IsLPFeasible (refs i))
    (i₀ : ι) : P.rensFeasibleSet (refs i₀) ⊆ P.mrensFeasibleSet refs :=
  rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds hbin.hasUnitSpanIntBounds
    (fun i j _ ↦ ⟨(hrefs i).lower_le j, (hrefs i).le_upper j⟩) i₀

/-- Pure-binary objective bound: for a pure-binary MILP and LP-feasible reference vectors, any
MRENS-optimal solution `x` has objective at most that of any RENS-feasible point `y` around
`refs i₀`. -/
theorem mrens_obj_le_rens_obj_of_isPureBinary {P : MILPInstance m n} (hbin : P.IsPureBinary)
    {refs : ι → (n → ℝ)} (hrefs : ∀ i, P.IsLPFeasible (refs i)) {i₀ : ι} {x y : n → ℝ}
    (hx : P.IsMRENSOptimal refs x) (hy : P.IsRENSFeasible (refs i₀) y) :
    P.obj x ≤ P.obj y :=
  mrens_obj_le_rens_obj_of_hasUnitSpanIntBounds hbin.hasUnitSpanIntBounds
    (fun i j _ ↦ ⟨(hrefs i).lower_le j, (hrefs i).le_upper j⟩) hx hy

end MILPInstance

/-- Coordinatewise minimum across a two-point reference family `![x₀, x₁]`. -/
lemma refMin_pair {n : Type*} (x₀ x₁ : n → ℝ) (j : n) :
    refMin ![x₀, x₁] j = min (x₀ j) (x₁ j) := by
  refine le_antisymm ?_ (le_refMin fun i ↦ ?_)
  · exact le_min (by simpa using refMin_le ![x₀, x₁] 0 j)
      (by simpa using refMin_le ![x₀, x₁] 1 j)
  · fin_cases i <;> simp

/-- Coordinatewise maximum across a two-point reference family `![x₀, x₁]`. -/
lemma refMax_pair {n : Type*} (x₀ x₁ : n → ℝ) (j : n) :
    refMax ![x₀, x₁] j = max (x₀ j) (x₁ j) := by
  refine le_antisymm (refMax_le fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · exact max_le (by simpa using le_refMax ![x₀, x₁] 0 j)
      (by simpa using le_refMax ![x₀, x₁] 1 j)

/-- MRENS integer bounds for a two-point reference family when
`max (x₀ j) (x₁ j) - min (x₀ j) (x₁ j) ≥ 1`. -/
lemma mrensIntBounds_pair_ge_one {n : Type*} {x₀ x₁ : n → ℝ} {j : n}
    (hge : 1 ≤ max (x₀ j) (x₁ j) - min (x₀ j) (x₁ j)) :
    mrensIntLower ![x₀, x₁] j = ⌈min (x₀ j) (x₁ j)⌉ ∧
      mrensIntUpper ![x₀, x₁] j = ⌊max (x₀ j) (x₁ j)⌋ := by
  have hs : 1 ≤ refMax ![x₀, x₁] j - refMin ![x₀, x₁] j := by
    simpa [refMin_pair, refMax_pair] using hge
  rw [mrensIntLower_of_spread_ge_one hs, mrensIntUpper_of_spread_ge_one hs,
    refMin_pair, refMax_pair]
  exact ⟨rfl, rfl⟩

/-- MRENS integer bounds for a two-point reference family when
`max (x₀ j) (x₁ j) - min (x₀ j) (x₁ j) < 1`. -/
lemma mrensIntBounds_pair_lt_one {n : Type*} {x₀ x₁ : n → ℝ} {j : n}
    (hlt : max (x₀ j) (x₁ j) - min (x₀ j) (x₁ j) < 1) :
    mrensIntLower ![x₀, x₁] j = ⌊min (x₀ j) (x₁ j)⌋ ∧
      mrensIntUpper ![x₀, x₁] j = ⌈max (x₀ j) (x₁ j)⌉ := by
  have hs : refMax ![x₀, x₁] j - refMin ![x₀, x₁] j < 1 := by
    simpa [refMin_pair, refMax_pair] using hlt
  rw [mrensIntLower_of_spread_lt_one hs, mrensIntUpper_of_spread_lt_one hs,
    refMin_pair, refMax_pair]
  exact ⟨rfl, rfl⟩

/-- On `pureBinaryExample`, pairing the LP optimum `x₀ = (1, 1/2, 0)` with the LP-feasible point
`x₁ = (0, 1, 1/2)` strictly enlarges the RENS neighborhood to the MRENS feasible set:
`pureBinaryExample.rensFeasibleSet x₀ ⊂ pureBinaryExample.mrensFeasibleSet ![x₀, x₁]`. -/
theorem pureBinaryExample_rensFeasibleSet_ssubset_mrensFeasibleSet :
    let x₀ : Fin 3 → ℝ := ![1, 1 / 2, 0]
    let x₁ : Fin 3 → ℝ := ![0, 1, 1 / 2]
    let refs : Fin 2 → Fin 3 → ℝ := ![x₀, x₁]
    pureBinaryExample.IsLPOptimal x₀ ∧ pureBinaryExample.IsLPFeasible x₁ ∧
      pureBinaryExample.rensFeasibleSet x₀ ⊂ pureBinaryExample.mrensFeasibleSet refs := by
  obtain ⟨hPure, _, hLPOpt0, _, hIPOpt, _⟩ := pureBinaryExample_nondegenerate
  let x₀ : Fin 3 → ℝ := ![1, 1 / 2, 0]
  let x₁ : Fin 3 → ℝ := ![0, 1, 1 / 2]
  let refs : Fin 2 → Fin 3 → ℝ := ![x₀, x₁]
  let xLP0 : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 0
  let xIP0 : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  let y : Fin 3 → ℝ := ![0, 1, 1]
  have hx0Eq : x₀ = xLP0 := by ext j; fin_cases j <;> rfl
  have hLPOpt : pureBinaryExample.IsLPOptimal x₀ := hx0Eq ▸ hLPOpt0
  have hRowConst : ∀ (i : Fin 2) (j : Fin 3),
      pureBinaryExample.A i j = pureBinaryExample.A i 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hx1LP : pureBinaryExample.IsLPFeasible x₁ := by
    refine MILPInstance.isLPFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hMulEq : (pureBinaryExample.A *ᵥ x₁) i = (pureBinaryExample.A *ᵥ x₀) i := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hRowConst i]
        dsimp [x₁, x₀]
        ring
      rw [hMulEq]
      exact hLPOpt.isLPFeasible.b_le_mulVec i
    · rw [hPure.l_eq]; fin_cases j <;> simp [x₁]
    · rw [hPure.u_eq]; fin_cases j <;> simp [x₁]; norm_num
  have hSub : pureBinaryExample.rensFeasibleSet x₀ ⊆ pureBinaryExample.mrensFeasibleSet refs := by
    simpa [refs] using
      MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_isPureBinary hPure
        (refs := refs) (fun i ↦ by fin_cases i <;> [exact hLPOpt.isLPFeasible; exact hx1LP]) 0
  have hyLP : pureBinaryExample.IsLPFeasible y := by
    refine MILPInstance.isLPFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hMulEq : (pureBinaryExample.A *ᵥ y) i = (pureBinaryExample.A *ᵥ xIP0) i := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hRowConst i]
        dsimp [y, xIP0]
        ring
      rw [hMulEq]
      exact hIPOpt.isLPFeasible.b_le_mulVec i
    · rw [hPure.l_eq]; fin_cases j <;> simp [y]
    · rw [hPure.u_eq]; fin_cases j <;> simp [y]
  have hyFeas : pureBinaryExample.IsFeasible y := by
    refine MILPInstance.isFeasible_iff.mpr ⟨hyLP, fun j _ ↦ ?_⟩
    fin_cases j
    · exact ⟨0, by simp [y]⟩
    · exact ⟨1, by simp [y]⟩
    · exact ⟨1, by simp [y]⟩
  have hB0 := mrensIntBounds_pair_ge_one (x₀ := x₀) (x₁ := x₁) (j := 0)
    (by dsimp [x₀, x₁]; norm_num)
  have hB1 := mrensIntBounds_pair_lt_one (x₀ := x₀) (x₁ := x₁) (j := 1)
    (by dsimp [x₀, x₁]; norm_num)
  have hB2 := mrensIntBounds_pair_lt_one (x₀ := x₀) (x₁ := x₁) (j := 2)
    (by dsimp [x₀, x₁]; norm_num)
  have hB0L : mrensIntLower refs 0 = 0 := by
    rw [hB0.1]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB0U : mrensIntUpper refs 0 = 1 := by
    rw [hB0.2]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB1L : mrensIntLower refs 1 = 0 := by
    rw [hB1.1]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB1U : mrensIntUpper refs 1 = 1 := by
    rw [hB1.2]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB2L : mrensIntLower refs 2 = 0 := by
    rw [hB2.1]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB2U : mrensIntUpper refs 2 = 1 := by
    rw [hB2.2]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hyMRENS : y ∈ pureBinaryExample.mrensFeasibleSet refs := by
    refine MILPInstance.mem_mrensFeasibleSet_iff.mpr ⟨hyFeas, fun j _ ↦ ?_⟩
    fin_cases j
    · simp [hB0L, hB0U, y]
    · simp [hB1L, hB1U, y]
    · simp [hB2L, hB2U, y]
  have hyNotRENS : y ∉ pureBinaryExample.rensFeasibleSet x₀ := by
    intro hyMem
    have hy0 := MILPInstance.rens_eq_of_isIntegralAt
      (MILPInstance.mem_rensFeasibleSet_iff.mp hyMem) (j := 0)
      (hPure.intVars_eq ▸ Finset.mem_univ 0) ⟨1, by simp [x₀]⟩
    dsimp [y, x₀] at hy0
    norm_num at hy0
  exact ⟨hLPOpt, hx1LP, hSub, fun hSuper ↦ hyNotRENS (hSuper hyMRENS)⟩

end RepairedRelaxation

end Papers.arxiv_2408_00718
