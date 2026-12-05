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

public import Papers.arxiv_2408_00718.Lagromory

/-!
# SCIP Working Limits and Variable Fixing Thresholds

Formalization of the SCIP working limits (`5000` solving nodes, `500` stalling nodes, `50%` minimum
integer variable fixing rate, `25%` minimum total variable fixing rate) and the RENS vs. MRENS
variable fixing comparison from Section 3 of Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and
Mark Turner, *A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP*
(`arXiv:2408.00718`, 2024-08-01), including monotonicity in the binary / unit-span regime and a
machine-checked exact GMI-cut counterexample in the general integer regime.

## Main declarations

- **SCIP working limits and fixing rates**: `SCIPWorkingLimits`, `scipDefaultWorkingLimits`,
  `MILPInstance.subMILPFixedIntVars`, `MILPInstance.subMILPFixedVars`,
  `MILPInstance.rensFixedIntVars`, `MILPInstance.mrensFixedIntVars`, `MILPInstance.intFixingRate`,
  `MILPInstance.totalFixingRate`, `MILPInstance.SatisfiesMinIntFixing`,
  `MILPInstance.SatisfiesMinTotalFixing`,
  `MILPInstance.isPureBinary_rensIntFixingRate_eq_integralCoordRate`.
- **Unit-span monotonicity vs. general-integer reversal**:
  `MILPInstance.mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds`,
  `MILPInstance.mrensIntFixingRate_le_rensIntFixingRate_of_hasUnitSpanIntBounds`,
  `MILPInstance.satisfiesMinIntFixing_rens_of_mrens_of_hasUnitSpanIntBounds`,
  `exists_mrensIntFixingRate_gt_rensIntFixingRate`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Section 3 (`\label{sec:comp-results}`, lines 181–195).

## Formalization Notes

Statement discrepancy at `paper.tex`, Section 3, lines 192–193
(`arXiv:2408.00718`, 2024-08-01): `exists_mrensIntFixingRate_gt_rensIntFixingRate` exhibits an
exact GMI-cut Lagromory run on a general bounded integer MILP (`0 ≤ x ≤ 2`) where MRENS fixes
`100%` of integer variables while RENS fixes `0%`, whereas
`MILPInstance.mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds` establishes the
claimed inclusion in the binary and unit-span integer regime. See
`README.md#formalization-notes` §2.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### Section 3 SCIP working limits and variable fixing rates -/

section SCIPWorkingLimitsAndFixing

/-- SCIP working limits and minimum variable fixing rates used for RENS and MRENS execution. -/
@[ext] structure SCIPWorkingLimits where
  /-- Maximum number of branch-and-bound nodes solved in the sub-MILP. -/
  solvingNodeLimit : ℕ
  /-- Maximum number of nodes processed without improving the sub-MILP incumbent. -/
  stallingNodeLimit : ℕ
  /-- Minimum fraction of integer variables fixed while constructing the sub-MILP. -/
  minIntFixingRate : ℝ
  /-- Minimum fraction of all variables fixed after presolving the sub-MILP. -/
  minTotalFixingRate : ℝ

/-- Default SCIP RENS/MRENS working limits from Section 3: `5000` solving nodes, `500` stalling
nodes, `50%` minimum integer variable fixing rate, and `25%` minimum total fixing rate. -/
noncomputable def scipDefaultWorkingLimits : SCIPWorkingLimits where
  solvingNodeLimit := 5000; stallingNodeLimit := 500
  minIntFixingRate := 1 / 2; minTotalFixingRate := 1 / 4
lemma scipDefaultWorkingLimits_def : scipDefaultWorkingLimits =
    { solvingNodeLimit := 5000, stallingNodeLimit := 500,
      minIntFixingRate := 1 / 2, minTotalFixingRate := 1 / 4 } := rfl
@[simp, grind =] lemma scipDefaultWorkingLimits_solvingNodeLimit :
    scipDefaultWorkingLimits.solvingNodeLimit = 5000 := rfl
@[simp, grind =] lemma scipDefaultWorkingLimits_stallingNodeLimit :
    scipDefaultWorkingLimits.stallingNodeLimit = 500 := rfl
@[simp, grind =] lemma scipDefaultWorkingLimits_minIntFixingRate :
    scipDefaultWorkingLimits.minIntFixingRate = 1 / 2 := rfl
@[simp, grind =] lemma scipDefaultWorkingLimits_minTotalFixingRate :
    scipDefaultWorkingLimits.minTotalFixingRate = 1 / 4 := rfl

namespace MILPInstance

/-- Integer variables of `Q` fixed by its integer-rounded bounds (`⌈Q.l j⌉ = ⌊Q.u j⌋`). -/
noncomputable def subMILPFixedIntVars {m n : Type*} (Q : MILPInstance m n) : Finset n :=
  @Finset.filter n (fun j ↦ ⌈Q.l j⌉ = ⌊Q.u j⌋) (Classical.decPred _) Q.intVars
lemma subMILPFixedIntVars_def {m n : Type*} (Q : MILPInstance m n) : Q.subMILPFixedIntVars =
    @Finset.filter n (fun j ↦ ⌈Q.l j⌉ = ⌊Q.u j⌋) (Classical.decPred _) Q.intVars := rfl
@[simp, grind =] lemma mem_subMILPFixedIntVars_iff {m n : Type*} {Q : MILPInstance m n} {j : n} :
    j ∈ Q.subMILPFixedIntVars ↔ j ∈ Q.intVars ∧ ⌈Q.l j⌉ = ⌊Q.u j⌋ := by
  simp [subMILPFixedIntVars_def]
/-- `Q.subMILPFixedIntVars` is a subset of `Q.intVars`. -/
theorem subMILPFixedIntVars_subset {m n : Type*} (Q : MILPInstance m n) :
    Q.subMILPFixedIntVars ⊆ Q.intVars := fun _ hj ↦ (mem_subMILPFixedIntVars_iff.mp hj).1
/-- Integer variables fixed in the RENS sub-MILP around `x₀`. -/
noncomputable def rensFixedIntVars {m n : Type*} (P : MILPInstance m n) [DecidableEq n]
    (x₀ : n → ℝ) : Finset n := (P.rensSubMILP x₀).subMILPFixedIntVars
lemma rensFixedIntVars_def {m n : Type*} (P : MILPInstance m n) [DecidableEq n] (x₀ : n → ℝ) :
    P.rensFixedIntVars x₀ = (P.rensSubMILP x₀).subMILPFixedIntVars := rfl
@[simp, grind =] lemma mem_rensFixedIntVars_iff {m n : Type*} {P : MILPInstance m n}
    [DecidableEq n] {x₀ : n → ℝ} {j : n} : j ∈ P.rensFixedIntVars x₀ ↔
      j ∈ P.intVars ∧ ⌈(P.rensSubMILP x₀).l j⌉ = ⌊(P.rensSubMILP x₀).u j⌋ := by
  simp [rensFixedIntVars_def]
/-- `P.rensFixedIntVars x₀` is a subset of `P.intVars`. -/
theorem rensFixedIntVars_subset {m n : Type*} (P : MILPInstance m n) [DecidableEq n]
    (x₀ : n → ℝ) : P.rensFixedIntVars x₀ ⊆ P.intVars :=
  fun _ hj ↦ (mem_rensFixedIntVars_iff.mp hj).1
/-- Integer variables fixed in the MRENS sub-MILP for reference family `refs`. -/
noncomputable def mrensFixedIntVars {m n ι : Type*} (P : MILPInstance m n) [DecidableEq n]
    [Fintype ι] [Nonempty ι] (refs : ι → (n → ℝ)) : Finset n :=
  (P.mrensSubMILP refs).subMILPFixedIntVars
lemma mrensFixedIntVars_def {m n ι : Type*} (P : MILPInstance m n) [DecidableEq n]
    [Fintype ι] [Nonempty ι] (refs : ι → (n → ℝ)) :
    P.mrensFixedIntVars refs = (P.mrensSubMILP refs).subMILPFixedIntVars := rfl
@[simp, grind =] lemma mem_mrensFixedIntVars_iff {m n ι : Type*} {P : MILPInstance m n}
    [DecidableEq n] [Fintype ι] [Nonempty ι] {refs : ι → (n → ℝ)} {j : n} :
    j ∈ P.mrensFixedIntVars refs ↔
      j ∈ P.intVars ∧ ⌈(P.mrensSubMILP refs).l j⌉ = ⌊(P.mrensSubMILP refs).u j⌋ := by
  simp [mrensFixedIntVars_def]
/-- `P.mrensFixedIntVars refs` is a subset of `P.intVars`. -/
theorem mrensFixedIntVars_subset {m n ι : Type*} (P : MILPInstance m n) [DecidableEq n]
    [Fintype ι] [Nonempty ι] (refs : ι → (n → ℝ)) : P.mrensFixedIntVars refs ⊆ P.intVars :=
  fun _ hj ↦ (mem_mrensFixedIntVars_iff.mp hj).1
/-- Any integer variable taking an integral value in an LP-feasible `x₀` belongs to
`P.rensFixedIntVars x₀`. -/
theorem mem_rensFixedIntVars_of_isIntegralAt {m n : Type*} {P : MILPInstance m n} [Fintype n]
    [DecidableEq n] {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀) {j : n} (hj : j ∈ P.intVars)
    (hint : IsIntegralAt x₀ j) : j ∈ P.rensFixedIntVars x₀ := by
  refine mem_rensFixedIntVars_iff.mpr ⟨hj, ?_⟩
  rw [rensSubMILP_l_eq_of_isIntegralAt hx₀ hj hint, rensSubMILP_u_eq_of_isIntegralAt hx₀ hj hint]
  exact (isIntegralAt_iff_floor_eq_ceil.mp hint).symm
/-- When `P.l j` and `P.u j` are integers and `x₀` is LP-feasible, `j ∈ P.rensFixedIntVars x₀`
if and only if `x₀` is integral at `j`. -/
theorem mem_rensFixedIntVars_iff_isIntegralAt {m n : Type*} {P : MILPInstance m n} [Fintype n]
    [DecidableEq n] {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀) {j : n} (hj : j ∈ P.intVars)
    (hlInt : IsIntegralAt P.l j) (huInt : IsIntegralAt P.u j) :
    j ∈ P.rensFixedIntVars x₀ ↔ IsIntegralAt x₀ j := by
  refine ⟨fun hmem ↦ ?_, mem_rensFixedIntVars_of_isIntegralAt hx₀ hj⟩
  have hEq := (mem_rensFixedIntVars_iff.mp hmem).2
  simp only [rensSubMILP_l, rensSubMILP_u, P.rensLower_of_mem x₀ hj, P.rensUpper_of_mem x₀ hj]
    at hEq
  obtain ⟨zl, hzl⟩ := isIntegralAt_iff.mp hlInt; obtain ⟨zu, hzu⟩ := isIntegralAt_iff.mp huInt
  have hlLe : P.l j ≤ (⌊x₀ j⌋ : ℝ) := by
    rw [← hzl]; exact_mod_cast Int.le_floor.mpr (hzl.symm ▸ hx₀.lower_le j)
  have huGe : (⌈x₀ j⌉ : ℝ) ≤ P.u j := by
    rw [← hzu]; exact_mod_cast Int.ceil_le.mpr (hzu.symm ▸ hx₀.le_upper j)
  rw [max_eq_right hlLe, min_eq_right huGe, Int.ceil_intCast, Int.floor_intCast] at hEq
  exact isIntegralAt_iff_floor_eq_ceil.mpr hEq
/-- For a pure-binary MILP and an LP-feasible reference `x₀`, `P.rensFixedIntVars x₀` equals
`Optimization.integralCoords x₀`. -/
theorem isPureBinary_rensFixedIntVars_eq_integralCoords {m n : Type*} {P : MILPInstance m n}
    [Fintype n] [DecidableEq n] (hbin : P.IsPureBinary) {x₀ : n → ℝ} (hx₀ : P.IsLPFeasible x₀) :
    P.rensFixedIntVars x₀ = Optimization.integralCoords x₀ := by
  ext j; rw [Optimization.mem_integralCoords_iff]
  have hjMem : j ∈ P.intVars := hbin.intVars_eq ▸ Finset.mem_univ j
  rw [mem_rensFixedIntVars_iff_isIntegralAt hx₀ hjMem ⟨0, by simp [hbin.l_eq]⟩
    ⟨1, by simp [hbin.u_eq]⟩]
  constructor
  · rintro ⟨z, hz⟩
    have h0 : (0 : ℤ) ≤ z :=
      by exact_mod_cast hz.symm ▸ (by simpa [hbin.l_eq] using hx₀.lower_le j : 0 ≤ x₀ j)
    have h1 : z ≤ 1 :=
      by exact_mod_cast hz.symm ▸ (by simpa [hbin.u_eq] using hx₀.le_upper j : x₀ j ≤ 1)
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
      exact (Optimization.isBinary_iff _).mpr (by simp [hz.symm])
  · intro hbinj; rcases (Optimization.isBinary_iff (x₀ j)).mp hbinj with h0 | h1 <;>
      [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]
/-- Fraction of integer variables fixed (`fixed.card / P.intVars.card`). -/
noncomputable def intFixingRate {m n : Type*} (P : MILPInstance m n) (fixed : Finset n) : ℝ :=
  (fixed.card : ℝ) / (P.intVars.card : ℝ)
lemma intFixingRate_def {m n : Type*} (P : MILPInstance m n) (fixed : Finset n) :
    P.intFixingRate fixed = (fixed.card : ℝ) / (P.intVars.card : ℝ) := rfl
@[simp, grind =] lemma intFixingRate_apply {m n : Type*} (P : MILPInstance m n)
    (fixed : Finset n) : P.intFixingRate fixed = (fixed.card : ℝ) / (P.intVars.card : ℝ) := rfl
/-- The integer variable fixing rate is nonnegative. -/
theorem intFixingRate_nonneg {m n : Type*} (P : MILPInstance m n) (fixed : Finset n) :
    0 ≤ P.intFixingRate fixed := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Any subset `fixed ⊆ P.intVars` of a nonempty integer-variable set has fixing rate at most `1`.
-/
theorem intFixingRate_le_one {m n : Type*} {P : MILPInstance m n} (hne : P.intVars.Nonempty)
    {fixed : Finset n} (hsub : fixed ⊆ P.intVars) : P.intFixingRate fixed ≤ 1 := by
  rw [intFixingRate_apply]
  exact (div_le_one (Nat.cast_pos.mpr hne.card_pos)).mpr
    (by exact_mod_cast Finset.card_le_card hsub)
/-- Monotonicity of `intFixingRate` under set inclusion when `P.intVars` is nonempty. -/
theorem intFixingRate_mono {m n : Type*} {P : MILPInstance m n} (hne : P.intVars.Nonempty)
    {fixed₁ fixed₂ : Finset n} (hsub : fixed₁ ⊆ fixed₂) :
    P.intFixingRate fixed₁ ≤ P.intFixingRate fixed₂ := by
  rw [intFixingRate_apply, intFixingRate_apply,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hne.card_pos)]
  exact_mod_cast Finset.card_le_card hsub
/-- Predicate expressing that `fixed` meets the minimum integer variable fixing threshold of
`limits`. -/
def SatisfiesMinIntFixing {m n : Type*} (limits : SCIPWorkingLimits) (P : MILPInstance m n)
    (fixed : Finset n) : Prop := limits.minIntFixingRate ≤ P.intFixingRate fixed
lemma satisfiesMinIntFixing_def {m n : Type*} (limits : SCIPWorkingLimits) (P : MILPInstance m n)
    (fixed : Finset n) : SatisfiesMinIntFixing limits P fixed =
      (limits.minIntFixingRate ≤ P.intFixingRate fixed) := rfl
@[simp, grind =] lemma satisfiesMinIntFixing_iff {m n : Type*} {limits : SCIPWorkingLimits}
    {P : MILPInstance m n} {fixed : Finset n} :
    SatisfiesMinIntFixing limits P fixed ↔ limits.minIntFixingRate ≤ P.intFixingRate fixed :=
  Iff.rfl
/-- All variables of `Q` fixed by its bounds (`⌈Q.l j⌉ = ⌊Q.u j⌋` on `Q.intVars`, and
`Q.l j = Q.u j` on continuous variables). -/
noncomputable def subMILPFixedVars {m n : Type*} [Fintype n] (Q : MILPInstance m n) : Finset n :=
  @Finset.filter n
    (fun j ↦ (j ∈ Q.intVars ∧ ⌈Q.l j⌉ = ⌊Q.u j⌋) ∨ (j ∉ Q.intVars ∧ Q.l j = Q.u j))
    (Classical.decPred _) Finset.univ
lemma subMILPFixedVars_def {m n : Type*} [Fintype n] (Q : MILPInstance m n) :
    Q.subMILPFixedVars = @Finset.filter n
      (fun j ↦ (j ∈ Q.intVars ∧ ⌈Q.l j⌉ = ⌊Q.u j⌋) ∨ (j ∉ Q.intVars ∧ Q.l j = Q.u j))
      (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_subMILPFixedVars_iff {m n : Type*} [Fintype n] {Q : MILPInstance m n}
    {j : n} : j ∈ Q.subMILPFixedVars ↔
      (j ∈ Q.intVars ∧ ⌈Q.l j⌉ = ⌊Q.u j⌋) ∨ (j ∉ Q.intVars ∧ Q.l j = Q.u j) := by
  simp [subMILPFixedVars_def]
/-- Every fixed integer variable belongs to `Q.subMILPFixedVars`. -/
theorem subMILPFixedIntVars_subset_subMILPFixedVars {m n : Type*} [Fintype n]
    (Q : MILPInstance m n) : Q.subMILPFixedIntVars ⊆ Q.subMILPFixedVars := fun _ hj ↦
  mem_subMILPFixedVars_iff.mpr (Or.inl (mem_subMILPFixedIntVars_iff.mp hj))
/-- Fraction of all variables fixed (`fixed.card / Fintype.card n`). -/
noncomputable def totalFixingRate {m n : Type*} [Fintype n] (_P : MILPInstance m n)
    (fixed : Finset n) : ℝ :=
  (fixed.card : ℝ) / (Fintype.card n : ℝ)
lemma totalFixingRate_def {m n : Type*} [Fintype n] (P : MILPInstance m n) (fixed : Finset n) :
    P.totalFixingRate fixed = (fixed.card : ℝ) / (Fintype.card n : ℝ) := rfl
@[simp, grind =] lemma totalFixingRate_apply {m n : Type*} [Fintype n] (P : MILPInstance m n)
    (fixed : Finset n) : P.totalFixingRate fixed = (fixed.card : ℝ) / (Fintype.card n : ℝ) := rfl
/-- The total variable fixing rate is nonnegative. -/
theorem totalFixingRate_nonneg {m n : Type*} [Fintype n] (P : MILPInstance m n)
    (fixed : Finset n) : 0 ≤ P.totalFixingRate fixed :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- On a nonempty variable space, the total variable fixing rate is at most `1`. -/
theorem totalFixingRate_le_one {m n : Type*} [Fintype n] [Nonempty n] (P : MILPInstance m n)
    (fixed : Finset n) : P.totalFixingRate fixed ≤ 1 := by
  rw [totalFixingRate_apply]
  exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    (by exact_mod_cast Finset.card_le_univ fixed)
/-- Predicate expressing that `fixed` meets the minimum total variable fixing threshold of
`limits`. -/
def SatisfiesMinTotalFixing {m n : Type*} [Fintype n] (limits : SCIPWorkingLimits)
    (P : MILPInstance m n) (fixed : Finset n) : Prop :=
  limits.minTotalFixingRate ≤ P.totalFixingRate fixed
lemma satisfiesMinTotalFixing_def {m n : Type*} [Fintype n] (limits : SCIPWorkingLimits)
    (P : MILPInstance m n) (fixed : Finset n) : SatisfiesMinTotalFixing limits P fixed =
      (limits.minTotalFixingRate ≤ P.totalFixingRate fixed) := rfl
@[simp, grind =] lemma satisfiesMinTotalFixing_iff {m n : Type*} [Fintype n]
    {limits : SCIPWorkingLimits} {P : MILPInstance m n} {fixed : Finset n} :
    SatisfiesMinTotalFixing limits P fixed ↔ limits.minTotalFixingRate ≤ P.totalFixingRate fixed :=
  Iff.rfl
/-- For a pure-binary MILP on a nonempty variable index type and an LP-feasible reference `x₀`,
the RENS integer fixing rate equals `Optimization.integralCoordRate x₀`. -/
theorem isPureBinary_rensIntFixingRate_eq_integralCoordRate {m n : Type*} {P : MILPInstance m n}
    [Fintype n] [Nonempty n] [DecidableEq n] (hbin : P.IsPureBinary) {x₀ : n → ℝ}
    (hx₀ : P.IsLPFeasible x₀) :
    P.intFixingRate (P.rensFixedIntVars x₀) = Optimization.integralCoordRate x₀ := by
  have hPos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [intFixingRate_apply, Optimization.integralCoordRate_apply,
    div_eq_div_iff (by rw [hbin.intVars_eq, Finset.card_univ]; exact hPos.ne') hPos.ne',
    isPureBinary_rensFixedIntVars_eq_integralCoords hbin hx₀, hbin.intVars_eq, Finset.card_univ]

private lemma refMin_eq_l_and_refMax_eq_u_of_spread_ge_one {m n ι : Type*} [Fintype ι]
    [Nonempty ι] {P : MILPInstance m n} (hSpan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) {j : n}
    (hj : j ∈ P.intVars) (hge : 1 ≤ refMax refs j - refMin refs j) :
    refMin refs j = P.l j ∧ refMax refs j = P.u j := by
  have hL := le_refMin fun i ↦ (hBound i j hj).1; have hU := refMax_le fun i ↦ (hBound i j hj).2
  have hS := hSpan j hj; exact ⟨by linarith, by linarith⟩

/-- Under `HasUnitSpanIntBounds` and box bounds on `refs`, every integer variable fixed by MRENS
is also fixed by RENS around any single reference `refs i₀`. -/
theorem mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds {m n ι : Type*}
    {P : MILPInstance m n} [DecidableEq n] [Fintype ι] [Nonempty ι]
    (hSpan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) (i₀ : ι) :
    P.mrensFixedIntVars refs ⊆ P.rensFixedIntVars (refs i₀) := by
  intro j hjMem; obtain ⟨hj, hEq⟩ := mem_mrensFixedIntVars_iff.mp hjMem
  refine mem_rensFixedIntVars_iff.mpr ⟨hj, ?_⟩
  simp only [mrensSubMILP_l, mrensSubMILP_u, P.mrensLower_of_mem refs hj,
    P.mrensUpper_of_mem refs hj] at hEq
  simp only [rensSubMILP_l, rensSubMILP_u, P.rensLower_of_mem (refs i₀) hj,
    P.rensUpper_of_mem (refs i₀) hj]
  set z : ℤ := ⌈max (P.l j) (mrensIntLower refs j : ℝ)⌉
  have hzL : ⌈max (P.l j) (mrensIntLower refs j : ℝ)⌉ = z := rfl
  have hzU : ⌊min (P.u j) (mrensIntUpper refs j : ℝ)⌋ = z := hEq.symm
  have hi₀B := hBound i₀ j hj
  suffices hB : (⌊refs i₀ j⌋ ≤ z ∧ z ≤ ⌈refs i₀ j⌉) ∧
      z ≤ ⌈max (P.l j) (⌊refs i₀ j⌋ : ℝ)⌉ ∧ ⌊min (P.u j) (⌈refs i₀ j⌉ : ℝ)⌋ ≤ z by
    have hC : ⌈max (P.l j) (⌊refs i₀ j⌋ : ℝ)⌉ ≤ z := Int.ceil_le.mpr
      (max_le (le_trans (le_max_left _ _) (hzL ▸ Int.le_ceil _)) (by exact_mod_cast hB.1.1))
    have hF : z ≤ ⌊min (P.u j) (⌈refs i₀ j⌉ : ℝ)⌋ := Int.le_floor.mpr
      (le_min (le_trans (hzU ▸ Int.floor_le _) (min_le_left _ _)) (by exact_mod_cast hB.1.2))
    omega
  rcases lt_or_ge (refMax refs j - refMin refs j) 1 with hlt | hge
  · have hML : (mrensIntLower refs j : ℝ) ≤ (⌊refs i₀ j⌋ : ℝ) := by
      rw [mrensIntLower_of_spread_lt_one hlt]; exact_mod_cast Int.floor_mono (refMin_le refs i₀ j)
    have hMU : (⌈refs i₀ j⌉ : ℝ) ≤ (mrensIntUpper refs j : ℝ) := by
      rw [mrensIntUpper_of_spread_lt_one hlt]; exact_mod_cast Int.ceil_mono (le_refMax refs i₀ j)
    have hLC := hzL ▸ Int.ceil_mono (max_le_max_left (P.l j) hML)
    have hUF := hzU ▸ Int.floor_mono (min_le_min_left (P.u j) hMU)
    rw [mrensIntLower_of_spread_lt_one hlt] at hzL
    rw [mrensIntUpper_of_spread_lt_one hlt] at hzU
    have hGt := (Int.ceil_eq_iff.mp hzL).1; have hLt := (Int.floor_eq_iff.mp hzU).2
    refine ⟨⟨?_, ?_⟩, hLC, hUF⟩
    · by_contra hNot
      have hGe : (z : ℝ) + 1 ≤ refs i₀ j :=
        le_trans (by exact_mod_cast (by omega : z + 1 ≤ ⌊refs i₀ j⌋)) (Int.floor_le (refs i₀ j))
      linarith [le_min (le_trans hGe hi₀B.2)
        (le_trans hGe (le_trans (le_refMax refs i₀ j) (Int.le_ceil _)))]
    · by_contra hNot
      have hLe : refs i₀ j ≤ (z : ℝ) - 1 :=
        le_trans (Int.le_ceil (refs i₀ j)) (by exact_mod_cast (by omega : ⌈refs i₀ j⌉ ≤ z - 1))
      linarith [max_le (le_trans hi₀B.1 hLe)
        (le_trans (Int.floor_le _) (le_trans (refMin_le refs i₀ j) hLe))]
  · obtain ⟨hminEq, hmaxEq⟩ := refMin_eq_l_and_refMax_eq_u_of_spread_ge_one hSpan hBound hj hge
    rw [mrensIntLower_of_spread_ge_one hge, hminEq, max_eq_right (Int.le_ceil _),
      Int.ceil_intCast] at hzL
    rw [mrensIntUpper_of_spread_ge_one hge, hmaxEq, min_eq_right (Int.floor_le _),
      Int.floor_intCast] at hzU
    have hPlGt := (Int.ceil_eq_iff.mp hzL).1; have hPuLt := (Int.floor_eq_iff.mp hzU).2
    have hFlLt : ⌊refs i₀ j⌋ < z + 1 := Int.floor_lt.mpr (by push_cast; linarith [hi₀B.2])
    have hLtCeil : z - 1 < ⌈refs i₀ j⌉ := Int.lt_ceil.mpr (by push_cast; linarith [hi₀B.1])
    exact ⟨⟨by omega, by omega⟩, hzL ▸ Int.ceil_mono (le_max_left _ _),
      hzU ▸ Int.floor_mono (min_le_left _ _)⟩

/-- Under `HasUnitSpanIntBounds` with `P.intVars.Nonempty` and box bounds on `refs`, MRENS fixes
at most as high a fraction of integer variables as RENS around any single reference `refs i₀`. -/
theorem mrensIntFixingRate_le_rensIntFixingRate_of_hasUnitSpanIntBounds {m n ι : Type*}
    {P : MILPInstance m n} [DecidableEq n] [Fintype ι] [Nonempty ι] (hne : P.intVars.Nonempty)
    (hSpan : P.HasUnitSpanIntBounds) {refs : ι → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) (i₀ : ι) :
    P.intFixingRate (P.mrensFixedIntVars refs) ≤ P.intFixingRate (P.rensFixedIntVars (refs i₀)) :=
  intFixingRate_mono hne
    (mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds hSpan hBound i₀)

/-- Under `HasUnitSpanIntBounds` with `P.intVars.Nonempty` and box bounds on `refs`, whenever
MRENS satisfies the minimum integer variable fixing threshold, RENS around any single reference
`refs i₀` also satisfies it. -/
theorem satisfiesMinIntFixing_rens_of_mrens_of_hasUnitSpanIntBounds {m n ι : Type*}
    {limits : SCIPWorkingLimits} {P : MILPInstance m n} [DecidableEq n] [Fintype ι]
    [Nonempty ι] (hne : P.intVars.Nonempty) (hSpan : P.HasUnitSpanIntBounds)
    {refs : ι → (n → ℝ)}
    (hBound : ∀ i, ∀ j ∈ P.intVars, P.l j ≤ refs i j ∧ refs i j ≤ P.u j) (i₀ : ι)
    (hSat : SatisfiesMinIntFixing limits P (P.mrensFixedIntVars refs)) :
    SatisfiesMinIntFixing limits P (P.rensFixedIntVars (refs i₀)) :=
  le_trans hSat
    (mrensIntFixingRate_le_rensIntFixingRate_of_hasUnitSpanIntBounds hne hSpan hBound i₀)

end MILPInstance

end SCIPWorkingLimitsAndFixing

/-! ### Exact GMI-cut counterexample to general-integer fixing monotonicity -/

section FixingCounterexample

private noncomputable def intFixingCounterexampleMILP : MILPInstance (Fin 4) (Fin 2) where
  A := Matrix.of fun i j ↦ match i with
    | 0 => if j = 0 then 2 else 1 | 1 => if j = 0 then 1 else 2
    | 2 => if j = 0 then -2 else -1 | 3 => if j = 0 then -1 else -2
  b := fun i ↦ match i with | 0 => 3 / 2 | 1 => 3 / 2 | 2 => -(9 / 2) | 3 => -(9 / 2)
  c := fun _ ↦ 1; l := 0; u := fun _ ↦ 2; intVars := Finset.univ

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma intFixingCounterexampleMILP_isLPFeasible_iff (x : Fin 2 → ℝ) :
    intFixingCounterexampleMILP.IsLPFeasible x ↔
      (3 / 2 ≤ 2 * x 0 + x 1 ∧ 3 / 2 ≤ x 0 + 2 * x 1 ∧
        -(9 / 2) ≤ -2 * x 0 - x 1 ∧ -(9 / 2) ≤ -x 0 - 2 * x 1) ∧
        (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 2) := by
  rw [MILPInstance.isLPFeasible_iff, Pi.le_def, Pi.le_def, Pi.le_def, forall_fin_four,
    Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [intFixingCounterexampleMILP, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two, Pi.zero_apply]
  norm_num
  constructor <;> rintro ⟨⟨h0, h1, h2, h3⟩, ⟨hl0, hl1⟩, hu0, hu1⟩ <;>
    exact ⟨⟨h0, h1, by linarith, by linarith⟩, ⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩

private lemma intFixingCounterexampleMILP_obj (x : Fin 2 → ℝ) :
    intFixingCounterexampleMILP.obj x = x 0 + x 1 := by
  simp only [intFixingCounterexampleMILP, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_two]
  norm_num

private lemma intFixingCounterexampleMILP_isLPOptimal :
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    intFixingCounterexampleMILP.IsLPOptimal x₀ ∧
      ∀ y, intFixingCounterexampleMILP.IsLPOptimal y → y = x₀ := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hLPOpt : intFixingCounterexampleMILP.IsLPOptimal x₀ :=
    ⟨(intFixingCounterexampleMILP_isLPFeasible_iff x₀).mpr (by dsimp [x₀]; norm_num),
      isMinOn_iff.mpr fun y hy ↦ by
        have hyLP := (intFixingCounterexampleMILP_isLPFeasible_iff y).mp
          (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
        rw [intFixingCounterexampleMILP_obj, intFixingCounterexampleMILP_obj]
        dsimp [x₀]; linarith [hyLP.1.1, hyLP.1.2.1]⟩
  refine ⟨hLPOpt, fun y hyOpt ↦ ?_⟩
  have hyLP := (intFixingCounterexampleMILP_isLPFeasible_iff y).mp hyOpt.isLPFeasible
  have hyLe : intFixingCounterexampleMILP.obj y ≤ intFixingCounterexampleMILP.obj x₀ :=
    hyOpt.obj_le hLPOpt.isLPFeasible
  rw [intFixingCounterexampleMILP_obj, intFixingCounterexampleMILP_obj] at hyLe
  dsimp [x₀] at hyLe
  have hy0 : y 0 = 1 / 2 := by linarith [hyLP.1.1, hyLP.1.2.1]
  have hy1 : y 1 = 1 / 2 := by linarith [hyLP.1.1, hyLP.1.2.1]
  ext j; fin_cases j <;> [simpa [x₀] using hy0; simpa [x₀] using hy1]

/-- For general integer variables (`0 ≤ x ≤ 2`), MRENS along a valid exact GMI-cut Lagromory run
can fix strictly more integer variables (`100%`) than RENS (`0%`), so MRENS satisfies the SCIP
`50%` integer fixing threshold while RENS does not. -/
theorem exists_mrensIntFixingRate_gt_rensIntFixingRate :
    ∃ (P : MILPInstance (Fin 4) (Fin 2)) (run : LagromoryRun (Fin 2) 1),
      run.IsValid P ∧ (∀ y, P.IsLPOptimal y → y = run.iterates 0) ∧
        (∀ s, ((run.steps 0).cuts s).Separates (run.iterates 0)) ∧
        P.feasibleSet.Nonempty ∧
        P.intFixingRate (P.rensFixedIntVars (run.iterates 0)) = 0 ∧
        P.intFixingRate (P.mrensFixedIntVars run.iterates) = 1 ∧
        P.intFixingRate (P.rensFixedIntVars (run.iterates 0)) <
          P.intFixingRate (P.mrensFixedIntVars run.iterates) ∧
        ¬ MILPInstance.SatisfiesMinIntFixing scipDefaultWorkingLimits P
          (P.rensFixedIntVars (run.iterates 0)) ∧
        MILPInstance.SatisfiesMinIntFixing scipDefaultWorkingLimits P
          (P.mrensFixedIntVars run.iterates) := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x₁ : Fin 2 → ℝ := fun _ ↦ 3 / 2
  let cut0 : LinearCut (Fin 2) :=
    gmiRowCut (fun j ↦ if j = 0 then 1 / 3 else 2 / 3)
      (fun j ↦ if j = 0 then 4 / 3 else 2 / 3) (1 / 2) 1 (1 / 2)
  let cut1 : LinearCut (Fin 2) :=
    gmiRowCut (fun j ↦ if j = 0 then 2 / 3 else 1 / 3)
      (fun j ↦ if j = 0 then 2 / 3 else 4 / 3) (1 / 2) 1 (1 / 2)
  let run : LagromoryRun (Fin 2) 1 :=
    { baseSol := x₀
      steps := fun _ ↦
        { numCuts := 2, cuts := fun s ↦ if s = 0 then cut0 else cut1,
          lam := fun s ↦ if s = 0 then 1 / 2 else 1 / 2, sol := x₁ } }
  have hIt0 : run.iterates 0 = x₀ := LagromoryRun.iterates_zero _
  have hIt1 : run.iterates 1 = x₁ := LagromoryRun.iterates_succ _ 0
  obtain ⟨hLPOpt, hx0Unique⟩ := intFixingCounterexampleMILP_isLPOptimal
  have hHalfFrac : ¬ ∃ z : ℤ, (z : ℝ) = 1 / 2 := by
    rintro ⟨z, hz⟩
    have hmul : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 2 * z = 1 := Int.cast_injective hmul; omega
  have hCut0Valid : cut0.IsValidFor intFixingCounterexampleMILP := by
    refine gmiRowCut_isValidFor (j := 0) (by simp [intFixingCounterexampleMILP]) hHalfFrac
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    · have h := (intFixingCounterexampleMILP_isLPFeasible_iff x).mp
        (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
      simp only [dotProduct, Fin.sum_univ_two]; norm_num; linarith [h.1.2.1]
    · have h := (intFixingCounterexampleMILP_isLPFeasible_iff x).mp
        (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
      simp only [dotProduct, Fin.sum_univ_two]; norm_num; linarith [h.1.1]
    · simp only [dotProduct, Fin.sum_univ_two]; norm_num; ring
  have hCut1Valid : cut1.IsValidFor intFixingCounterexampleMILP := by
    refine gmiRowCut_isValidFor (j := 1) (by simp [intFixingCounterexampleMILP]) hHalfFrac
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    · have h := (intFixingCounterexampleMILP_isLPFeasible_iff x).mp
        (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
      simp only [dotProduct, Fin.sum_univ_two]; norm_num; linarith [h.1.1]
    · have h := (intFixingCounterexampleMILP_isLPFeasible_iff x).mp
        (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
      simp only [dotProduct, Fin.sum_univ_two]; norm_num; linarith [h.1.2.1]
    · simp only [dotProduct, Fin.sum_univ_two]; norm_num; ring
  have hSep0 : cut0.Separates x₀ :=
    gmiRowCut_separates hHalfFrac (by simp [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
      (by simp [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
  have hSep1 : cut1.Separates x₀ :=
    gmiRowCut_separates hHalfFrac (by simp [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
      (by simp [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
  have hStep0 : (run.steps 0).IsValid intFixingCounterexampleMILP := by
    refine ⟨(intFixingCounterexampleMILP_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num),
      fun s ↦ by dsimp [run]; fin_cases s <;> [exact hCut0Valid; exact hCut1Valid],
      fun s ↦ by dsimp [run]; fin_cases s <;> norm_num, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hyLP := (intFixingCounterexampleMILP_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
    rw [lagrangianObj_apply, lagrangianObj_apply, intFixingCounterexampleMILP_obj,
      intFixingCounterexampleMILP_obj]
    dsimp [run]
    simp only [Fin.sum_univ_two, cut0, cut1, dotProduct]
    dsimp [x₁]; norm_num; linarith [hyLP.1.2.2.1, hyLP.1.2.2.2]
  let xIP : Fin 2 → ℝ := fun _ ↦ 1
  have hIP : xIP ∈ intFixingCounterexampleMILP.feasibleSet := MILPInstance.mem_feasibleSet_iff.mpr
    ⟨(intFixingCounterexampleMILP_isLPFeasible_iff xIP).mpr (by dsimp [xIP]; norm_num),
      fun _ _ ↦ ⟨1, by simp [xIP]⟩⟩
  have hRensEmpty : intFixingCounterexampleMILP.rensFixedIntVars x₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    have hEq := (MILPInstance.mem_rensFixedIntVars_iff.mp hj).2
    have hjMem : j ∈ intFixingCounterexampleMILP.intVars := by simp [intFixingCounterexampleMILP]
    simp only [MILPInstance.rensSubMILP_l, MILPInstance.rensSubMILP_u,
      intFixingCounterexampleMILP.rensLower_of_mem x₀ hjMem,
      intFixingCounterexampleMILP.rensUpper_of_mem x₀ hjMem] at hEq
    have hfl' : ⌊x₀ j⌋ = 0 := Int.floor_eq_zero_iff.mpr (by dsimp [x₀]; norm_num)
    have hce' : ⌈x₀ j⌉ = 1 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
    have hl0 : intFixingCounterexampleMILP.l j = 0 := rfl
    have hu2 : intFixingCounterexampleMILP.u j = 2 := rfl
    rw [hfl', hce', hl0, hu2] at hEq; norm_num at hEq
  have hMrensUniv : intFixingCounterexampleMILP.mrensFixedIntVars run.iterates = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro j
    have hjMem : j ∈ intFixingCounterexampleMILP.intVars := by simp [intFixingCounterexampleMILP]
    refine MILPInstance.mem_mrensFixedIntVars_iff.mpr ⟨hjMem, ?_⟩
    have hMinEq : refMin run.iterates j = 1 / 2 := le_antisymm
      ((refMin_le run.iterates 0 j).trans (by rw [hIt0]))
      (le_refMin fun i ↦ by fin_cases i <;>
        [simpa [hIt0] using (by dsimp [x₀]; norm_num : (1/2 : ℝ) ≤ x₀ j);
         simpa [hIt1] using (by dsimp [x₁]; norm_num : (1/2 : ℝ) ≤ x₁ j)])
    have hMaxEq : refMax run.iterates j = 3 / 2 := le_antisymm
      (refMax_le fun i ↦ by fin_cases i <;>
        [simpa [hIt0] using (by dsimp [x₀]; norm_num : x₀ j ≤ 3/2);
         simpa [hIt1] using (by dsimp [x₁]; norm_num : x₁ j ≤ 3/2)])
      ((by rw [hIt1] : (3 / 2 : ℝ) ≤ run.iterates 1 j).trans
        (le_refMax run.iterates 1 j))
    have hge : 1 ≤ refMax run.iterates j - refMin run.iterates j := by linarith
    simp only [MILPInstance.mrensSubMILP_l, MILPInstance.mrensSubMILP_u,
      intFixingCounterexampleMILP.mrensLower_of_mem run.iterates hjMem,
      intFixingCounterexampleMILP.mrensUpper_of_mem run.iterates hjMem,
      mrensIntLower_of_spread_ge_one hge, mrensIntUpper_of_spread_ge_one hge, hMinEq, hMaxEq]
    have hce' : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
    have hfl' : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
    have hl0 : intFixingCounterexampleMILP.l j = 0 := rfl
    have hu2 : intFixingCounterexampleMILP.u j = 2 := rfl
    rw [hce', hfl', hl0, hu2]; norm_num
  have hRateRens : intFixingCounterexampleMILP.intFixingRate
      (intFixingCounterexampleMILP.rensFixedIntVars x₀) = 0 := by
    rw [MILPInstance.intFixingRate_apply, hRensEmpty]; simp
  have hRateMrens : intFixingCounterexampleMILP.intFixingRate
      (intFixingCounterexampleMILP.mrensFixedIntVars run.iterates) = 1 := by
    rw [MILPInstance.intFixingRate_apply, hMrensUniv]
    have hintUniv : intFixingCounterexampleMILP.intVars = Finset.univ := rfl
    rw [hintUniv, Finset.card_univ, Fintype.card_fin]; norm_num
  have hRensLt : intFixingCounterexampleMILP.intFixingRate
      (intFixingCounterexampleMILP.rensFixedIntVars (run.iterates 0)) <
      intFixingCounterexampleMILP.intFixingRate
        (intFixingCounterexampleMILP.mrensFixedIntVars run.iterates) := by
    rw [hIt0, hRateRens, hRateMrens]; norm_num
  have hNotSat : ¬ MILPInstance.SatisfiesMinIntFixing scipDefaultWorkingLimits
      intFixingCounterexampleMILP
      (intFixingCounterexampleMILP.rensFixedIntVars (run.iterates 0)) := by
    rw [hIt0, MILPInstance.satisfiesMinIntFixing_iff, hRateRens,
      scipDefaultWorkingLimits_minIntFixingRate]; norm_num
  have hSat : MILPInstance.SatisfiesMinIntFixing scipDefaultWorkingLimits
      intFixingCounterexampleMILP
      (intFixingCounterexampleMILP.mrensFixedIntVars run.iterates) := by
    rw [MILPInstance.satisfiesMinIntFixing_iff, hRateMrens,
      scipDefaultWorkingLimits_minIntFixingRate]; norm_num
  refine ⟨intFixingCounterexampleMILP, run, ⟨hLPOpt, fun t ↦ by fin_cases t; exact hStep0⟩,
    fun y hy ↦ by rw [hIt0]; exact hx0Unique y hy,
    fun s ↦ by dsimp [run]; rw [hIt0]; fin_cases s <;> [exact hSep0; exact hSep1],
    ⟨xIP, hIP⟩, ?_, hRateMrens, hRensLt, hNotSat, hSat⟩
  rw [hIt0, hRateRens]

end FixingCounterexample

end Papers.arxiv_2408_00718
