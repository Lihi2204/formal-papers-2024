module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.TightResolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cut-Based Conflict Analysis Loop and Normalized Binary Reason Forms

This module formalizes the cut-based conflict analysis loop (`Algorithm 1` / `\label{algo:CA}`) and
the normalized binary reason-constraint form (`Assumption 1` / `\label{ass:reasonForm}`) of
Section 4 (`chapters/conflicts01.tex`) of `arXiv:2410.15110v2`:

- `activeUpperVars`, `ReasonForm`, `resMaxAct_eq_sum_activeUpperVars`,
  `propBound_mem_Ioo_of_reasonForm`, `fract_and_post_of_reasonForm`,
  `activeUpperVars_nonempty_of_one_le_rhs`: structural properties of normalized non-tight
  pure-binary reason constraints.
- `negCoefVars`, `complementNodeState`, `normalizeReason`, `normalizeReason_satisfies_iff`,
  `normalizeReason_reasonForm`: without-loss-of-generality reduction of any non-tight pure-binary
  reason propagation to `ReasonForm` via complementation of negative-coefficient coordinates and
  scaling by `|C.a r|⁻¹`.
- `conflict_a_neg_of_reasonForm` and `tightProp_and_resolve_infeasible_of_propBound_eq_one`: bridge
  showing any binary-valid reduced reason with unit `propBound` propagates tightly and resolves any
  conflict into an earlier locally infeasible constraint.
- `infeasStates`, `conflictAnalysisLoop`, `conflictAnalysisSteps`, `conflictAnalysisLoop_of_stop`,
  `conflictAnalysisSteps_le_card`, `conflictAnalysisLoop_valid`,
  `conflictAnalysisLoop_postcondition`: Algorithm 1, global validity, termination within
  `states.card` iterations, and loop postcondition.

## Main declarations

- `Papers.«arxiv-2410.15110».activeUpperVars`, `Papers.«arxiv-2410.15110».ReasonForm`.
- `Papers.«arxiv-2410.15110».negCoefVars`, `Papers.«arxiv-2410.15110».complementNodeState`,
  `Papers.«arxiv-2410.15110».normalizeReason`,
  `Papers.«arxiv-2410.15110».normalizeReason_reasonForm`.
- `Papers.«arxiv-2410.15110».tightProp_and_resolve_infeasible_of_propBound_eq_one`.
- `Papers.«arxiv-2410.15110».infeasStates`, `Papers.«arxiv-2410.15110».conflictAnalysisLoop`,
  `Papers.«arxiv-2410.15110».conflictAnalysisSteps`,
  `Papers.«arxiv-2410.15110».conflictAnalysisLoop_valid`,
  `Papers.«arxiv-2410.15110».conflictAnalysisLoop_postcondition`.

## Source correspondence

Compiled source in `chapters/conflicts01.tex`
(`arXiv:2410.15110v2`):

- `\label{algo:CA}` (lines 220–270): `infeasStates`, `conflictAnalysisLoop`,
  `conflictAnalysisSteps`, `conflictAnalysisLoop_of_stop`, `conflictAnalysisSteps_le_card`,
  `conflictAnalysisLoop_valid`, `conflictAnalysisLoop_postcondition`.
- `\label{ass:reasonForm}` (lines 294–315): `activeUpperVars`, `ReasonForm`,
  `resMaxAct_eq_sum_activeUpperVars`, `propBound_mem_Ioo_of_reasonForm`,
  `fract_and_post_of_reasonForm`, `activeUpperVars_nonempty_of_one_le_rhs`, `negCoefVars`,
  `complementNodeState`, `normalizeReason`, `normalizeReason_satisfies_iff`,
  `normalizeReason_reasonForm`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_coe_max (a b : ℝ) : max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h <;>
    [rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h];
     rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), max_eq_left h]]

private lemma ereal_zero_lt_one : (0 : EReal) < 1 := by
  change ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal); exact EReal.coe_lt_coe_iff.mpr zero_lt_one

private lemma ereal_zero_ne_one : (0 : EReal) ≠ 1 := ne_of_lt ereal_zero_lt_one

private lemma isExtendedBox_zero_one {n : Type*} :
    IsExtendedBox (fun _ : n ↦ (0 : EReal)) (fun _ : n ↦ (1 : EReal)) :=
  isExtendedBox_iff.mpr fun _ ↦ ⟨by norm_num, EReal.coe_ne_top 0, EReal.coe_ne_bot 1⟩

private lemma binaryVec_mem_boundBox_zero_one {n : Type*} {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ boundBox (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) :=
  mem_boundBox_iff.mpr fun j ↦ let h := (isUnitIntervalVec_iff.mp hx.isUnitIntervalVec) j
    ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩

private lemma not_exists_int_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ¬ ∃ z : ℤ, (z : ℝ) = x := by
  rintro ⟨z, rfl⟩; have hz0 : 0 < z := by exact_mod_cast h0
  have hz1 : z < 1 := by exact_mod_cast h1
  omega

/-! ### Normalized non-tight binary reason constraints and WLOG normalization -/

/-- Non-pivot coordinates `P = {j ≠ r : ρ.u j = 1}` whose local upper bound in `ρ` equals `1`. -/
noncomputable def activeUpperVars {n : Type*} [Fintype n] (ρ : NodeState n) (r : n) : Finset n :=
  @Finset.filter n (fun j ↦ ρ.u j = 1) (Classical.decPred _)
    (@Finset.erase n (Classical.decEq n) Finset.univ r)

lemma activeUpperVars_def {n : Type*} [Fintype n] (ρ : NodeState n) (r : n) :
    activeUpperVars ρ r = @Finset.filter n (fun j ↦ ρ.u j = 1) (Classical.decPred _)
      (@Finset.erase n (Classical.decEq n) Finset.univ r) := by
  unfold activeUpperVars; rfl

@[simp] lemma mem_activeUpperVars_iff {n : Type*} [Fintype n] {ρ : NodeState n} {r j : n} :
    j ∈ activeUpperVars ρ r ↔ j ≠ r ∧ ρ.u j = 1 := by simp [activeUpperVars]

/-- Pivot coordinate `r` never belongs to `activeUpperVars ρ r`. -/
lemma notMem_activeUpperVars_self {n : Type*} [Fintype n] (ρ : NodeState n) (r : n) :
    r ∉ activeUpperVars ρ r := by simp

/-- Normalized pure-binary reason constraint `x_r + ∑_{j ≠ r} a_j x_j ≥ rhs` with `C.a r = 1`,
`0 ≤ C.a j` for `j ≠ r`, binary local bounds `ρPre.ℓ j, ρPre.u j ∈ {0, 1}` with `ρPre.ℓ r = 0` and
`ρPre.u r = 1`, propagating `r` from `ρPre` to `ρPost` non-tightly over `Set.univ`. -/
def ReasonForm {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρPre ρPost : NodeState n) (r : n) : Prop :=
  (∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1)) ∧
  ρPre.ℓ r = 0 ∧ ρPre.u r = 1 ∧ C.a r = 1 ∧ (∀ j ≠ r, 0 ≤ C.a j) ∧
  PropagatesStep Set.univ C ρPre ρPost r ∧ ¬ IsTightProp Set.univ C ρPre r

@[simp] lemma reasonForm_iff {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} :
    ReasonForm C ρPre ρPost r ↔
      (∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1)) ∧
      ρPre.ℓ r = 0 ∧ ρPre.u r = 1 ∧ C.a r = 1 ∧ (∀ j ≠ r, 0 ≤ C.a j) ∧
      PropagatesStep Set.univ C ρPre ρPost r ∧ ¬ IsTightProp Set.univ C ρPre r := Iff.rfl

/-- Every coefficient of a constraint in `ReasonForm` is nonnegative. -/
lemma ReasonForm.a_nonneg {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) (j : n) : 0 ≤ C.a j := by
  rcases reasonForm_iff.mp h with ⟨_, _, _, har, haj, _, _⟩
  by_cases hj : j = r <;> [rw [hj, har]; exact haj j hj]; norm_num

/-- Pre-propagation state `ρPre` in `ReasonForm` has a nonempty extended box. -/
lemma ReasonForm.boxPre {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    IsExtendedBox ρPre.ℓ ρPre.u :=
  (propagatesStep_iff.mp (reasonForm_iff.mp h).2.2.2.2.2.1).1

/-- Any non-pivot coordinate outside `activeUpperVars ρPre r` in `ReasonForm` is fixed to `0`. -/
lemma ReasonForm.u_eq_zero_of_notMem {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r j : n} (h : ReasonForm C ρPre ρPost r)
    (hjr : j ≠ r) (hj : j ∉ activeUpperVars ρPre r) : ρPre.u j = 0 ∧ ρPre.ℓ j = 0 := by
  rcases reasonForm_iff.mp h with ⟨hbin, _, _, _, _, hprop, _⟩
  have hlu := (isExtendedBox_iff.mp (propagatesStep_iff.mp hprop).1 j).1
  have hu0 : ρPre.u j = 0 :=
    (hbin j).2.resolve_right fun hu1 ↦ hj (mem_activeUpperVars_iff.mpr ⟨hjr, hu1⟩)
  rw [hu0] at hlu
  rcases (hbin j).1 with hℓ0 | hℓ1
  · exact ⟨hu0, hℓ0⟩
  · rw [hℓ1] at hlu; linarith [EReal.coe_le_coe_iff.mp hlu]

/-- Residual maximal activity of any constraint `D` supported nonnegatively on a subset `S` of
`activeUpperVars ρPre r` under `ReasonForm`. -/
lemma resMaxAct_eq_of_support_in_activeUpperVars {n : Type*} [Fintype n]
    {C D : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (h : ReasonForm C ρPre ρPost r) (S : Finset n) (hS : S ⊆ activeUpperVars ρPre r)
    (hnn : ∀ j ∈ S, 0 ≤ D.a j) (hzero : ∀ j ∈ activeUpperVars ρPre r, j ∉ S → D.a j = 0) :
    resMaxAct D ρPre r = ((∑ j ∈ S, D.a j : ℝ) : EReal) := by
  classical
  have hsub : S ⊆ Finset.univ.erase r := fun j hj ↦
    Finset.mem_erase.mpr ⟨(mem_activeUpperVars_iff.mp (hS hj)).1, Finset.mem_univ j⟩
  rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum, ← Finset.sum_sdiff hsub]
  have h0 : ∑ j ∈ Finset.univ.erase r \ S, termMaxAct (D.a j) (ρPre.ℓ j) (ρPre.u j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_sdiff.mp hj with ⟨her, hnotS⟩
      by_cases hjP : j ∈ activeUpperVars ρPre r
      · rw [hzero j hjP hnotS, termMaxAct_zero]
      · rcases h.u_eq_zero_of_notMem (Finset.ne_of_mem_erase her) hjP with ⟨hu0, hℓ0⟩
        rw [hu0, hℓ0, termMaxAct_def]; simp
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlu := (isExtendedBox_iff.mp h.boxPre j).1
  rcases eq_or_lt_of_le (hnn j hj) with ha0 | hapos
  · simp [← ha0]
  · rw [termMaxAct_of_pos hapos hlu, (mem_activeUpperVars_iff.mp (hS hj)).2, mul_one]

/-- Under `ReasonForm C ρPre ρPost r`, `(resMaxAct C ρPre r).toReal` equals
`∑ j ∈ activeUpperVars ρPre r, C.a j` and `propBound C ρPre r` equals
`C.rhs - ∑ j ∈ activeUpperVars ρPre r, C.a j`. -/
theorem resMaxAct_eq_sum_activeUpperVars {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    (resMaxAct C ρPre r).toReal = ∑ j ∈ activeUpperVars ρPre r, C.a j ∧
      propBound C ρPre r = C.rhs - ∑ j ∈ activeUpperVars ρPre r, C.a j := by
  have htr : (resMaxAct C ρPre r).toReal = ∑ j ∈ activeUpperVars ρPre r, C.a j := by
    rw [resMaxAct_eq_of_support_in_activeUpperVars h (activeUpperVars ρPre r) Finset.Subset.rfl
      (fun j _ ↦ h.a_nonneg j) (fun _ hj hnot ↦ False.elim (hnot hj)), EReal.toReal_coe]
  exact ⟨htr, by rw [propBound_def, htr, (reasonForm_iff.mp h).2.2.2.1, div_one]⟩

/-- Non-tight propagation of `x_r` by a constraint in `ReasonForm C ρPre ρPost r` forces
`0 < propBound C ρPre r ∧ propBound C ρPre r < 1`. -/
theorem propBound_mem_Ioo_of_reasonForm {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    0 < propBound C ρPre r ∧ propBound C ρPre r < 1 := by
  rcases reasonForm_iff.mp h with ⟨_, hℓr, hur, har, _, hprop, hntight⟩
  rcases propagatesStep_iff.mp hprop with ⟨hbox, _, hfeas, _, _, hstep⟩
  have hpos_branch : ρPre.ℓ r < (deducedLower Set.univ C ρPre r : EReal) :=
    hstep.elim (fun s ↦ s.2.1) (fun s ↦ by linarith)
  rw [hℓr, deducedLower_of_mem C ρPre (Set.mem_univ r)] at hpos_branch
  have hpb_pos : 0 < propBound C ρPre r :=
    Int.ceil_pos.mp (by exact_mod_cast EReal.coe_lt_coe_iff.mp hpos_branch)
  have hcoe := resMaxAct_eq_of_support_in_activeUpperVars h (activeUpperVars ρPre r)
    Finset.Subset.rfl (fun j _ ↦ h.a_nonneg j) (fun _ hj hnot ↦ False.elim (hnot hj))
  have hfeasR : C.rhs ≤ 1 + ∑ j ∈ activeUpperVars ρPre r, C.a j := by
    have hf := isFeasible_iff.mp hfeas
    rw [maxAct_eq_term_add_resMaxAct C ρPre r,
      termMaxAct_of_pos (by linarith : 0 < C.a r) (isExtendedBox_iff.mp hbox r).1, har, hur, hcoe,
      mul_one, ← EReal.coe_add] at hf
    exact EReal.coe_le_coe_iff.mp hf
  exact ⟨hpb_pos, lt_of_le_of_ne (by linarith [(resMaxAct_eq_sum_activeUpperVars h).2])
    fun heq1 ↦ hntight (isTightProp_iff.mpr (Or.inr ⟨1, by simp [heq1]⟩))⟩

/-- Under `ReasonForm C ρPre ρPost r`, `Int.fract (propBound C ρPre r) = propBound C ρPre r`,
`0 < Int.fract (propBound C ρPre r)`, `⌈propBound C ρPre r⌉ = 1`, and `ρPost` fixes `r` to `1`. -/
theorem fract_and_post_of_reasonForm {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    Int.fract (propBound C ρPre r) = propBound C ρPre r ∧
      0 < Int.fract (propBound C ρPre r) ∧
      ⌈propBound C ρPre r⌉ = 1 ∧ ρPost.ℓ r = 1 ∧ ρPost.u r = 1 := by
  rcases propBound_mem_Ioo_of_reasonForm h with ⟨h0, h1⟩
  have hfl : ⌊propBound C ρPre r⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simp [le_of_lt h0], by simpa using h1⟩
  have hfr : Int.fract (propBound C ρPre r) = propBound C ρPre r := by rw [Int.fract, hfl]; simp
  have hcl : ⌈propBound C ρPre r⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by simpa using h0, by simp [le_of_lt h1]⟩
  rcases reasonForm_iff.mp h with ⟨_, _, hur, har, _, hprop, _⟩
  rcases (propagatesStep_iff.mp hprop).2.2.2.2.2 with ⟨_, _, hpostℓ, hpostu⟩ | ⟨haneg, _, _, _⟩
  · rw [deducedLower_of_mem C ρPre (Set.mem_univ r), hcl] at hpostℓ
    exact ⟨hfr, by rw [hfr]; exact h0, hcl, by simpa using hpostℓ, hpostu.trans hur⟩
  · linarith

/-- Under `ReasonForm C ρPre ρPost r`, whenever `1 ≤ C.rhs`, `activeUpperVars ρPre r` is
nonempty. -/
theorem activeUpperVars_nonempty_of_one_le_rhs {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) (hrhs : 1 ≤ C.rhs) :
    (activeUpperVars ρPre r).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hpb := (resMaxAct_eq_sum_activeUpperVars h).2
  rw [hemp, Finset.sum_empty, sub_zero] at hpb; linarith [(propBound_mem_Ioo_of_reasonForm h).2]

/-- Set `{j | C.a j < 0}` of variables with negative coefficients in `C`. -/
noncomputable def negCoefVars {n : Type*} [Fintype n] (C : LinearConstraint n) : Finset n :=
  @Finset.filter n (fun j ↦ C.a j < 0) (Classical.decPred _) Finset.univ

lemma negCoefVars_def {n : Type*} [Fintype n] (C : LinearConstraint n) :
    negCoefVars C = @Finset.filter n (fun j ↦ C.a j < 0) (Classical.decPred _) Finset.univ := by
  unfold negCoefVars; rfl

@[simp] lemma mem_negCoefVars_iff {n : Type*} [Fintype n] {C : LinearConstraint n} {j : n} :
    j ∈ negCoefVars C ↔ C.a j < 0 := by simp [negCoefVars]

/-- Complemented `{0, 1}` node state swapping `[0, 0] ↔ [1, 1]` on coordinates in `P` while
preserving `[0, 1]`. -/
noncomputable def complementNodeState {n : Type*} (P : Finset n) (ρ : NodeState n) :
    NodeState n where
  ℓ := fun j ↦
    @ite EReal (j ∈ P) (Classical.propDecidable (j ∈ P))
      (@ite EReal (ρ.u j = 1) (Classical.propDecidable (ρ.u j = 1)) 0 1) (ρ.ℓ j)
  u := fun j ↦
    @ite EReal (j ∈ P) (Classical.propDecidable (j ∈ P))
      (@ite EReal (ρ.ℓ j = 1) (Classical.propDecidable (ρ.ℓ j = 1)) 0 1) (ρ.u j)
  varidx := ρ.varidx
  reason := none

@[simp] lemma complementNodeState_ℓ_of_mem {n : Type*} {P : Finset n} (ρ : NodeState n) {j : n}
    (hj : j ∈ P) :
    (complementNodeState P ρ).ℓ j =
      @ite EReal (ρ.u j = 1) (Classical.propDecidable (ρ.u j = 1)) 0 1 := by
  simp [complementNodeState, hj]

@[simp] lemma complementNodeState_ℓ_of_notMem {n : Type*} {P : Finset n} (ρ : NodeState n) {j : n}
    (hj : j ∉ P) : (complementNodeState P ρ).ℓ j = ρ.ℓ j := by
  simp [complementNodeState, hj]

@[simp] lemma complementNodeState_u_of_mem {n : Type*} {P : Finset n} (ρ : NodeState n) {j : n}
    (hj : j ∈ P) :
    (complementNodeState P ρ).u j =
      @ite EReal (ρ.ℓ j = 1) (Classical.propDecidable (ρ.ℓ j = 1)) 0 1 := by
  simp [complementNodeState, hj]

@[simp] lemma complementNodeState_u_of_notMem {n : Type*} {P : Finset n} (ρ : NodeState n) {j : n}
    (hj : j ∉ P) : (complementNodeState P ρ).u j = ρ.u j := by
  simp [complementNodeState, hj]

/-- Complemented node state preserves `{0, 1}` coordinate bounds and `IsExtendedBox`. -/
theorem complementNodeState_isExtendedBox {n : Type*} {P : Finset n} {ρ : NodeState n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hbds : ∀ j, (ρ.ℓ j = 0 ∨ ρ.ℓ j = 1) ∧ (ρ.u j = 0 ∨ ρ.u j = 1)) :
    (∀ j, ((complementNodeState P ρ).ℓ j = 0 ∨ (complementNodeState P ρ).ℓ j = 1) ∧
      ((complementNodeState P ρ).u j = 0 ∨ (complementNodeState P ρ).u j = 1)) ∧
    IsExtendedBox (complementNodeState P ρ).ℓ (complementNodeState P ρ).u := by
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  have hbin : ∀ j, ((complementNodeState P ρ).ℓ j = 0 ∨ (complementNodeState P ρ).ℓ j = 1) ∧
      ((complementNodeState P ρ).u j = 0 ∨ (complementNodeState P ρ).u j = 1) := fun j ↦ by
    by_cases hj : j ∈ P
    · simp only [complementNodeState_ℓ_of_mem _ hj, complementNodeState_u_of_mem _ hj]
      constructor <;> split_ifs <;> simp
    · simp only [complementNodeState_ℓ_of_notMem _ hj, complementNodeState_u_of_notMem _ hj]
      exact hbds j
  refine ⟨hbin, isExtendedBox_iff.mpr fun j ↦ ?_⟩
  by_cases hj : j ∈ P
  · have hlu := (isExtendedBox_iff.mp hbox j).1
    simp only [complementNodeState_ℓ_of_mem _ hj, complementNodeState_u_of_mem _ hj]
    rcases hbds j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · rw [hℓ0, hu0]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte]
      exact ⟨le_rfl, h1t, h1b⟩
    · rw [hℓ0, hu1]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte]
      exact ⟨EReal.coe_le_coe_iff.mpr zero_le_one, EReal.coe_ne_top 0, h1b⟩
    · rw [hℓ1, hu0] at hlu; exact False.elim (not_lt_of_ge hlu ereal_zero_lt_one)
    · rw [hℓ1, hu1]; simp only [↓reduceIte]
      exact ⟨le_rfl, EReal.coe_ne_top 0, EReal.coe_ne_bot 0⟩
  · rw [complementNodeState_ℓ_of_notMem _ hj, complementNodeState_u_of_notMem _ hj]
    exact isExtendedBox_iff.mp hbox j

/-- Normalization of `C` with respect to pivot `r`, complementing `negCoefVars C` relative to upper
bound `1` and scaling by `|C.a r|⁻¹`. -/
noncomputable def normalizeReason {n : Type*} [Fintype n] (C : LinearConstraint n) (r : n) :
    LinearConstraint n :=
  (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) C).scale |C.a r|⁻¹

lemma normalizeReason_def {n : Type*} [Fintype n] (C : LinearConstraint n) (r : n) :
    normalizeReason C r =
      (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) C).scale |C.a r|⁻¹ := by
  unfold normalizeReason; rfl

/-- When `C.a r ≠ 0`, `normalizeReason C r` has unit coefficient on `r`, nonnegative coefficients
everywhere, and lossless equivalence with `C` under `complementVec (negCoefVars C) 1`. -/
theorem normalizeReason_satisfies_iff {n : Type*} [Fintype n] {C : LinearConstraint n} {r : n}
    (har : C.a r ≠ 0) :
    (normalizeReason C r).a r = 1 ∧ (∀ j, 0 ≤ (normalizeReason C r).a j) ∧
      ∀ x : n → ℝ,
        (normalizeReason C r).Satisfies (complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) x) ↔
          C.Satisfies x := by
  classical
  have habs_pos : 0 < |C.a r| := abs_pos.mpr har
  have ha_abs : ∀ j, (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) C).a j = |C.a j| := fun j ↦ by
    by_cases hj : C.a j < 0
    · rw [complementSet_a_of_mem _ _ (mem_negCoefVars_iff.mpr hj), abs_of_neg hj]
    · rw [complementSet_a_of_notMem _ _ (by simpa using hj), abs_of_nonneg (not_lt.mp hj)]
  refine ⟨by simp [normalizeReason, ha_abs r, inv_mul_cancel₀ (ne_of_gt habs_pos)],
    fun j ↦ by simp only [normalizeReason, LinearConstraint.scale_a, ha_abs j]; positivity,
    fun x ↦ ?_⟩
  let C' := complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) C
  let y := complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) x
  rw [← complementSet_satisfies_iff (negCoefVars C) (fun _ ↦ (1 : ℝ)) C x,
    normalizeReason_def, LinearConstraint.satisfies_iff, LinearConstraint.satisfies_iff,
    LinearConstraint.scale_rhs,
    show (C'.scale |C.a r|⁻¹).a ⬝ᵥ y = |C.a r|⁻¹ * (C'.a ⬝ᵥ y) by
      simp only [dotProduct, LinearConstraint.scale_a, mul_assoc, ← Finset.mul_sum]]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr habs_pos)

private lemma resMaxAct_real_of_binBounds {n : Type*} [Fintype n] {ρ : NodeState n}
    (hbds : ∀ j, (ρ.ℓ j = 0 ∨ ρ.ℓ j = 1) ∧ (ρ.u j = 0 ∨ ρ.u j = 1))
    (D : LinearConstraint n) (r : n) :
    resMaxAct D ρ r = (((resMaxAct D ρ r).toReal : ℝ) : EReal) ∧ resMaxAct D ρ r < ⊤ := by
  classical
  have hterm : ∀ j, ∃ t : ℝ, termMaxAct (D.a j) (ρ.ℓ j) (ρ.u j) = (t : EReal) := fun j ↦ by
    rcases hbds j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · exact ⟨0, by rw [hℓ0, hu0, termMaxAct_def]; simp⟩
    · exact ⟨max 0 (D.a j), by
        rw [hℓ0, hu1, termMaxAct_def, mul_zero, mul_one]; exact ereal_coe_max _ _⟩
    · exact ⟨max (D.a j) 0, by
        rw [hℓ1, hu0, termMaxAct_def, mul_one, mul_zero]; exact ereal_coe_max _ _⟩
    · exact ⟨D.a j, by rw [hℓ1, hu1, termMaxAct_def]; simp⟩
  choose t ht using hterm
  have hsum : resMaxAct D ρ r = ((∑ j ∈ Finset.univ.erase r, t j : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun j _ ↦ ht j
  rw [hsum, EReal.toReal_coe]; exact ⟨rfl, EReal.coe_lt_top _⟩

private lemma termMaxAct_complement_eq {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hbds : ∀ j, (ρ.ℓ j = 0 ∨ ρ.ℓ j = 1) ∧ (ρ.u j = 0 ∨ ρ.u j = 1)) (j : n) :
    @ite ℝ (j ∈ negCoefVars C) (Classical.propDecidable _) (C.a j) 0 +
      (termMaxAct |C.a j| ((complementNodeState (negCoefVars C) ρ).ℓ j)
        ((complementNodeState (negCoefVars C) ρ).u j)).toReal =
      (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal := by
  by_cases hj : j ∈ negCoefVars C
  · have ha_neg : C.a j < 0 := mem_negCoefVars_iff.mp hj
    have ha_pos : 0 < |C.a j| := abs_pos.mpr (ne_of_lt ha_neg)
    have hlu := (isExtendedBox_iff.mp hbox j).1
    simp only [hj, ↓reduceIte, complementNodeState_ℓ_of_mem _ hj,
      complementNodeState_u_of_mem _ hj]
    rcases hbds j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · rw [hℓ0, hu0]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte,
        termMaxAct_of_pos ha_pos (le_rfl : (1 : EReal) ≤ 1),
        termMaxAct_of_neg ha_neg (le_rfl : (0 : EReal) ≤ 0)]
      simp [abs_of_neg ha_neg]
    · rw [hℓ0, hu1]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte,
        termMaxAct_of_pos ha_pos (by norm_num : (0 : EReal) ≤ 1),
        termMaxAct_of_neg ha_neg (by norm_num : (0 : EReal) ≤ 1)]
      simp [abs_of_neg ha_neg]
    · rw [hℓ1, hu0] at hlu; exact False.elim (not_lt_of_ge hlu ereal_zero_lt_one)
    · rw [hℓ1, hu1]; simp only [↓reduceIte, termMaxAct_of_pos ha_pos le_rfl,
        termMaxAct_of_neg ha_neg (le_rfl : (1 : EReal) ≤ 1)]
      simp
  · have ha_nn : 0 ≤ C.a j := not_lt.mp (by simpa using hj)
    simp only [hj, ↓reduceIte, zero_add, complementNodeState_ℓ_of_notMem _ hj,
      complementNodeState_u_of_notMem _ hj, abs_of_nonneg ha_nn]

/-- Rigorous WLOG justification of `Assumption 1` (`\label{ass:reasonForm}`): any pure-binary
constraint `C` propagating `r` non-tightly from `ρPre` to `ρPost` (on `{0, 1}` bounds) transforms
under `normalizeReason C r` and `complementNodeState (negCoefVars C)` into `ReasonForm`. -/
theorem normalizeReason_reasonForm {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n}
    (hbds : ∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1))
    (hprop : PropagatesStep Set.univ C ρPre ρPost r)
    (hntight : ¬ IsTightProp Set.univ C ρPre r) :
    ReasonForm (normalizeReason C r) (complementNodeState (negCoefVars C) ρPre)
      (complementNodeState (negCoefVars C) ρPost) r := by
  classical
  let P := negCoefVars C
  let C' := normalizeReason C r
  let ρ₁ := complementNodeState P ρPre
  let ρ₂ := complementNodeState P ρPost
  rcases propagatesStep_iff.mp hprop with ⟨hboxPre, hboxPost, hfeas, hres_lt, hsame, hdir⟩
  have hne0 : C.a r ≠ 0 := by rcases hdir with ⟨hp, _⟩ | ⟨hn, _⟩ <;> linarith
  rcases normalizeReason_satisfies_iff hne0 with ⟨har', ha_nn', _⟩
  have hr_pre : ρPre.ℓ r = 0 ∧ ρPre.u r = 1 := by
    have hluPost := (isExtendedBox_iff.mp hboxPost r).1
    have hlt_lu : ρPre.ℓ r < ρPre.u r := by
      rcases hdir with ⟨_, hlt, hpostℓ, hpostu⟩ | ⟨_, hlt, hpostu, hpostℓ⟩
      · exact lt_of_lt_of_le hlt (by rw [← hpostℓ, ← hpostu]; exact hluPost)
      · exact lt_of_le_of_lt (by rw [← hpostℓ, ← hpostu]; exact hluPost) hlt
    rcases hbds r with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · exact ⟨hℓ0, False.elim (lt_irrefl _ (by rwa [hℓ0, hu0] at hlt_lu))⟩
    · exact ⟨hℓ0, hu1⟩
    · rw [hℓ1, hu0] at hlt_lu; exact False.elim (not_lt_of_gt hlt_lu ereal_zero_lt_one)
    · rw [hℓ1, hu1] at hlt_lu; exact False.elim (lt_irrefl _ hlt_lu)
  rcases resMaxAct_real_of_binBounds hbds C r with ⟨hR_coe, _⟩
  let R := (resMaxAct C ρPre r).toReal
  have hpb_Ioo : 0 < propBound C ρPre r ∧ propBound C ρPre r < 1 := by
    have hnt_eq : ∀ z : ℤ, (z : ℝ) ≠ propBound C ρPre r := fun z hz ↦
      hntight (isTightProp_iff.mpr (Or.inr ⟨z, hz⟩))
    rcases hdir with ⟨hpos, hlt, _, _⟩ | ⟨hneg, hlt, _, _⟩
    · rw [hr_pre.1, deducedLower_of_mem _ _ (Set.mem_univ r)] at hlt
      have h0 : 0 < propBound C ρPre r :=
        Int.ceil_pos.mp (by exact_mod_cast EReal.coe_lt_coe_iff.mp hlt)
      have hle : propBound C ρPre r ≤ 1 := by
        have hf := isFeasible_iff.mp hfeas
        rw [maxAct_eq_term_add_resMaxAct C ρPre r,
          termMaxAct_of_pos hpos (isExtendedBox_iff.mp hboxPre r).1, hr_pre.2, hR_coe, mul_one,
          ← EReal.coe_add] at hf
        rw [propBound_def, div_le_one hpos]; linarith [EReal.coe_le_coe_iff.mp hf]
      exact ⟨h0, lt_of_le_of_ne hle (by simpa using (hnt_eq 1).symm)⟩
    · rw [hr_pre.2, deducedUpper_of_mem _ _ (Set.mem_univ r)] at hlt
      have hfl_lt : ⌊propBound C ρPre r⌋ < 1 := by exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
      have h1 : propBound C ρPre r < 1 := by
        have hfl_le : (⌊propBound C ρPre r⌋ : ℝ) ≤ 0 :=
          by exact_mod_cast Int.le_of_lt_add_one hfl_lt
        linarith [Int.lt_floor_add_one (propBound C ρPre r)]
      have hge : 0 ≤ propBound C ρPre r := by
        have hf := isFeasible_iff.mp hfeas
        rw [maxAct_eq_term_add_resMaxAct C ρPre r,
          termMaxAct_of_neg hneg (isExtendedBox_iff.mp hboxPre r).1, hr_pre.1, hR_coe, mul_zero,
          zero_add] at hf
        rw [propBound_def, le_div_iff_of_neg hneg, zero_mul]
        linarith [EReal.coe_le_coe_iff.mp hf]
      exact ⟨lt_of_le_of_ne hge (by simpa using hnt_eq 0), h1⟩
  have hr_post : ρ₂.ℓ r = 1 ∧ ρ₂.u r = 1 := by
    have hfl : ⌊propBound C ρPre r⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simp [le_of_lt hpb_Ioo.1], by simpa using hpb_Ioo.2⟩
    have hcl : ⌈propBound C ρPre r⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by simpa using hpb_Ioo.1, by simp [le_of_lt hpb_Ioo.2]⟩
    rcases hdir with ⟨_, _, hpostℓ, hpostu⟩ | ⟨hneg, _, hpostu, hpostℓ⟩
    · have hrnP : r ∉ P := by simp [P]; linarith
      rw [deducedLower_of_mem _ _ (Set.mem_univ r), hcl] at hpostℓ
      rw [complementNodeState_ℓ_of_notMem _ hrnP, complementNodeState_u_of_notMem _ hrnP,
        hpostℓ, hpostu, hr_pre.2]; norm_num
    · have hrP : r ∈ P := mem_negCoefVars_iff.mpr hneg
      rw [deducedUpper_of_mem _ _ (Set.mem_univ r), hfl] at hpostu
      rw [complementNodeState_ℓ_of_mem _ hrP, complementNodeState_u_of_mem _ hrP, hpostu, hpostℓ,
        hr_pre.1]; simp
  rcases complementNodeState_isExtendedBox (P := P) hboxPre hbds with ⟨hbin₁, hbox₁⟩
  rcases resMaxAct_real_of_binBounds hbin₁ C' r with ⟨hR'_coe, hR'_lt⟩
  have hρ₁r : ρ₁.ℓ r = 0 ∧ ρ₁.u r = 1 := by
    by_cases hrP : r ∈ P
    · simp [ρ₁, hrP, hr_pre.1, hr_pre.2]
    · simp [ρ₁, hrP, hr_pre.1, hr_pre.2]
  have hres'_sum : |C.a r| * (resMaxAct C' ρ₁ r).toReal +
      ∑ j ∈ Finset.univ.erase r, @ite ℝ (j ∈ P) (Classical.propDecidable _) (C.a j) 0 = R := by
    have hterm'_eq : ∀ j, |C.a r| * (termMaxAct (C'.a j) (ρ₁.ℓ j) (ρ₁.u j)).toReal =
        (termMaxAct |C.a j| (ρ₁.ℓ j) (ρ₁.u j)).toReal := fun j ↦ by
      have ha_eq : C'.a j = |C.a r|⁻¹ * |C.a j| := by
        dsimp only [C']
        by_cases hj : j ∈ P
        · have ha_neg : C.a j < 0 := mem_negCoefVars_iff.mp hj
          rw [normalizeReason_def, LinearConstraint.scale_a, complementSet_a_of_mem _ _ hj,
            abs_of_neg ha_neg]
        · have ha_nn : 0 ≤ C.a j := not_lt.mp (by simpa [P] using hj)
          rw [normalizeReason_def, LinearConstraint.scale_a, complementSet_a_of_notMem _ _ hj,
            abs_of_nonneg ha_nn]
      rw [ha_eq, termMaxAct_def, termMaxAct_def, EReal.coe_mul, mul_assoc, mul_assoc]
      have hinv : 0 < |C.a r|⁻¹ := inv_pos.mpr (abs_pos.mpr hne0)
      let invr : ℝ := |C.a r|⁻¹
      let abj : ℝ := |C.a j|
      have hmax : max ((invr : EReal) * ((abj : EReal) * ρ₁.ℓ j))
            ((invr : EReal) * ((abj : EReal) * ρ₁.u j)) =
          (invr : EReal) * max ((abj : EReal) * ρ₁.ℓ j) ((abj : EReal) * ρ₁.u j) := by
        rcases le_or_gt ((abj : EReal) * ρ₁.ℓ j) ((abj : EReal) * ρ₁.u j) with h | h
        · rw [max_eq_right h, max_eq_right]
          exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (le_of_lt hinv))
        · rw [max_eq_left (le_of_lt h), max_eq_left]
          exact mul_le_mul_of_nonneg_left (le_of_lt h) (EReal.coe_nonneg.mpr (le_of_lt hinv))
      rw [hmax, EReal.toReal_mul, EReal.toReal_coe, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (abs_pos.mpr hne0)), one_mul]
    have hR'_terms : (resMaxAct C' ρ₁ r).toReal =
        ∑ j ∈ Finset.univ.erase r, (termMaxAct (C'.a j) (ρ₁.ℓ j) (ρ₁.u j)).toReal := by
      have hnb : ∀ j ∈ Finset.univ.erase r, termMaxAct (C'.a j) (ρ₁.ℓ j) (ρ₁.u j) ≠ ⊥ :=
        fun j _ ↦ let ⟨hl, ht, hb⟩ := isExtendedBox_iff.mp hbox₁ j; termMaxAct_ne_bot _ hl ht hb
      have hnt : ∀ j ∈ Finset.univ.erase r, termMaxAct (C'.a j) (ρ₁.ℓ j) (ρ₁.u j) ≠ ⊤ :=
        fun j _ ↦ by
          rcases hbin₁ j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩ <;>
            [rw [hℓ0, hu0]; rw [hℓ0, hu1]; rw [hℓ1, hu0]; rw [hℓ1, hu1]] <;>
            simp [termMaxAct_def]
      have hE : resMaxAct C' ρ₁ r =
          ((∑ j ∈ Finset.univ.erase r, (termMaxAct (C'.a j) (ρ₁.ℓ j) (ρ₁.u j)).toReal : ℝ) :
            EReal) := by
        rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum]
        exact Finset.sum_congr rfl fun j hj ↦ (EReal.coe_toReal (hnt j hj) (hnb j hj)).symm
      rw [hE, EReal.toReal_coe]
    have hR_terms : R =
        ∑ j ∈ Finset.univ.erase r, (termMaxAct (C.a j) (ρPre.ℓ j) (ρPre.u j)).toReal := by
      have hnb : ∀ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρPre.ℓ j) (ρPre.u j) ≠ ⊥ :=
        fun j _ ↦ let ⟨hl, ht, hb⟩ := isExtendedBox_iff.mp hboxPre j; termMaxAct_ne_bot _ hl ht hb
      have hnt : ∀ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρPre.ℓ j) (ρPre.u j) ≠ ⊤ :=
        fun j _ ↦ by
          rcases hbds j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩ <;>
            [rw [hℓ0, hu0]; rw [hℓ0, hu1]; rw [hℓ1, hu0]; rw [hℓ1, hu1]] <;>
            simp [termMaxAct_def]
      have hE : resMaxAct C ρPre r =
          ((∑ j ∈ Finset.univ.erase r,
            (termMaxAct (C.a j) (ρPre.ℓ j) (ρPre.u j)).toReal : ℝ) : EReal) := by
        rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum]
        exact Finset.sum_congr rfl fun j hj ↦ (EReal.coe_toReal (hnt j hj) (hnb j hj)).symm
      rw [show R = (resMaxAct C ρPre r).toReal from rfl, hE, EReal.toReal_coe]
    rw [hR'_terms, Finset.mul_sum, ← Finset.sum_add_distrib, hR_terms]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm'_eq j, add_comm]; exact termMaxAct_complement_eq C hboxPre hbds j
  have hpb'_eq : propBound C' ρ₁ r =
      if C.a r < 0 then 1 - propBound C ρPre r else propBound C ρPre r := by
    have hP_sum : ∑ j ∈ P, C.a j =
        (@ite ℝ (r ∈ P) (Classical.propDecidable _) (C.a r) 0) +
          ∑ j ∈ Finset.univ.erase r, @ite ℝ (j ∈ P) (Classical.propDecidable _) (C.a j) 0 := by
      have hflt : Finset.univ.filter (· ∈ P) = P := by ext; simp
      calc ∑ j ∈ P, C.a j
          = ∑ j ∈ Finset.univ.filter (· ∈ P), C.a j := by rw [hflt]
        _ = ∑ j ∈ Finset.univ, @ite ℝ (j ∈ P) (Classical.propDecidable _) (C.a j) 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ P <;> simp [hj]
        _ = (@ite ℝ (r ∈ P) (Classical.propDecidable _) (C.a r) 0) +
            ∑ j ∈ Finset.univ.erase r, @ite ℝ (j ∈ P) (Classical.propDecidable _) (C.a j) 0 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
    have hC'_rhs : C'.rhs = |C.a r|⁻¹ * (C.rhs - ∑ j ∈ P, C.a j) := by
      dsimp only [C', P]
      rw [normalizeReason_def, LinearConstraint.scale_rhs, complementSet_rhs]
      simp
    rw [propBound_def, har', div_one, hC'_rhs]
    have habs_ne : |C.a r| ≠ 0 := abs_ne_zero.mpr hne0
    have hdiv_r : (resMaxAct C' ρ₁ r).toReal =
        |C.a r|⁻¹ * (R - ∑ j ∈ Finset.univ.erase r,
          @ite ℝ (j ∈ P) (Classical.propDecidable _) (C.a j) 0) := by
      field_simp [habs_ne]; linarith
    rw [hdiv_r, hP_sum]
    by_cases hrneg : C.a r < 0
    · have hrP : r ∈ P := mem_negCoefVars_iff.mpr hrneg
      simp only [hrneg, hrP, ↓reduceIte, abs_of_neg hrneg, propBound_def]
      field_simp [ne_of_lt hrneg]; ring
    · have hrnP : r ∉ P := by simpa [P] using hrneg
      have hpos : 0 < C.a r := lt_of_le_of_ne (not_lt.mp hrneg) hne0.symm
      simp only [hrneg, hrnP, ↓reduceIte, abs_of_pos hpos, propBound_def]
      field_simp [ne_of_gt hpos]; ring
  have hpb'_Ioo : 0 < propBound C' ρ₁ r ∧ propBound C' ρ₁ r < 1 := by
    rw [hpb'_eq]; split_ifs <;> [exact ⟨by linarith, by linarith⟩; exact hpb_Ioo]
  have hcl' : ⌈propBound C' ρ₁ r⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by simpa using hpb'_Ioo.1, by simp [le_of_lt hpb'_Ioo.2]⟩
  have hsame' : ∀ j ≠ r, ρ₂.ℓ j = ρ₁.ℓ j ∧ ρ₂.u j = ρ₁.u j := fun j hj ↦ by
    by_cases hjP : j ∈ P <;>
      simp [ρ₂, ρ₁, hjP, (hsame j hj).1, (hsame j hj).2]
  have hbox₂ : IsExtendedBox ρ₂.ℓ ρ₂.u := isExtendedBox_iff.mpr fun j ↦ by
    by_cases hj : j = r
    · subst hj; rw [hr_post.1, hr_post.2]; simp [EReal.coe_one ▸ EReal.coe_ne_top 1,
        EReal.coe_one ▸ EReal.coe_ne_bot 1]
    · rw [(hsame' j hj).1, (hsame' j hj).2]; exact isExtendedBox_iff.mp hbox₁ j
  have hfeas' : IsFeasible C' ρ₁ := by
    rw [isFeasible_iff, maxAct_eq_term_add_resMaxAct C' ρ₁ r,
      termMaxAct_of_pos (by linarith) (isExtendedBox_iff.mp hbox₁ r).1, har', hρ₁r.2, hR'_coe,
      mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlt := hpb'_Ioo.2; rw [propBound_def, har', div_one] at hlt; linarith
  have hded' : (deducedLower Set.univ C' ρ₁ r : EReal) = 1 := by
    rw [deducedLower_of_mem _ _ (Set.mem_univ r), hcl']; norm_num
  have hprop' : PropagatesStep Set.univ C' ρ₁ ρ₂ r :=
    propagatesStep_iff.mpr ⟨hbox₁, hbox₂, hfeas', hR'_lt, hsame',
      Or.inl ⟨by linarith, by rw [hded', hρ₁r.1]; exact ereal_zero_lt_one,
        by rw [hded', hr_post.1], hr_post.2.trans hρ₁r.2.symm⟩⟩
  have hntight' : ¬ IsTightProp Set.univ C' ρ₁ r := by
    rw [isTightProp_iff]; rintro (hm | ⟨z, hz⟩)
    · exact hm (Set.mem_univ r)
    · exact not_exists_int_of_mem_Ioo hpb'_Ioo.1 hpb'_Ioo.2 ⟨z, hz⟩
  exact reasonForm_iff.mpr ⟨hbin₁, hρ₁r.1, hρ₁r.2, har', fun j _ ↦ ha_nn' j, hprop', hntight'⟩

/-! ### Tight propagation resolution bridge and Algorithm 1 (`\label{algo:CA}`) -/

/-- If `ReasonForm C ρPre ρPost r` holds and `Cconfl` is feasible in `ρPre` but infeasible in
`ρPost`, then `Cconfl.a r < 0`. -/
theorem conflict_a_neg_of_reasonForm {n : Type*} [Fintype n] {C Cconfl : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r)
    (hfeas : IsFeasible Cconfl ρPre) (hinf : IsInfeasible Cconfl ρPost) :
    Cconfl.a r < 0 := by
  classical
  rcases reasonForm_iff.mp h with ⟨_, hℓr, hur, _, _, hprop, _⟩
  rcases propagatesStep_iff.mp hprop with ⟨_, _, _, _, hsame, _⟩
  rcases (fract_and_post_of_reasonForm h).2.2.2 with ⟨hpostℓ, hpostu⟩
  have hres_eq : resMaxAct Cconfl ρPost r = resMaxAct Cconfl ρPre r := by
    rw [resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hsame j (Finset.ne_of_mem_erase hj) with ⟨hℓj, huj⟩; rw [hℓj, huj]
  by_contra hge
  have hterm_eq : termMaxAct (Cconfl.a r) (ρPost.ℓ r) (ρPost.u r) =
      termMaxAct (Cconfl.a r) (ρPre.ℓ r) (ρPre.u r) := by
    rw [hpostℓ, hpostu, hℓr, hur]
    rcases eq_or_lt_of_le (not_lt.mp hge) with ha0 | hapos
    · simp [← ha0]
    · rw [termMaxAct_of_pos hapos (le_rfl : (1 : EReal) ≤ 1),
        termMaxAct_of_pos hapos (by norm_num : (0 : EReal) ≤ 1)]
  have hmax_eq : maxAct Cconfl ρPost = maxAct Cconfl ρPre := by
    rw [maxAct_eq_term_add_resMaxAct Cconfl ρPost r,
      maxAct_eq_term_add_resMaxAct Cconfl ρPre r, hterm_eq, hres_eq]
  exact not_lt_of_ge (hmax_eq ▸ isFeasible_iff.mp hfeas) (isInfeasible_iff.mp hinf)

private lemma resMaxAct_real_of_reasonForm {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) (D : LinearConstraint n) :
    resMaxAct D ρPre r = (((resMaxAct D ρPre r).toReal : ℝ) : EReal) ∧ resMaxAct D ρPre r < ⊤ :=
  resMaxAct_real_of_binBounds (reasonForm_iff.mp h).1 D r

/-- Under `ReasonForm C ρPre ρPost r`, any constraint `Cred` with `0 < Cred.a r` and
`propBound Cred ρPre r = 1` propagates `r` tightly from `ρPre` to `ρPost`, and its resolvent with
any `Cconfl` (`Cconfl.a r < 0`, `IsInfeasible Cconfl ρPost`) is locally infeasible in `ρPre`. -/
theorem tightProp_and_resolve_infeasible_of_propBound_eq_one {n : Type*} [Fintype n]
    {C Cred : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (h : ReasonForm C ρPre ρPost r) (hpos : 0 < Cred.a r) (hpb1 : propBound Cred ρPre r = 1) :
    IsTightProp Set.univ Cred ρPre r ∧ PropagatesTightlyStep Set.univ Cred ρPre ρPost r ∧
      ∀ {Cconfl : LinearConstraint n}, Cconfl.a r < 0 → IsInfeasible Cconfl ρPost →
        IsInfeasible (resolve Cred Cconfl r) ρPre ∧ IsInfeasible (resolve Cconfl Cred r) ρPre := by
  classical
  have htight : IsTightProp Set.univ Cred ρPre r := isTightProp_iff.mpr (Or.inr ⟨1, by simp [hpb1]⟩)
  rcases reasonForm_iff.mp h with ⟨_, hℓr, hur, _, _, hprop, _⟩
  rcases propagatesStep_iff.mp hprop with ⟨hboxPre, hboxPost, _, _, hsame, _⟩
  rcases (fract_and_post_of_reasonForm h).2.2.2 with ⟨hpostℓ, hpostu⟩
  rcases resMaxAct_real_of_reasonForm h Cred with ⟨hRred_coe, hRred_lt⟩
  have hrhs_red : Cred.rhs = Cred.a r + (resMaxAct Cred ρPre r).toReal := by
    have hdiv := hpb1; rw [propBound_def, div_eq_iff (ne_of_gt hpos)] at hdiv; linarith
  have hmax_red : maxAct Cred ρPre = (Cred.rhs : EReal) := by
    rw [maxAct_eq_term_add_resMaxAct Cred ρPre r,
      termMaxAct_of_pos hpos (isExtendedBox_iff.mp hboxPre r).1, hur, hRred_coe, hrhs_red]
    simp [EReal.coe_add]
  have hded : deducedLower Set.univ Cred ρPre r = 1 := by
    rw [deducedLower_eq_propBound_of_tight htight, hpb1]
  have hprop_red : PropagatesStep Set.univ Cred ρPre ρPost r :=
    propagatesStep_iff.mpr ⟨hboxPre, hboxPost, isFeasible_iff.mpr (le_of_eq hmax_red.symm),
      hRred_lt, hsame, Or.inl ⟨hpos, by rw [hℓr, hded]; norm_num, by rw [hpostℓ, hded]; norm_num,
        hpostu.trans hur.symm⟩⟩
  refine ⟨htight, propagatesTightlyStep_iff.mpr ⟨hprop_red, htight⟩, @fun Cconfl haneg hinf ↦ ?_⟩
  have hinf1 : IsInfeasible (resolve Cred Cconfl r) ρPre := by
    rw [isInfeasible_iff_forall_not_satisfies hboxPre]; intro x hx hsat
    let y : n → ℝ := Function.update x r 1
    have hy_pre : y ∈ ρPre.localBox := NodeState.mem_localBox_iff.mpr fun j ↦ by
      by_cases hj : j = r
      · subst hj; simp [y, hℓr, hur]
      · simpa [y, hj] using (NodeState.mem_localBox_iff.mp hx) j
    have hy_post : y ∈ ρPost.localBox := NodeState.mem_localBox_iff.mpr fun j ↦ by
      by_cases hj : j = r
      · subst hj; simp [y, hpostℓ, hpostu]
      · rcases hsame j hj with ⟨hℓj, huj⟩
        simpa [y, hj, hℓj, huj] using (NodeState.mem_localBox_iff.mp hx) j
    have hy_red : Cred.a ⬝ᵥ y ≤ Cred.rhs :=
      EReal.coe_le_coe_iff.mp (hmax_red ▸ dotProduct_le_maxAct Cred hy_pre)
    have hy_confl : Cconfl.a ⬝ᵥ y < Cconfl.rhs :=
      lt_of_not_ge (mt LinearConstraint.satisfies_iff.mpr
        ((isInfeasible_iff_forall_not_satisfies hboxPost).mp hinf y hy_post))
    have hxy : (resolve Cred Cconfl r).a ⬝ᵥ x = (resolve Cred Cconfl r).a ⬝ᵥ y :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = r
        · subst hj
          rw [resolve_a_self_of_mul_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le haneg.le),
            zero_mul, zero_mul]
        · simp [y, hj]
    have hlin : (resolve Cred Cconfl r).a ⬝ᵥ y =
        |Cconfl.a r| * (Cred.a ⬝ᵥ y) + |Cred.a r| * (Cconfl.a ⬝ᵥ y) := by
      simp only [dotProduct, resolve_a, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [LinearConstraint.satisfies_iff, resolve_rhs, hxy, hlin] at hsat
    linarith [mul_le_mul_of_nonneg_left hy_red (abs_nonneg (Cconfl.a r)),
      mul_lt_mul_of_pos_left hy_confl (abs_pos.mpr (ne_of_gt hpos))]
  have hsymm : resolve Cconfl Cred r = resolve Cred Cconfl r := by ext <;> simp [add_comm]
  exact ⟨hinf1, hsymm ▸ hinf1⟩

/-- Subset of trace indices in `states` at which constraint `C` is locally infeasible. -/
noncomputable def infeasStates {n : Type*} [Fintype n] (states : Finset StateIndex)
    (stateOf : StateIndex → NodeState n) (C : LinearConstraint n) : Finset StateIndex :=
  @Finset.filter StateIndex (fun idx ↦ IsInfeasible C (stateOf idx)) (Classical.decPred _) states

lemma infeasStates_def {n : Type*} [Fintype n] (states : Finset StateIndex)
    (stateOf : StateIndex → NodeState n) (C : LinearConstraint n) :
    infeasStates states stateOf C = @Finset.filter StateIndex
      (fun idx ↦ IsInfeasible C (stateOf idx)) (Classical.decPred _) states := by rfl

@[simp] lemma mem_infeasStates_iff {n : Type*} [Fintype n] {states : Finset StateIndex}
    {stateOf : StateIndex → NodeState n} {C : LinearConstraint n} {idx : StateIndex} :
    idx ∈ infeasStates states stateOf C ↔ idx ∈ states ∧ IsInfeasible C (stateOf idx) := by
  simp [infeasStates]

private noncomputable def caMeasure {n : Type*} [Fintype n] (states : Finset StateIndex)
    (stateOf : StateIndex → NodeState n) (C : LinearConstraint n) : ℕ :=
  @dite ℕ (infeasStates states stateOf C).Nonempty (Classical.propDecidable _)
    (fun hne ↦ (states.filter (· < (infeasStates states stateOf C).min' hne)).card) (fun _ ↦ 0)

private lemma caMeasure_lt_of_progress {n : Type*} [Fintype n] {states : Finset StateIndex}
    {stateOf : StateIndex → NodeState n} {C Cnext : LinearConstraint n}
    (hne : (infeasStates states stateOf C).Nonempty)
    (hprog : ∃ idx' ∈ infeasStates states stateOf Cnext,
      idx' < (infeasStates states stateOf C).min' hne) :
    caMeasure states stateOf Cnext < caMeasure states stateOf C := by
  rcases hprog with ⟨idx', hidx'_mem, hidx'_lt⟩
  have hne' : (infeasStates states stateOf Cnext).Nonempty := ⟨idx', hidx'_mem⟩
  let idx_next := (infeasStates states stateOf Cnext).min' hne'
  have hlt : idx_next < (infeasStates states stateOf C).min' hne :=
    lt_of_le_of_lt ((infeasStates states stateOf Cnext).min'_le idx' hidx'_mem) hidx'_lt
  have hmem : idx_next ∈ states :=
    (mem_infeasStates_iff.mp ((infeasStates states stateOf Cnext).min'_mem hne')).1
  simp only [caMeasure, hne, hne', ↓reduceDIte]
  exact Finset.card_lt_card ⟨fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, lt_trans (Finset.mem_filter.mp hi).2 hlt⟩,
    fun hsub ↦ lt_irrefl idx_next
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmem, hlt⟩))).2⟩

private noncomputable def caNext {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (C : LinearConstraint n) : Option (LinearConstraint n) :=
  @ite _ (isAsserting C ∨ IsInfeasible C (NodeState.ofBounds ℓG uG))
    (Classical.propDecidable _) none
    (@dite _ (infeasStates states stateOf C).Nonempty (Classical.propDecidable _)
      (fun hne ↦ let idx := (infeasStates states stateOf C).min' hne
        match (stateOf idx).varidx, (stateOf idx).reason with
        | some r, some Creason =>
          let Cnext := strengthenOp (resolve C (reduceOp Creason C idx) r)
          @ite _ (∃ idx' ∈ infeasStates states stateOf Cnext, idx' < idx)
            (Classical.propDecidable _) (some Cnext) none
        | _, _ => none) (fun _ ↦ none))

private noncomputable def caRun {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n) :
    ℕ → LinearConstraint n → LinearConstraint n × ℕ
  | 0, Clearn => (Clearn, 0)
  | fuel + 1, Clearn =>
    match caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp Clearn with
    | none => (Clearn, 0)
    | some Cnext =>
      let res := caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp fuel Cnext
      (res.1, res.2 + 1)

/-- Cut-based conflict analysis loop iteratively resolving `Clearn` against reduced propagating
reasons at the lexicographically smallest infeasible state until `Clearn` becomes asserting,
globally infeasible on `(ℓG, uG)`, or reaches a root/branching state. -/
noncomputable def conflictAnalysisLoop {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (Clearn : LinearConstraint n) : LinearConstraint n :=
  (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp states.card Clearn).1

/-- Number of resolution iterations performed by `conflictAnalysisLoop`. -/
noncomputable def conflictAnalysisSteps {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (Clearn : LinearConstraint n) : ℕ :=
  (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp states.card Clearn).2

/-- Immediate stopping characterization of `conflictAnalysisLoop` and `conflictAnalysisSteps` when
`Clearn` is already asserting or globally infeasible on `(ℓG, uG)`. -/
theorem conflictAnalysisLoop_of_stop {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {isAsserting : LinearConstraint n → Prop}
    {reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n}
    {strengthenOp : LinearConstraint n → LinearConstraint n} {Clearn : LinearConstraint n}
    (hstop : isAsserting Clearn ∨ IsInfeasible Clearn (NodeState.ofBounds ℓG uG)) :
    conflictAnalysisLoop ℓG uG states stateOf isAsserting reduceOp strengthenOp Clearn = Clearn ∧
      conflictAnalysisSteps ℓG uG states stateOf isAsserting reduceOp strengthenOp Clearn = 0 := by
  have hnone : caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp Clearn = none := by
    simp only [caNext, hstop, ↓reduceIte]
  cases hcard : states.card <;>
    simp only [conflictAnalysisLoop, conflictAnalysisSteps, hcard, caRun, hnone, and_self]

/-- `conflictAnalysisLoop` performs at most `states.card` iterations before terminating. -/
theorem conflictAnalysisSteps_le_card {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (Clearn : LinearConstraint n) :
    conflictAnalysisSteps ℓG uG states stateOf isAsserting reduceOp strengthenOp Clearn ≤
      states.card := by
  have haux : ∀ (fuel : ℕ) (C : LinearConstraint n),
      (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp fuel C).2 ≤ fuel := by
    intro fuel; induction fuel with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro C; simp only [caRun]
      cases caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp C <;>
        [exact Nat.zero_le _; exact Nat.succ_le_succ (ih _)]
  exact haux states.card Clearn

private lemma caNext_valid {m n : Type*} [Fintype n] (P : MixedIntegerProgram m n)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (hreasons : ∀ idx ∈ states, ∀ Creason, (stateOf idx).reason = some Creason →
      ∀ x, P.IsFeasible x → Creason.Satisfies x)
    (hreduce : ∀ Creason Ccur idx, idx ∈ states →
      (∀ x, P.IsFeasible x → Creason.Satisfies x) → (∀ x, P.IsFeasible x → Ccur.Satisfies x) →
      ∀ x, P.IsFeasible x → (reduceOp Creason Ccur idx).Satisfies x)
    (hstrength : ∀ Ccur, (∀ x, P.IsFeasible x → Ccur.Satisfies x) →
      ∀ x, P.IsFeasible x → (strengthenOp Ccur).Satisfies x)
    {C Cnext : LinearConstraint n}
    (hnext : caNext P.ℓ P.u states stateOf isAsserting reduceOp strengthenOp C = some Cnext)
    (hC : ∀ x, P.IsFeasible x → C.Satisfies x) : ∀ x, P.IsFeasible x → Cnext.Satisfies x := by
  classical
  by_cases hstop : isAsserting C ∨ IsInfeasible C (NodeState.ofBounds P.ℓ P.u)
  · simp only [caNext, hstop, ↓reduceIte] at hnext; cases hnext
  · by_cases hne : (infeasStates states stateOf C).Nonempty
    · simp only [caNext, hstop, ↓reduceIte, hne, ↓reduceDIte] at hnext
      rcases hvar : (stateOf ((infeasStates states stateOf C).min' hne)).varidx with _ | r <;>
        rw [hvar] at hnext
      · simp at hnext
      · rcases hrsn : (stateOf ((infeasStates states stateOf C).min' hne)).reason with
          _ | Creason <;> rw [hrsn] at hnext
        · simp at hnext
        · dsimp only at hnext; split_ifs at hnext with hprog; cases hnext
          have hm := (mem_infeasStates_iff.mp ((infeasStates states stateOf C).min'_mem hne)).1
          exact hstrength _ fun x hx ↦ resolve_satisfies r (hC x hx)
            (hreduce Creason C _ hm (hreasons _ hm Creason hrsn) hC x hx)
    · simp only [caNext, hstop, ↓reduceIte, hne, ↓reduceDIte] at hnext; cases hnext

/-- Global validity of `conflictAnalysisLoop`: if `Cconfl` and all propagating reason constraints in
`states` are satisfied on every feasible solution of a `MixedIntegerProgram P`, and `reduceOp` and
`strengthenOp` preserve validity on `P.IsFeasible`, then the returned constraint is valid on
`P.IsFeasible`. -/
theorem conflictAnalysisLoop_valid {m n : Type*} [Fintype n] (P : MixedIntegerProgram m n)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (hreasons : ∀ idx ∈ states, ∀ Creason, (stateOf idx).reason = some Creason →
      ∀ x, P.IsFeasible x → Creason.Satisfies x)
    (hreduce : ∀ Creason Ccur idx, idx ∈ states →
      (∀ x, P.IsFeasible x → Creason.Satisfies x) → (∀ x, P.IsFeasible x → Ccur.Satisfies x) →
      ∀ x, P.IsFeasible x → (reduceOp Creason Ccur idx).Satisfies x)
    (hstrength : ∀ Ccur, (∀ x, P.IsFeasible x → Ccur.Satisfies x) →
      ∀ x, P.IsFeasible x → (strengthenOp Ccur).Satisfies x)
    {Cconfl : LinearConstraint n} (hconfl : ∀ x, P.IsFeasible x → Cconfl.Satisfies x) :
    ∀ x, P.IsFeasible x → (conflictAnalysisLoop P.ℓ P.u states stateOf isAsserting reduceOp
      strengthenOp Cconfl).Satisfies x := by
  have haux : ∀ (fuel : ℕ) (C : LinearConstraint n), (∀ x, P.IsFeasible x → C.Satisfies x) →
      ∀ x, P.IsFeasible x →
        (caRun P.ℓ P.u states stateOf isAsserting reduceOp strengthenOp fuel C).1.Satisfies x := by
    intro fuel; induction fuel with
    | zero => exact fun _ hC ↦ hC
    | succ k ih =>
      intro C hC; simp only [caRun]
      rcases hnext : caNext P.ℓ P.u states stateOf isAsserting reduceOp strengthenOp C with
        _ | Cnext
      · exact hC
      · exact ih Cnext (caNext_valid P states stateOf isAsserting reduceOp strengthenOp hreasons
          hreduce hstrength hnext hC)
  exact haux states.card Cconfl hconfl

/-- Postcondition of `conflictAnalysisLoop`: when initialized with `Cconfl` having nonempty
`infeasStates` and equipped with operators that maintain infeasibility at a strictly earlier state
whenever a propagated state (`varidx = some r`, `reason = some Creason`) is neither asserting nor
globally infeasible, the returned constraint `Clearn` remains infeasible on `states` and is either
asserting, globally infeasible on `(ℓG, uG)`, or minimal-infeasible at a root/decision state. -/
theorem conflictAnalysisLoop_postcondition {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (isAsserting : LinearConstraint n → Prop)
    (reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (hstep : ∀ Ccur (hne : (infeasStates states stateOf Ccur).Nonempty) r Creason,
      ¬ (isAsserting Ccur ∨ IsInfeasible Ccur (NodeState.ofBounds ℓG uG)) →
      (stateOf ((infeasStates states stateOf Ccur).min' hne)).varidx = some r →
      (stateOf ((infeasStates states stateOf Ccur).min' hne)).reason = some Creason →
      ∃ idx' ∈ infeasStates states stateOf (strengthenOp (resolve Ccur
        (reduceOp Creason Ccur ((infeasStates states stateOf Ccur).min' hne)) r)),
        idx' < (infeasStates states stateOf Ccur).min' hne)
    {Cconfl : LinearConstraint n} (hne₀ : (infeasStates states stateOf Cconfl).Nonempty) :
    let Clearn := conflictAnalysisLoop ℓG uG states stateOf isAsserting reduceOp strengthenOp Cconfl
    ∃ hne : (infeasStates states stateOf Clearn).Nonempty,
      isAsserting Clearn ∨ IsInfeasible Clearn (NodeState.ofBounds ℓG uG) ∨
        (stateOf ((infeasStates states stateOf Clearn).min' hne)).varidx = none ∨
        (stateOf ((infeasStates states stateOf Clearn).min' hne)).reason = none := by
  classical
  have haux : ∀ (fuel : ℕ) (C : LinearConstraint n)
      (hne : (infeasStates states stateOf C).Nonempty), caMeasure states stateOf C < fuel →
      let Clearn := (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp fuel C).1
      ∃ hne' : (infeasStates states stateOf Clearn).Nonempty,
        isAsserting Clearn ∨ IsInfeasible Clearn (NodeState.ofBounds ℓG uG) ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne')).varidx = none ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne')).reason = none := by
    intro fuel; induction fuel with
    | zero => intro _ _ hlt; exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k ih =>
      intro C hne hlt
      have hstop_res : caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp C = none →
          (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp (k + 1) C).1 = C :=
        fun hn ↦ by simp only [caRun, hn]
      by_cases hstop : isAsserting C ∨ IsInfeasible C (NodeState.ofBounds ℓG uG)
      · rw [hstop_res (by simp only [caNext, hstop, ↓reduceIte])]
        exact ⟨hne, Or.elim hstop Or.inl (Or.inr ∘ Or.inl)⟩
      · rcases hvar : (stateOf ((infeasStates states stateOf C).min' hne)).varidx with _ | r
        · rw [hstop_res (by simp only [caNext, hstop, ↓reduceIte, hne, ↓reduceDIte, hvar])]
          exact ⟨hne, Or.inr (Or.inr (Or.inl hvar))⟩
        · rcases hrsn : (stateOf ((infeasStates states stateOf C).min' hne)).reason with
            _ | Creason
          · rw [hstop_res (by
              simp only [caNext, hstop, ↓reduceIte, hne, ↓reduceDIte, hvar, hrsn])]
            exact ⟨hne, Or.inr (Or.inr (Or.inr hrsn))⟩
          · have hprog := hstep C hne r Creason hstop hvar hrsn
            let C' := strengthenOp
              (resolve C (reduceOp Creason C ((infeasStates states stateOf C).min' hne)) r)
            have hsome : caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp C =
                some C' := by
              simp only [caNext, hstop, ↓reduceIte, hne, ↓reduceDIte, hvar, hrsn, hprog, C']
            have hrun : (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp
                (k + 1) C).1 =
                (caRun ℓG uG states stateOf isAsserting reduceOp strengthenOp k C').1 := by
              simp only [caRun, hsome]
            rw [hrun]; rcases hprog with ⟨idx', hidx'_mem, hidx'_lt⟩
            exact ih C' ⟨idx', hidx'_mem⟩ (Nat.lt_of_lt_of_le
              (caMeasure_lt_of_progress hne ⟨idx', hidx'_mem, hidx'_lt⟩) (Nat.lt_succ_iff.mp hlt))
  have hmeas_lt : caMeasure states stateOf Cconfl < states.card := by
    simp only [caMeasure, hne₀, ↓reduceDIte]
    let idx := (infeasStates states stateOf Cconfl).min' hne₀
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ lt_irrefl idx
      (Finset.mem_filter.mp (hsub (mem_infeasStates_iff.mp
        ((infeasStates states stateOf Cconfl).min'_mem hne₀)).1)).2⟩
  exact haux states.card Cconfl hne₀ hmeas_lt

/-- Exact one-step execution characterization of `conflictAnalysisLoop` and
`conflictAnalysisSteps` when the first step produces `Cnext` at an immediate stopping state. -/
theorem conflictAnalysisLoop_step_stop {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {isAsserting : LinearConstraint n → Prop}
    {reduceOp : LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n}
    {strengthenOp : LinearConstraint n → LinearConstraint n} {Cconfl : LinearConstraint n}
    (hcard : 2 ≤ states.card)
    (hnot_stop : ¬ (isAsserting Cconfl ∨ IsInfeasible Cconfl (NodeState.ofBounds ℓG uG)))
    (hne : (infeasStates states stateOf Cconfl).Nonempty) {r : n}
    {Creason : LinearConstraint n}
    (hvar : (stateOf ((infeasStates states stateOf Cconfl).min' hne)).varidx = some r)
    (hrsn : (stateOf ((infeasStates states stateOf Cconfl).min' hne)).reason = some Creason)
    (hprog : ∃ idx' ∈ infeasStates states stateOf (strengthenOp (resolve Cconfl
      (reduceOp Creason Cconfl ((infeasStates states stateOf Cconfl).min' hne)) r)),
      idx' < (infeasStates states stateOf Cconfl).min' hne)
    (hstop_next : let Cnext := strengthenOp (resolve Cconfl
        (reduceOp Creason Cconfl ((infeasStates states stateOf Cconfl).min' hne)) r)
      (isAsserting Cnext ∨ IsInfeasible Cnext (NodeState.ofBounds ℓG uG)) ∨
        ∀ hne' : (infeasStates states stateOf Cnext).Nonempty,
          (stateOf ((infeasStates states stateOf Cnext).min' hne')).varidx = none ∨
          (stateOf ((infeasStates states stateOf Cnext).min' hne')).reason = none) :
    let Cnext := strengthenOp (resolve Cconfl
      (reduceOp Creason Cconfl ((infeasStates states stateOf Cconfl).min' hne)) r)
    conflictAnalysisLoop ℓG uG states stateOf isAsserting reduceOp strengthenOp Cconfl = Cnext ∧
      conflictAnalysisSteps ℓG uG states stateOf isAsserting reduceOp strengthenOp Cconfl = 1 := by
  classical
  intro Cnext
  have hnext0 : caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp Cconfl =
      some Cnext := by
    simp only [caNext, hnot_stop, ↓reduceIte, hne, ↓reduceDIte, hvar, hrsn, hprog, Cnext]
  have hnext1 : caNext ℓG uG states stateOf isAsserting reduceOp strengthenOp Cnext = none := by
    rcases hstop_next with hs | hmeta
    · change isAsserting Cnext ∨ IsInfeasible Cnext (NodeState.ofBounds ℓG uG) at hs
      simp only [caNext, hs, ↓reduceIte]
    · by_cases hs : isAsserting Cnext ∨ IsInfeasible Cnext (NodeState.ofBounds ℓG uG)
      · simp only [caNext, hs, ↓reduceIte]
      · by_cases hne' : (infeasStates states stateOf Cnext).Nonempty
        · simp only [caNext, hs, ↓reduceIte, hne', ↓reduceDIte]
          rcases hmeta hne' with hv | hr
          · change (stateOf ((infeasStates states stateOf Cnext).min' hne')).varidx = none at hv
            simp only [hv]
          · change (stateOf ((infeasStates states stateOf Cnext).min' hne')).reason = none at hr
            cases (stateOf ((infeasStates states stateOf Cnext).min' hne')).varidx <;>
              simp only [hr]
        · simp only [caNext, hs, ↓reduceIte, hne', ↓reduceDIte]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcard
  rw [conflictAnalysisLoop, conflictAnalysisSteps, hk]
  simp only [caRun, hnext0, hnext1, zero_add]
  exact ⟨trivial, trivial⟩

end Papers.arxiv_2410_15110
