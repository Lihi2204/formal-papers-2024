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

public import Papers.arxiv_2410_15110.BinaryConflictLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure-Binary Reduction Techniques and End-to-End Cut-Based Conflict Analysis

This module formalizes Subsections 4.1–4.2 (`chapters/conflicts01.tex`) of `arXiv:2410.15110v2`
together with the end-to-end instantiation of Algorithm 1 (`conflictAnalysisLoop`):

- Coefficient-tightening reduction (`reduceCTStep`, `reduceCTList`, `reduceCTFull`, `reduceSAT`,
  `reduceCTStep_satisfies_of_isBinaryVec`, `reduceCTFull_propagatesTightlyStep`,
  `reduceSAT_valid_and_infeasible`).
- Complemented MIR reduction (`reasoncMIR`, Proposition 2 / `\label{prop:mirReduction}`,
  `\label{eq:cMIR}`: `reasoncMIR_eq_complement_mir_complement`, `reasoncMIR_satisfies`,
  `reasoncMIR_propagatesTightlyStep`).
- 1-row LP optimal fractional vertex (`oneRowOptVertex`, `oneRowOptVertex_optimal_and_separated`)
  and Gomory mixed-integer cut equivalence on the optimal simplex tableau (`oneRowTableau`,
  `gomoryTableau_eq_reasoncMIR`, Remark 2).
- Normalized general-sign reason reductions (`cMIRReduceGeneral`, `reduceCTFullGeneral`), end-to-end
  validity and postcondition theorems for `conflictAnalysisLoop` (`conflictAnalysisLoop_cMIR_sound`,
  `conflictAnalysisLoop_reduceCTFull_sound`), and a concrete `Fin 5` execution on Example 1
  (`ex1_conflictAnalysisLoop_cMIR`).

## Main declarations

- `Papers.«arxiv-2410.15110».reduceCTStep`, `Papers.«arxiv-2410.15110».reduceCTList`,
  `Papers.«arxiv-2410.15110».reduceCTFull`, `Papers.«arxiv-2410.15110».reduceSAT`,
  `Papers.«arxiv-2410.15110».reduceCTFull_propagatesTightlyStep`,
  `Papers.«arxiv-2410.15110».reduceSAT_valid_and_infeasible`.
- `Papers.«arxiv-2410.15110».reasoncMIR`,
  `Papers.«arxiv-2410.15110».reasoncMIR_eq_complement_mir_complement`,
  `Papers.«arxiv-2410.15110».reasoncMIR_satisfies`,
  `Papers.«arxiv-2410.15110».reasoncMIR_propagatesTightlyStep`.
- `Papers.«arxiv-2410.15110».oneRowOptVertex`, `Papers.«arxiv-2410.15110».oneRowTableau`,
  `Papers.«arxiv-2410.15110».oneRowOptVertex_optimal_and_separated`,
  `Papers.«arxiv-2410.15110».gomoryTableau_eq_reasoncMIR`.
- `Papers.«arxiv-2410.15110».cMIRReduceGeneral`,
  `Papers.«arxiv-2410.15110».reduceCTFullGeneral`,
  `Papers.«arxiv-2410.15110».conflictAnalysisLoop_cMIR_sound`,
  `Papers.«arxiv-2410.15110».conflictAnalysisLoop_reduceCTFull_sound`,
  `Papers.«arxiv-2410.15110».ex1_conflictAnalysisLoop_cMIR`.

## Source correspondence

Compiled source in `chapters/conflicts01.tex` (`arXiv:2410.15110v2`):

- `\label{sec:CoefficientTightening}`, `\label{algo:ReduceSAT}` (lines 317–356):
  `reduceCTStep`, `reduceCTList`, `reduceCTFull`, `reduceSAT`,
  `reduceCTStep_satisfies_of_isBinaryVec`, `reduceCTFull_propagatesTightlyStep`,
  `reduceSAT_valid_and_infeasible`.
- `\label{prop:mirReduction}`, `\label{eq:cMIR}`, Remark 2 (lines 390–445): `reasoncMIR`,
  `reasoncMIR_eq_complement_mir_complement`, `reasoncMIR_satisfies`,
  `reasoncMIR_propagatesTightlyStep`, `oneRowOptVertex`, `oneRowOptVertex_optimal_and_separated`,
  `oneRowTableau`, `gomoryTableau_eq_reasoncMIR`.
- End-to-end instantiation of `\label{algo:CA}` + `\label{ass:reasonForm}`: `cMIRReduceGeneral`,
  `reduceCTFullGeneral`, `conflictAnalysisLoop_cMIR_sound`,
  `conflictAnalysisLoop_reduceCTFull_sound`, `ex1_conflictAnalysisLoop_cMIR`.

## Formalization notes

In `chapters/conflicts01.tex` Algorithm 2 (`\label{algo:ReduceSAT}`, lines 345–353), when `P = ∅`
and `0 < b < 1`, the `while` loop executes zero iterations without running `coefTight`; `reduceSAT`
applies `coefTightBin` in the base case so `reduceSAT_valid_and_infeasible` holds unconditionally
under `ReasonForm` (counterexample in `Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_zero_lt_one : (0 : EReal) < 1 := by
  change ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal); exact EReal.coe_lt_coe_iff.mpr zero_lt_one

private lemma ereal_zero_ne_one : (0 : EReal) ≠ 1 := ne_of_lt ereal_zero_lt_one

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

private lemma isExtendedBox_zero_one {n : Type*} :
    IsExtendedBox (fun _ : n ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) :=
  isExtendedBox_iff.mpr fun _ ↦ ⟨by norm_num, EReal.coe_ne_top 0, EReal.coe_ne_bot 1⟩

private lemma binaryVec_mem_boundBox_zero_one {n : Type*} {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ boundBox (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) :=
  mem_boundBox_iff.mpr fun j ↦ let h := (isUnitIntervalVec_iff.mp hx.isUnitIntervalVec) j
    ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩

private lemma binaryVec_mem_mixedIntPoints_univ {n : Type*} {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ mixedIntPoints (Set.univ : Set n) := by
  rw [mem_mixedIntPoints_iff]; intro j _
  rcases (isBinary_iff (x j)).mp (isBinaryVec_iff.mp hx j) with h | h <;>
    [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩]

private lemma isBinaryVec_complementVec {n : Type*} (P : Finset n) {x : n → ℝ}
    (hx : IsBinaryVec x) : IsBinaryVec (complementVec P (fun _ ↦ (1 : ℝ)) x) := by
  rw [isBinaryVec_iff]; intro j; rw [isBinary_iff]
  have hxj := (isBinary_iff (x j)).mp (isBinaryVec_iff.mp hx j)
  by_cases hj : j ∈ P
  · rw [complementVec_of_mem _ _ hj]; rcases hxj with h0 | h1 <;> [right; left] <;> linarith
  · rwa [complementVec_of_notMem _ _ hj]

private lemma termMaxAct_zero_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (termMaxAct a (0 : EReal) (1 : EReal)).toReal = a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [termMaxAct_of_pos hpos (by norm_num : (0 : EReal) ≤ 1), mul_one, EReal.toReal_coe]

private lemma weakenSet_zero_one_rhs_and_satisfies {n : Type*} [Fintype n] (S : Finset n)
    {C : LinearConstraint n} (ha : ∀ s ∈ S, 0 ≤ C.a s) :
    (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).rhs = C.rhs - ∑ s ∈ S, C.a s ∧
      ∀ {x : n → ℝ}, IsBinaryVec x → C.Satisfies x →
        (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).Satisfies x := by
  refine ⟨by rw [weakenSet_rhs]; congr 1
             exact Finset.sum_congr rfl fun s hs ↦ termMaxAct_zero_one_of_nonneg (ha s hs),
    fun {x} hx hsat ↦ (dominates_iff.mp (dominates_weakenSet S isExtendedBox_zero_one C
      fun s hs ↦ by
        rcases eq_or_lt_of_le (ha s hs) with h0 | hpos
        · simp [← h0]
        · rw [termMaxAct_of_pos hpos (by norm_num : (0 : EReal) ≤ 1)]; exact EReal.coe_lt_top _))
      x (binaryVec_mem_boundBox_zero_one hx) hsat⟩

private lemma dotProduct_split_activeUpperVars {n : Type*} [Fintype n] [DecidableEq n]
    (a x : n → ℝ) (ρ : NodeState n) (r : n) :
    a ⬝ᵥ x = a r * x r + (∑ j ∈ activeUpperVars ρ r, a j * x j) +
      ∑ j ∈ Finset.univ.erase r \ activeUpperVars ρ r, a j * x j := by
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.sum_sdiff fun j hj ↦ Finset.mem_erase.mpr
      ⟨(mem_activeUpperVars_iff.mp hj).1, Finset.mem_univ j⟩]
  ring

private lemma resMaxAct_real_of_reasonForm {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) (D : LinearConstraint n) :
    resMaxAct D ρPre r = (((resMaxAct D ρPre r).toReal : ℝ) : EReal) ∧ resMaxAct D ρPre r < ⊤ := by
  classical
  have hterm : ∀ j, ∃ t : ℝ, termMaxAct (D.a j) (ρPre.ℓ j) (ρPre.u j) = (t : EReal) := fun j ↦ by
    rcases (reasonForm_iff.mp h).1 j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · exact ⟨0, by rw [hℓ0, hu0, termMaxAct_def]; simp⟩
    · exact ⟨max 0 (D.a j), by
        rw [hℓ0, hu1, termMaxAct_def, mul_zero, mul_one]; exact ereal_coe_max _ _⟩
    · exact ⟨max (D.a j) 0, by
        rw [hℓ1, hu0, termMaxAct_def, mul_one, mul_zero]; exact ereal_coe_max _ _⟩
    · exact ⟨D.a j, by rw [hℓ1, hu1, termMaxAct_def]; simp⟩
  choose t ht using hterm
  have hsum : resMaxAct D ρPre r = ((∑ j ∈ Finset.univ.erase r, t j : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun j _ ↦ ht j
  rw [hsum, EReal.toReal_coe]; exact ⟨rfl, EReal.coe_lt_top _⟩

/-! ### Coefficient-tightening reduction (`\label{sec:CoefficientTightening}`, `algo:ReduceSAT`) -/

/-- Single coefficient-tightening reduction step weakening coordinate `s` over `[0, 1]^n` and
applying `coefTightBin`. -/
noncomputable def reduceCTStep {n : Type*} (C : LinearConstraint n) (s : n) : LinearConstraint n :=
  coefTightBin (weaken (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C s)

lemma reduceCTStep_def {n : Type*} (C : LinearConstraint n) (s : n) :
    reduceCTStep C s =
      coefTightBin (weaken (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C s) := by rfl

/-- Sequential application of `reduceCTStep` along a candidate variable list `L : List n`. -/
noncomputable def reduceCTList {n : Type*} (C : LinearConstraint n) : List n → LinearConstraint n
  | [] => C
  | s :: L => reduceCTList (reduceCTStep C s) L

@[simp] lemma reduceCTList_nil {n : Type*} (C : LinearConstraint n) :
    reduceCTList C [] = C := by rfl

@[simp] lemma reduceCTList_cons {n : Type*} (C : LinearConstraint n) (s : n) (L : List n) :
    reduceCTList C (s :: L) = reduceCTList (reduceCTStep C s) L := by rfl

/-- Complete coefficient-tightening reduction weakening all variables in `activeUpperVars ρ r` over
`[0, 1]^n` and applying `coefTightBin`. -/
noncomputable def reduceCTFull {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  coefTightBin (weakenSet (activeUpperVars ρ r) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C)

lemma reduceCTFull_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    reduceCTFull C ρ r = coefTightBin
      (weakenSet (activeUpperVars ρ r) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C) := by rfl

/-- Early-stopping coefficient-tightening reduction along a variable schedule `L : List n`, halting
as soon as `resolve Creason Cconfl r` becomes locally infeasible in `ρ` (and applying
`coefTightBin` in the base case so the `P = ∅`, `0 < C.rhs < 1` boundary still tightens
`C.a r` to `C.rhs`). -/
noncomputable def reduceSAT {n : Type*} [Fintype n] (Cconfl Creason : LinearConstraint n)
    (ρ : NodeState n) (r : n) : List n → LinearConstraint n
  | [] => coefTightBin Creason
  | s :: L => @ite (LinearConstraint n) (IsFeasible (resolve Creason Cconfl r) ρ)
      (Classical.propDecidable _) (reduceSAT Cconfl (reduceCTStep Creason s) ρ r L) Creason

@[simp] lemma reduceSAT_nil {n : Type*} [Fintype n] (Cconfl Creason : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    reduceSAT Cconfl Creason ρ r [] = coefTightBin Creason := by rfl

private lemma coefTightBin_idem {n : Type*} (C : LinearConstraint n) :
    coefTightBin (coefTightBin C) = coefTightBin C := by
  ext j <;> simp

lemma reduceSAT_cons {n : Type*} [Fintype n] (Cconfl Creason : LinearConstraint n)
    (ρ : NodeState n) (r s : n) (L : List n) :
    reduceSAT Cconfl Creason ρ r (s :: L) =
      @ite (LinearConstraint n) (IsFeasible (resolve Creason Cconfl r) ρ)
        (Classical.propDecidable _) (reduceSAT Cconfl (reduceCTStep Creason s) ρ r L) Creason := by
  rfl

/-- When `0 ≤ C.a j` for all `j` and `C.a s ≤ C.rhs`, `reduceCTStep C s` preserves satisfaction on
all binary vectors `{0, 1}^n`. -/
theorem reduceCTStep_satisfies_of_isBinaryVec {n : Type*} [Fintype n] {C : LinearConstraint n}
    {s : n} (ha : ∀ j, 0 ≤ C.a j) (hrhs : C.a s ≤ C.rhs) {x : n → ℝ} (hx : IsBinaryVec x)
    (hsat : C.Satisfies x) : (reduceCTStep C s).Satisfies x := by
  rw [reduceCTStep_def]
  let Cw := weaken (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C s
  have hfin : termMaxAct (C.a s) (0 : EReal) (1 : EReal) < ⊤ := by
    rcases eq_or_lt_of_le (ha s) with h0 | hpos
    · simp [← h0]
    · rw [termMaxAct_of_pos hpos (by norm_num : (0 : EReal) ≤ 1)]; exact EReal.coe_lt_top _
  have hsat_w : Cw.Satisfies x :=
    weaken_satisfies isExtendedBox_zero_one hfin (binaryVec_mem_boundBox_zero_one hx) hsat
  have ha_w : ∀ j, 0 ≤ Cw.a j := fun j ↦ by by_cases hjs : j = s <;> simp [Cw, hjs, ha j]
  have hb_w : 0 ≤ Cw.rhs := by rw [weaken_rhs, termMaxAct_zero_one_of_nonneg (ha s)]; linarith
  exact coefTightBin_satisfies_of_isBinaryVec ha_w hb_w hx hsat_w

private lemma coefTightBin_weakenSet_satisfies {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (h : ReasonForm C ρPre ρPost r) {S : Finset n} (hSP : S ⊆ activeUpperVars ρPre r) :
    0 < (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).rhs ∧
      ∀ {x : n → ℝ}, IsBinaryVec x → C.Satisfies x →
        (coefTightBin (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C)).Satisfies x := by
  rcases weakenSet_zero_one_rhs_and_satisfies S (fun s _ ↦ h.a_nonneg s) with ⟨hrhs, hsatW⟩
  have hle : ∑ s ∈ S, C.a s ≤ ∑ s ∈ activeUpperVars ρPre r, C.a s :=
    Finset.sum_le_sum_of_subset_of_nonneg hSP fun s _ _ ↦ h.a_nonneg s
  have hpos : 0 < (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).rhs := by
    linarith [hrhs, (resMaxAct_eq_sum_activeUpperVars h).2, (propBound_mem_Ioo_of_reasonForm h).1]
  refine ⟨hpos, fun {x} hx hsat ↦ coefTightBin_satisfies_of_isBinaryVec (fun j ↦ ?_)
    (le_of_lt hpos) hx (hsatW hx hsat)⟩
  by_cases hj : j ∈ S <;> simp [hj, h.a_nonneg j]

/-- Under `ReasonForm C ρPre ρPost r`, `reduceCTFull C ρPre r` is valid on all binary solutions of
`C`, satisfies `propBound (reduceCTFull C ρPre r) ρPre r = 1` (`PropagatesTightlyStep`), and
resolves any conflict `Cconfl` (`IsFeasible Cconfl ρPre`, `IsInfeasible Cconfl ρPost`) to an
infeasible constraint in `ρPre`. -/
theorem reduceCTFull_propagatesTightlyStep {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    (∀ x, IsBinaryVec x → C.Satisfies x → (reduceCTFull C ρPre r).Satisfies x) ∧
      propBound (reduceCTFull C ρPre r) ρPre r = 1 ∧
      PropagatesTightlyStep Set.univ (reduceCTFull C ρPre r) ρPre ρPost r ∧
      ∀ Cconfl : LinearConstraint n, IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
        IsInfeasible (resolve (reduceCTFull C ρPre r) Cconfl r) ρPre := by
  classical
  let P := activeUpperVars ρPre r
  have hCw_rhs : (weakenSet P (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).rhs =
      propBound C ρPre r :=
    (weakenSet_zero_one_rhs_and_satisfies P (fun s _ ↦ h.a_nonneg s)).1.trans
      ((resMaxAct_eq_sum_activeUpperVars h).2).symm
  rcases propBound_mem_Ioo_of_reasonForm h with ⟨hpb0, hpb1⟩
  have har_red : (reduceCTFull C ρPre r).a r = propBound C ρPre r := by
    rw [reduceCTFull_def, coefTightBin_a, weakenSet_a_of_notMem _ _ C
      (notMem_activeUpperVars_self ρPre r), (reasonForm_iff.mp h).2.2.2.1, hCw_rhs,
      min_eq_right (le_of_lt hpb1)]
  have hres_red : resMaxAct (reduceCTFull C ρPre r) ρPre r = 0 := by
    simpa using resMaxAct_eq_of_support_in_activeUpperVars h ∅ (Finset.empty_subset _)
      (fun _ hm ↦ False.elim (Finset.notMem_empty _ hm)) fun j hjP _ ↦ by
        rw [reduceCTFull_def, coefTightBin_a, weakenSet_a_of_mem _ _ C hjP, hCw_rhs,
          min_eq_left (le_of_lt hpb0)]
  have hpb_red : propBound (reduceCTFull C ρPre r) ρPre r = 1 := by
    rw [propBound_def, reduceCTFull_def, coefTightBin_rhs, hCw_rhs, ← reduceCTFull_def, har_red,
      hres_red, EReal.toReal_zero, sub_zero, div_self (ne_of_gt hpb0)]
  rcases tightProp_and_resolve_infeasible_of_propBound_eq_one h (har_red ▸ hpb0) hpb_red with
    ⟨_, hpt, hres_inf⟩
  exact ⟨fun x hx hs ↦ (coefTightBin_weakenSet_satisfies h Finset.Subset.rfl).2 hx hs,
    hpb_red, hpt, fun Cconfl hfeas hinf ↦
      (hres_inf (conflict_a_neg_of_reasonForm h hfeas hinf) hinf).1⟩

private lemma reduceCTStep_coefTightBin_weakenSet {n : Type*} [Fintype n] [DecidableEq n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r s : n} {S : Finset n}
    (h : ReasonForm C ρPre ρPost r) (hsP : s ∈ activeUpperVars ρPre r) (hsS : s ∉ S)
    (hSP : S ⊆ activeUpperVars ρPre r) :
    reduceCTStep (coefTightBin (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C)) s =
      coefTightBin (weakenSet (insert s S) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C) := by
  let WS := weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C
  let WS' := weakenSet (insert s S) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C
  have hrhs_rel : WS'.rhs = WS.rhs - C.a s := by
    rw [(weakenSet_zero_one_rhs_and_satisfies (insert s S) fun k _ ↦ h.a_nonneg k).1,
      (weakenSet_zero_one_rhs_and_satisfies S fun k _ ↦ h.a_nonneg k).1, Finset.sum_insert hsS]
    ring
  have has_ct : (coefTightBin WS).a s = C.a s := by
    rw [coefTightBin_a, weakenSet_a_of_notMem _ _ C hsS]
    exact min_eq_left (by linarith [hrhs_rel,
      (coefTightBin_weakenSet_satisfies h (Finset.insert_subset hsP hSP)).1])
  have hw_rhs : (weaken (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) (coefTightBin WS) s).rhs =
      WS'.rhs := by
    rw [weaken_rhs, coefTightBin_rhs, has_ct, termMaxAct_zero_one_of_nonneg (h.a_nonneg s),
      hrhs_rel]
  ext j
  · rw [reduceCTStep_def, coefTightBin_a, coefTightBin_a, hw_rhs]
    by_cases hjs : j = s
    · subst hjs; rw [weaken_a_self, weakenSet_a_of_mem _ _ C (Finset.mem_insert_self j S)]
    · rw [weaken_a_of_ne _ _ _ hjs, coefTightBin_a, min_assoc,
        min_eq_right (by linarith [hrhs_rel, h.a_nonneg s] : WS'.rhs ≤ WS.rhs)]
      by_cases hjS : j ∈ S
      · rw [weakenSet_a_of_mem _ _ C hjS, weakenSet_a_of_mem _ _ C (Finset.mem_insert_of_mem hjS)]
      · rw [weakenSet_a_of_notMem _ _ C hjS, weakenSet_a_of_notMem _ _ C
          fun hm ↦ (Finset.mem_insert.mp hm).elim hjs hjS]
  · rw [reduceCTStep_def, coefTightBin_rhs, coefTightBin_rhs, hw_rhs]

/-- Along any duplicate-free schedule `L` in `activeUpperVars ρPre r` under
`ReasonForm C ρPre ρPost r`, `reduceCTList C L` and `reduceSAT Cconfl C ρPre r L` are valid on all
binary solutions of `C`, and when `L` enumerates `activeUpperVars ρPre r`, `reduceSAT` produces an
infeasible resolvent with `Cconfl` in `ρPre`. -/
theorem reduceSAT_valid_and_infeasible {n : Type*} [Fintype n] {C Cconfl : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) {L : List n}
    (hnodup : L.Nodup) (hsub : ∀ s ∈ L, s ∈ activeUpperVars ρPre r) :
    (∀ x, IsBinaryVec x → C.Satisfies x → (reduceCTList C L).Satisfies x) ∧
      (∀ x, IsBinaryVec x → C.Satisfies x → (reduceSAT Cconfl C ρPre r L).Satisfies x) ∧
      ((∀ s, s ∈ L ↔ s ∈ activeUpperVars ρPre r) →
        IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
          IsInfeasible (resolve (reduceSAT Cconfl C ρPre r L) Cconfl r) ρPre) := by
  classical
  let W (S : Finset n) := weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C
  have haux : ∀ (M : List n) (S : Finset n), M.Nodup → S ⊆ activeUpperVars ρPre r →
      (∀ t ∈ M, t ∈ activeUpperVars ρPre r ∧ t ∉ S) →
      (∀ x, IsBinaryVec x → C.Satisfies x → (reduceCTList (coefTightBin (W S)) M).Satisfies x) ∧
      (∀ x, IsBinaryVec x → C.Satisfies x →
        (reduceSAT Cconfl (coefTightBin (W S)) ρPre r M).Satisfies x) ∧
      (M.toFinset ∪ S = activeUpperVars ρPre r → IsFeasible Cconfl ρPre →
        IsInfeasible Cconfl ρPost →
        IsInfeasible (resolve (reduceSAT Cconfl (coefTightBin (W S)) ρPre r M) Cconfl r) ρPre) := by
    intro M; induction M with
    | nil =>
      intro S _ hSP _
      refine ⟨fun x hx hs ↦ (coefTightBin_weakenSet_satisfies h hSP).2 hx hs,
        fun x hx hs ↦ by
          rw [reduceSAT_nil, coefTightBin_idem]
          exact (coefTightBin_weakenSet_satisfies h hSP).2 hx hs,
        fun hcov hfeas hinf ↦ ?_⟩
      rw [reduceSAT_nil, coefTightBin_idem,
        show S = activeUpperVars ρPre r by simpa using hcov, ← reduceCTFull_def]
      exact (reduceCTFull_propagatesTightlyStep h).2.2.2 Cconfl hfeas hinf
    | cons t M ih =>
      intro S hnd hSP hM
      rcases List.nodup_cons.mp hnd with ⟨htM, hndM⟩
      rcases hM t List.mem_cons_self with ⟨htP, htS⟩
      have hstep := reduceCTStep_coefTightBin_weakenSet h htP htS hSP
      rcases ih (insert t S) hndM (Finset.insert_subset htP hSP) fun u hu ↦
        ⟨(hM u (List.mem_cons_of_mem t hu)).1, fun hm ↦ (Finset.mem_insert.mp hm).elim
          (fun e ↦ htM (e ▸ hu)) (hM u (List.mem_cons_of_mem t hu)).2⟩ with ⟨ihl, ihs, ihi⟩
      refine ⟨fun x hx hs ↦ by rw [reduceCTList_cons, hstep]; exact ihl x hx hs,
        fun x hx hs ↦ ?_, fun hcov hfeas hinf ↦ ?_⟩
      · rw [reduceSAT_cons]; split_ifs <;>
          [exact hstep ▸ ihs x hx hs; exact (coefTightBin_weakenSet_satisfies h hSP).2 hx hs]
      · rw [reduceSAT_cons]; split_ifs with hf
        · rw [hstep]; refine ihi ?_ hfeas hinf
          simp only [Finset.ext_iff, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
            at hcov ⊢
          exact fun j ↦ by have := hcov j; tauto
        · exact not_isFeasible_iff.mp hf
  cases L with
  | nil =>
    have hrhs_pos : 0 < C.rhs := by
      have hsum : 0 ≤ ∑ j ∈ activeUpperVars ρPre r, C.a j :=
        Finset.sum_nonneg fun s _ ↦ h.a_nonneg s
      linarith [(propBound_mem_Ioo_of_reasonForm h).1, (resMaxAct_eq_sum_activeUpperVars h).2]
    refine ⟨fun _ _ hs ↦ hs, fun x hx hs ↦ ?_, fun henum hfeas hinf ↦ ?_⟩
    · rw [reduceSAT_nil]
      exact coefTightBin_satisfies_of_isBinaryVec h.a_nonneg (le_of_lt hrhs_pos) hx hs
    · have hP : activeUpperVars ρPre r = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ List.not_mem_nil ((henum s).mpr hs)
      have hred_eq : reduceCTFull C ρPre r = coefTightBin C := by
        rw [reduceCTFull_def, hP]; congr 1; ext j <;> simp
      rw [reduceSAT_nil, ← hred_eq]
      exact (reduceCTFull_propagatesTightlyStep h).2.2.2 Cconfl hfeas hinf
  | cons s M =>
    rcases List.nodup_cons.mp hnodup with ⟨hsM, hndM⟩
    have hsP : s ∈ activeUpperVars ρPre r := hsub s List.mem_cons_self
    have hfirst : reduceCTStep C s = coefTightBin (W {s}) := by
      rw [reduceCTStep_def]; congr 1; ext j <;> [by_cases hjs : j = s <;> simp [W, hjs]; simp [W]]
    rcases haux M {s} hndM (Finset.singleton_subset_iff.mpr hsP) fun t ht ↦
      ⟨hsub t (List.mem_cons_of_mem s ht), fun hm ↦ hsM (Finset.mem_singleton.mp hm ▸ ht)⟩ with
      ⟨hl, hs, hi⟩
    refine ⟨fun x hx hs' ↦ by rw [reduceCTList_cons, hfirst]; exact hl x hx hs',
      fun x hx hsat ↦ ?_, fun henum hfeas hinf ↦ ?_⟩
    · rw [reduceSAT_cons]; split_ifs <;> [exact hfirst ▸ hs x hx hsat; exact hsat]
    · rw [reduceSAT_cons]; split_ifs with hf
      · rw [hfirst]; refine hi ?_ hfeas hinf
        ext j; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, ← henum j,
          List.mem_cons]; tauto
      · exact not_isFeasible_iff.mp hf

/-! ### Complemented MIR reduction and 1-row LP Gomory cut (`\label{prop:mirReduction}`) -/

/-- Complemented MIR reduced reason constraint
`x_r + ∑_{j ∉ P, j ≠ r} ψ(a_j) x_j - ∑_{j ∈ P} ψ(-a_j) x_j ≥ 1 - ∑_{j ∈ P} ψ(-a_j)`
where `P = activeUpperVars ρ r` and `ψ = mirCoeff (C.rhs - ∑_{j ∈ P} C.a j)`. -/
noncomputable def reasoncMIR {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  let P := activeUpperVars ρ r
  let bT := C.rhs - ∑ j ∈ P, C.a j
  { a := fun j ↦ @ite ℝ (j = r) (Classical.propDecidable (j = r)) 1
      (@ite ℝ (j ∈ P) (Classical.propDecidable (j ∈ P))
        (-mirCoeff bT (-C.a j)) (mirCoeff bT (C.a j)))
    rhs := 1 - ∑ j ∈ P, mirCoeff bT (-C.a j) }

@[simp] lemma reasoncMIR_a_self {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : (reasoncMIR C ρ r).a r = 1 := by simp [reasoncMIR]

@[simp] lemma reasoncMIR_a_of_mem {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) {r j : n} (hj : j ∈ activeUpperVars ρ r) :
    (reasoncMIR C ρ r).a j = -mirCoeff (C.rhs - ∑ k ∈ activeUpperVars ρ r, C.a k) (-C.a j) := by
  simp [reasoncMIR, (mem_activeUpperVars_iff.mp hj).1, hj]

@[simp] lemma reasoncMIR_a_of_notMem {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) {r j : n} (hjr : j ≠ r) (hj : j ∉ activeUpperVars ρ r) :
    (reasoncMIR C ρ r).a j = mirCoeff (C.rhs - ∑ k ∈ activeUpperVars ρ r, C.a k) (C.a j) := by
  simp [reasoncMIR, hjr, hj]

@[simp] lemma reasoncMIR_rhs {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    (reasoncMIR C ρ r).rhs = 1 - ∑ j ∈ activeUpperVars ρ r,
      mirCoeff (C.rhs - ∑ k ∈ activeUpperVars ρ r, C.a k) (-C.a j) := by rfl

/-- Under `ReasonForm C ρPre ρPost r`, complementing `activeUpperVars ρPre r` relative to upper
bound `1`, applying `mirCut Set.univ`, and complementing `activeUpperVars ρPre r` back equals
`reasoncMIR C ρPre r`. -/
theorem reasoncMIR_eq_complement_mir_complement {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    complementSet (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ))
      (mirCut Set.univ (complementSet (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ)) C)) =
      reasoncMIR C ρPre r := by
  have hC₁_rhs : (complementSet (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ)) C).rhs =
      C.rhs - ∑ j ∈ activeUpperVars ρPre r, C.a j := by simp
  have hceil1 : (⌈(complementSet (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ)) C).rhs⌉ : ℝ) = 1 := by
    rw [hC₁_rhs, ← (resMaxAct_eq_sum_activeUpperVars h).2, (fract_and_post_of_reasonForm h).2.2.1]
    norm_num
  ext j
  · by_cases hjr : j = r
    · subst hjr; have hrP := notMem_activeUpperVars_self ρPre j
      rw [complementSet_a_of_notMem _ _ hrP, mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j),
        complementSet_a_of_notMem _ _ hrP, (reasonForm_iff.mp h).2.2.2.1, mirCoeff_one,
        reasoncMIR_a_self]
    · by_cases hjP : j ∈ activeUpperVars ρPre r <;>
        simp [mirCut_a, hjr, hjP]
  · rw [complementSet_rhs, mirCut_rhs, hceil1, reasoncMIR_rhs]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun j hj ↦ by
      rw [mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j), complementSet_a_of_mem _ _ hj,
        hC₁_rhs, mul_one])

/-- Under `ReasonForm C ρPre ρPost r`, every binary vector `x ∈ {0, 1}^n` satisfying `C` also
satisfies `reasoncMIR C ρPre r`. -/
theorem reasoncMIR_satisfies {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) {x : n → ℝ}
    (hx : IsBinaryVec x) (hsat : C.Satisfies x) : (reasoncMIR C ρPre r).Satisfies x := by
  rw [← reasoncMIR_eq_complement_mir_complement h]
  let P := activeUpperVars ρPre r; let y := complementVec P (fun _ ↦ (1 : ℝ)) x
  rw [show x = complementVec P (fun _ ↦ (1 : ℝ)) y from
    (complementVec_involutive P (fun _ ↦ (1 : ℝ)) x).symm, complementSet_satisfies_iff]
  have hy_bin : IsBinaryVec y := isBinaryVec_complementVec P hx
  exact mirCut_satisfies
    (by rw [complementSet_rhs]
        simpa [← (resMaxAct_eq_sum_activeUpperVars h).2] using (fract_and_post_of_reasonForm h).2.1)
    (fun j ↦ (isUnitIntervalVec_iff.mp hy_bin.isUnitIntervalVec j).1)
    (binaryVec_mem_mixedIntPoints_univ hy_bin)
    ((complementSet_satisfies_iff P (fun _ ↦ (1 : ℝ)) C x).mpr hsat)

/-- Under `ReasonForm C ρPre ρPost r`, `propBound (reasoncMIR C ρPre r) ρPre r = 1`,
`reasoncMIR C ρPre r` propagates `r` tightly from `ρPre` to `ρPost`, and resolving `reasoncMIR`
against any conflict `Cconfl` (`IsFeasible Cconfl ρPre`, `IsInfeasible Cconfl ρPost`) produces a
locally infeasible constraint in `ρPre`. -/
theorem reasoncMIR_propagatesTightlyStep {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    propBound (reasoncMIR C ρPre r) ρPre r = 1 ∧
      IsTightProp Set.univ (reasoncMIR C ρPre r) ρPre r ∧
      PropagatesTightlyStep Set.univ (reasoncMIR C ρPre r) ρPre ρPost r ∧
      ∀ Cconfl : LinearConstraint n,
        IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
          IsInfeasible (resolve (reasoncMIR C ρPre r) Cconfl r) ρPre := by
  have hres := resMaxAct_eq_of_support_in_activeUpperVars h (activeUpperVars ρPre r)
    Finset.Subset.rfl (fun j hj ↦ by
      rw [reasoncMIR_a_of_mem C ρPre hj]
      exact neg_nonneg.mpr (mirCoeff_neg_nonpos _ (h.a_nonneg j)))
    (fun _ hj hnot ↦ False.elim (hnot hj))
  have hsum_eq : ∑ j ∈ activeUpperVars ρPre r, (reasoncMIR C ρPre r).a j =
      -∑ j ∈ activeUpperVars ρPre r,
        mirCoeff (C.rhs - ∑ k ∈ activeUpperVars ρPre r, C.a k) (-C.a j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ reasoncMIR_a_of_mem C ρPre hj
  have hpb1 : propBound (reasoncMIR C ρPre r) ρPre r = 1 := by
    rw [propBound_def, reasoncMIR_a_self, reasoncMIR_rhs, hres, EReal.toReal_coe, hsum_eq, div_one]
    ring
  rcases tightProp_and_resolve_infeasible_of_propBound_eq_one h
    (by rw [reasoncMIR_a_self]; norm_num) hpb1 with ⟨htight, hpt, hres_inf⟩
  exact ⟨hpb1, htight, hpt, fun Cconfl hfeas hinf ↦
    (hres_inf (conflict_a_neg_of_reasonForm h hfeas hinf) hinf).1⟩

/-- Optimal fractional vertex of the 1-row LP `min {x r | C.Satisfies x, x ∈ ρ.localBox}`, setting
`x_r = propBound C ρ r`, `x_j = 1` on `activeUpperVars ρ r`, and `x_j = 0` elsewhere. -/
noncomputable def oneRowOptVertex {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) (j : n) : ℝ :=
  @ite ℝ (j = r) (Classical.propDecidable (j = r)) (propBound C ρ r)
    (@ite ℝ (j ∈ activeUpperVars ρ r) (Classical.propDecidable _) 1 0)

@[simp] lemma oneRowOptVertex_self {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    oneRowOptVertex C ρ r r = propBound C ρ r := by simp [oneRowOptVertex]

@[simp] lemma oneRowOptVertex_of_mem {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) {r j : n} (hj : j ∈ activeUpperVars ρ r) :
    oneRowOptVertex C ρ r j = 1 := by simp [oneRowOptVertex, (mem_activeUpperVars_iff.mp hj).1, hj]

@[simp] lemma oneRowOptVertex_of_notMem {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) {r j : n} (hjr : j ≠ r) (hj : j ∉ activeUpperVars ρ r) :
    oneRowOptVertex C ρ r j = 0 := by simp [oneRowOptVertex, hjr, hj]

/-- Under `ReasonForm C ρPre ρPost r`, `oneRowOptVertex C ρPre r` is an exact-slack optimal
solution of `min {x r | C.Satisfies x, x ∈ ρPre.localBox}` that is fractional (`¬ IsBinaryVec`) and
strictly cut off by `reasoncMIR C ρPre r`. -/
theorem oneRowOptVertex_optimal_and_separated {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    oneRowOptVertex C ρPre r ∈ ρPre.localBox ∧ C.a ⬝ᵥ oneRowOptVertex C ρPre r = C.rhs ∧
      (∀ x ∈ ρPre.localBox, C.Satisfies x → oneRowOptVertex C ρPre r r ≤ x r) ∧
      ¬ IsBinaryVec (oneRowOptVertex C ρPre r) ∧
      ¬ (reasoncMIR C ρPre r).Satisfies (oneRowOptVertex C ρPre r) := by
  classical
  rcases propBound_mem_Ioo_of_reasonForm h with ⟨hpb0, hpb1⟩
  have hx_box : oneRowOptVertex C ρPre r ∈ ρPre.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j; by_cases hjr : j = r
    · subst hjr; rw [oneRowOptVertex_self, (reasonForm_iff.mp h).2.1, (reasonForm_iff.mp h).2.2.1]
      exact ⟨EReal.coe_le_coe_iff.mpr (le_of_lt hpb0), EReal.coe_le_coe_iff.mpr (le_of_lt hpb1)⟩
    · by_cases hjP : j ∈ activeUpperVars ρPre r
      · have hlu := (isExtendedBox_iff.mp h.boxPre j).1
        rw [(mem_activeUpperVars_iff.mp hjP).2] at hlu ⊢
        rw [oneRowOptVertex_of_mem C ρPre hjP]; exact ⟨hlu, le_rfl⟩
      · rcases h.u_eq_zero_of_notMem hjr hjP with ⟨hu0, hℓ0⟩
        rw [oneRowOptVertex_of_notMem C ρPre hjr hjP, hℓ0, hu0]; exact ⟨le_rfl, le_rfl⟩
  have hsplit : ∀ a : n → ℝ, a ⬝ᵥ oneRowOptVertex C ρPre r =
      a r * propBound C ρPre r + ∑ j ∈ activeUpperVars ρPre r, a j := fun a ↦ by
    rw [dotProduct_split_activeUpperVars a _ ρPre r, oneRowOptVertex_self]
    have h1 : ∑ j ∈ activeUpperVars ρPre r, a j * oneRowOptVertex C ρPre r j =
        ∑ j ∈ activeUpperVars ρPre r, a j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [oneRowOptVertex_of_mem C ρPre hj, mul_one]
    have h2 : ∑ j ∈ Finset.univ.erase r \ activeUpperVars ρPre r,
        a j * oneRowOptVertex C ρPre r j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [oneRowOptVertex_of_notMem C ρPre (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hj).1)
        (Finset.mem_sdiff.mp hj).2, mul_zero]
    rw [h1, h2, add_zero]
  refine ⟨hx_box, ?_, fun x hx hsat ↦ ?_, fun hbin ↦ ?_, ?_⟩
  · rw [hsplit, (reasonForm_iff.mp h).2.2.2.1, (resMaxAct_eq_sum_activeUpperVars h).2]; ring
  · rw [oneRowOptVertex_self]
    exact le_of_satisfies_of_pos (by rw [(reasonForm_iff.mp h).2.2.2.1]; norm_num)
      (resMaxAct_real_of_reasonForm h C).2 hx hsat
  · rcases (isBinary_iff _).mp (isBinaryVec_iff.mp hbin r) with h0 | h1 <;>
      [rw [oneRowOptVertex_self] at h0; rw [oneRowOptVertex_self] at h1] <;> linarith
  · rw [LinearConstraint.satisfies_iff, reasoncMIR_rhs, hsplit, reasoncMIR_a_self, one_mul,
      show ∑ j ∈ activeUpperVars ρPre r, (reasoncMIR C ρPre r).a j =
        -∑ j ∈ activeUpperVars ρPre r,
          mirCoeff (C.rhs - ∑ k ∈ activeUpperVars ρPre r, C.a k) (-C.a j) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ reasoncMIR_a_of_mem C ρPre hj]
    linarith

/-- Optimal simplex tableau row on `n ⊕ Unit` for the 1-row propagation LP, combining integer
structural variables `Sum.inl j` (after complementing `activeUpperVars ρ r`) with continuous
surplus slack variable `Sum.inr ()` (`s ≥ 0`) having coefficient `-1`. -/
noncomputable def oneRowTableau {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint (n ⊕ Unit) where
  a := Sum.elim (complementSet (activeUpperVars ρ r) (fun _ ↦ (1 : ℝ)) C).a (fun _ ↦ -1)
  rhs := (complementSet (activeUpperVars ρ r) (fun _ ↦ (1 : ℝ)) C).rhs

@[simp] lemma oneRowTableau_a_inl {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r j : n) :
    (oneRowTableau C ρ r).a (Sum.inl j) =
      (complementSet (activeUpperVars ρ r) (fun _ ↦ (1 : ℝ)) C).a j := by rfl

@[simp] lemma oneRowTableau_a_inr {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : (oneRowTableau C ρ r).a (Sum.inr ()) = -1 := by rfl

@[simp] lemma oneRowTableau_rhs {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    (oneRowTableau C ρ r).rhs =
      (complementSet (activeUpperVars ρ r) (fun _ ↦ (1 : ℝ)) C).rhs := by rfl

/-- Under `ReasonForm C ρPre ρPost r`, `(x, s)` satisfies the optimal 1-row LP tableau equation iff
`s = C.a ⬝ᵥ x - C.rhs`, and the Gomory mixed-integer cut
`mirCut (Set.range Sum.inl) (oneRowTableau C ρPre r)` gives continuous slack coefficient `0` and,
upon complementing `activeUpperVars ρPre r` back, equals `reasoncMIR C ρPre r`. -/
theorem gomoryTableau_eq_reasoncMIR {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    let gomory := mirCut (Set.range (Sum.inl : n → n ⊕ Unit)) (oneRowTableau C ρPre r)
    (∀ (x : n → ℝ) (s : ℝ), (oneRowTableau C ρPre r).a ⬝ᵥ
        Sum.elim (complementVec (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ)) x) (fun _ ↦ s) =
        (oneRowTableau C ρPre r).rhs ↔ s = C.a ⬝ᵥ x - C.rhs) ∧
      gomory.a (Sum.inr ()) = 0 ∧
      complementSet (activeUpperVars ρPre r) (fun _ ↦ (1 : ℝ))
        { a := fun j ↦ gomory.a (Sum.inl j), rhs := gomory.rhs } = reasoncMIR C ρPre r := by
  classical
  let P := activeUpperVars ρPre r
  have htab : ∀ (x : n → ℝ) (s : ℝ), (oneRowTableau C ρPre r).a ⬝ᵥ
        Sum.elim (complementVec P (fun _ ↦ (1 : ℝ)) x) (fun _ ↦ s) =
        (oneRowTableau C ρPre r).rhs ↔ s = C.a ⬝ᵥ x - C.rhs := fun x s ↦ by
    have hsplit : (oneRowTableau C ρPre r).a ⬝ᵥ
          Sum.elim (complementVec P (fun _ ↦ (1 : ℝ)) x) (fun _ ↦ s) =
        (complementSet P (fun _ ↦ (1 : ℝ)) C).a ⬝ᵥ complementVec P (fun _ ↦ (1 : ℝ)) x - s := by
      simp [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, P]
    have hcompl : (complementSet P (fun _ ↦ (1 : ℝ)) C).a ⬝ᵥ complementVec P (fun _ ↦ (1 : ℝ)) x -
        (complementSet P (fun _ ↦ (1 : ℝ)) C).rhs = C.a ⬝ᵥ x - C.rhs := by
      rw [dotProduct, dotProduct, complementSet_rhs, ← Finset.sum_sdiff (Finset.subset_univ P),
        ← Finset.sum_sdiff (Finset.subset_univ P)]
      have h1 : ∑ j ∈ Finset.univ \ P, (complementSet P (fun _ ↦ (1 : ℝ)) C).a j *
            complementVec P (fun _ ↦ (1 : ℝ)) x j = ∑ j ∈ Finset.univ \ P, C.a j * x j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      have h2 : ∑ j ∈ P, (complementSet P (fun _ ↦ (1 : ℝ)) C).a j *
            complementVec P (fun _ ↦ (1 : ℝ)) x j =
          (∑ j ∈ P, C.a j * x j) - ∑ j ∈ P, C.a j * 1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]; ring
      linarith
    rw [hsplit, oneRowTableau_rhs]; constructor <;> intro <;> linarith
  let gom := mirCut (Set.range (Sum.inl : n → n ⊕ Unit)) (oneRowTableau C ρPre r)
  have hinr : gom.a (Sum.inr ()) = 0 := by
    rw [mirCut_a, mirMixedCoeff_of_notMem (by simp), oneRowTableau_a_inr,
      mirContCoeff_of_nonpos _ (by norm_num)]
  have hproj : (⟨fun j ↦ gom.a (Sum.inl j), gom.rhs⟩ : LinearConstraint n) =
      mirCut Set.univ (complementSet P (fun _ ↦ (1 : ℝ)) C) := by
    ext j <;> [simp [gom, P, show (Sum.inl j : n ⊕ Unit) ∈ Set.range Sum.inl from ⟨j, rfl⟩];
      simp [gom, P]]
  exact ⟨htab, hinr, hproj ▸ reasoncMIR_eq_complement_mir_complement h⟩

/-! ### Normalized general-sign reason reductions and end-to-end Algorithm 1 soundness -/

/-- Complemented MIR reduction for arbitrary-sign binary reason constraints: normalizes `C` around
pivot `r` via `normalizeReason C r` and `complementNodeState`, applies `reasoncMIR`, and
complements negative-coefficient coordinates back. -/
noncomputable def cMIRReduceGeneral {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  if C.a r = 0 then C
  else complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
    (reasoncMIR (normalizeReason C r) (complementNodeState (negCoefVars C) ρ) r)

lemma cMIRReduceGeneral_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    cMIRReduceGeneral C ρ r =
      if C.a r = 0 then C
      else complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
        (reasoncMIR (normalizeReason C r) (complementNodeState (negCoefVars C) ρ) r) := by rfl

/-- Complete coefficient-tightening reduction for arbitrary-sign binary reason constraints via
`normalizeReason C r` and `complementNodeState`. -/
noncomputable def reduceCTFullGeneral {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  if C.a r = 0 then C
  else complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
    (reduceCTFull (normalizeReason C r) (complementNodeState (negCoefVars C) ρ) r)

private lemma complementSet_zero_one_resolve {n : Type*} (P : Finset n)
    (A B : LinearConstraint n) (r : n) :
    complementSet P (fun _ ↦ (1 : ℝ)) (resolve A B r) =
      resolve (complementSet P (fun _ ↦ (1 : ℝ)) A)
        (complementSet P (fun _ ↦ (1 : ℝ)) B) r := by
  have habsA : |(complementSet P (fun _ ↦ (1 : ℝ)) A).a r| = |A.a r| := by
    by_cases hr : r ∈ P <;> simp [hr]
  have habsB : |(complementSet P (fun _ ↦ (1 : ℝ)) B).a r| = |B.a r| := by
    by_cases hr : r ∈ P <;> simp [hr]
  ext j
  · by_cases hj : j ∈ P
    · simp [resolve_a, hj, habsA, habsB]; ring
    · simp [resolve_a, hj, habsA, habsB]
  · simp only [complementSet_rhs, resolve_rhs, mul_one, habsA, habsB]
    have hsum : ∑ j ∈ P, (resolve A B r).a j =
        |B.a r| * (∑ j ∈ P, A.a j) + |A.a r| * (∑ j ∈ P, B.a j) := by
      simp only [resolve_a, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]; ring

private lemma mem_complementNodeState_localBox_iff {n : Type*} {P : Finset n} {ρ : NodeState n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hbds : ∀ j, (ρ.ℓ j = 0 ∨ ρ.ℓ j = 1) ∧ (ρ.u j = 0 ∨ ρ.u j = 1)) {x : n → ℝ} :
    complementVec P (fun _ ↦ (1 : ℝ)) x ∈ (complementNodeState P ρ).localBox ↔
      x ∈ ρ.localBox := by
  rw [NodeState.mem_localBox_iff, NodeState.mem_localBox_iff]
  refine forall_congr' fun j ↦ ?_
  by_cases hj : j ∈ P
  · simp only [complementVec_of_mem _ _ hj, complementNodeState_ℓ_of_mem _ hj,
      complementNodeState_u_of_mem _ hj]
    have hlu := (isExtendedBox_iff.mp hbox j).1
    rcases hbds j with ⟨hℓ0 | hℓ1, hu0 | hu1⟩
    · rw [hℓ0, hu0]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte]
      change (((1 : ℝ) : EReal) ≤ ((1 - x j : ℝ) : EReal) ∧
          ((1 - x j : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)) ↔
        (((0 : ℝ) : EReal) ≤ ((x j : ℝ) : EReal) ∧ ((x j : ℝ) : EReal) ≤ ((0 : ℝ) : EReal))
      simp only [EReal.coe_le_coe_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [hℓ0, hu1]; simp only [eq_false ereal_zero_ne_one, ↓reduceIte]
      change (((0 : ℝ) : EReal) ≤ ((1 - x j : ℝ) : EReal) ∧
          ((1 - x j : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)) ↔
        (((0 : ℝ) : EReal) ≤ ((x j : ℝ) : EReal) ∧ ((x j : ℝ) : EReal) ≤ ((1 : ℝ) : EReal))
      simp only [EReal.coe_le_coe_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · rw [hℓ1, hu0] at hlu; exact False.elim (not_lt_of_ge hlu ereal_zero_lt_one)
    · rw [hℓ1, hu1]; simp only [↓reduceIte]
      change (((0 : ℝ) : EReal) ≤ ((1 - x j : ℝ) : EReal) ∧
          ((1 - x j : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)) ↔
        (((1 : ℝ) : EReal) ≤ ((x j : ℝ) : EReal) ∧ ((x j : ℝ) : EReal) ≤ ((1 : ℝ) : EReal))
      simp only [EReal.coe_le_coe_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · simp [hj]

private lemma isInfeasible_complementNodeState_iff {n : Type*} [Fintype n] (P : Finset n)
    {C : LinearConstraint n} {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hbds : ∀ j, (ρ.ℓ j = 0 ∨ ρ.ℓ j = 1) ∧ (ρ.u j = 0 ∨ ρ.u j = 1)) :
    IsInfeasible (complementSet P (fun _ ↦ (1 : ℝ)) C) (complementNodeState P ρ) ↔
      IsInfeasible C ρ := by
  have hboxC := (complementNodeState_isExtendedBox (P := P) hbox hbds).2
  rw [isInfeasible_iff_forall_not_satisfies hboxC, isInfeasible_iff_forall_not_satisfies hbox]
  constructor
  · intro h x hx hsat
    exact h (complementVec P (fun _ ↦ (1 : ℝ)) x)
      ((mem_complementNodeState_localBox_iff hbox hbds).mpr hx)
      ((complementSet_satisfies_iff P (fun _ ↦ (1 : ℝ)) C x).mpr hsat)
  · intro h y hy hsat
    let x := complementVec P (fun _ ↦ (1 : ℝ)) y
    have hy_eq : y = complementVec P (fun _ ↦ (1 : ℝ)) x :=
      (complementVec_involutive P (fun _ ↦ (1 : ℝ)) y).symm
    exact h x ((mem_complementNodeState_localBox_iff hbox hbds).mp (hy_eq ▸ hy))
      ((complementSet_satisfies_iff P (fun _ ↦ (1 : ℝ)) C x).mp (hy_eq ▸ hsat))

private lemma resolve_comm {n : Type*} (A B : LinearConstraint n) (r : n) :
    resolve A B r = resolve B A r := by
  ext <;> simp [add_comm]

private lemma binBounds_post_of_propagatesStep {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n}
    (hbds : ∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1))
    (hprop : PropagatesStep Set.univ C ρPre ρPost r) :
    ∀ j, (ρPost.ℓ j = 0 ∨ ρPost.ℓ j = 1) ∧ (ρPost.u j = 0 ∨ ρPost.u j = 1) := by
  rcases propagatesStep_iff.mp hprop with ⟨_, hboxPost, _, _, hsame, hdir⟩
  intro j; by_cases hjr : j = r
  · subst hjr; have hlu := (isExtendedBox_iff.mp hboxPost j).1
    rcases hdir with ⟨_, hlt, hℓ, hu⟩ | ⟨_, hlt, hu, hℓ⟩
    · rw [deducedLower_of_mem _ _ (Set.mem_univ j)] at hlt hℓ
      have hu1 : ρPre.u j = 1 := (hbds j).2.resolve_left fun hu0 ↦ by
        have hℓ0_le : (0 : EReal) ≤ ρPre.ℓ j := by
          rcases (hbds j).1 with h0 | h1
          · rw [h0]
          · rw [h1]; exact le_of_lt ereal_zero_lt_one
        have hle0 : ((⌈propBound C ρPre j⌉ : ℝ) : EReal) ≤ 0 :=
          calc ((⌈propBound C ρPre j⌉ : ℝ) : EReal)
              = ρPost.ℓ j := hℓ.symm
            _ ≤ ρPost.u j := hlu
            _ = ρPre.u j := hu
            _ = 0 := hu0
        exact absurd (lt_of_le_of_lt hℓ0_le (lt_of_lt_of_le hlt hle0)) (lt_irrefl (0 : EReal))
      have hℓ0 : ρPre.ℓ j = 0 := (hbds j).1.resolve_right fun h1 ↦ by
        have hlt1 : (1 : EReal) < ((⌈propBound C ρPre j⌉ : ℝ) : EReal) := h1 ▸ hlt
        have hle1 : ((⌈propBound C ρPre j⌉ : ℝ) : EReal) ≤ 1 :=
          calc ((⌈propBound C ρPre j⌉ : ℝ) : EReal)
              = ρPost.ℓ j := hℓ.symm
            _ ≤ ρPost.u j := hlu
            _ = ρPre.u j := hu
            _ = 1 := hu1
        exact absurd (lt_of_lt_of_le hlt1 hle1) (lt_irrefl (1 : EReal))
      have hc_pos : 0 < ⌈propBound C ρPre j⌉ := by
        rw [hℓ0] at hlt
        exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
      have hc_le1 : ⌈propBound C ρPre j⌉ ≤ 1 := by
        have hle : ((⌈propBound C ρPre j⌉ : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
          simpa [hℓ, hu, hu1] using hlu
        exact_mod_cast EReal.coe_le_coe_iff.mp hle
      have hc1 : ⌈propBound C ρPre j⌉ = 1 := by omega
      rw [hℓ, hc1, hu, hu1]; exact ⟨Or.inr (by norm_num), Or.inr rfl⟩
    · rw [deducedUpper_of_mem _ _ (Set.mem_univ j)] at hlt hu
      have hℓ0 : ρPre.ℓ j = 0 := (hbds j).1.resolve_right fun hℓ1 ↦ by
        have hu_le1 : ρPre.u j ≤ 1 := by
          rcases (hbds j).2 with hu0 | hu1
          · rw [hu0]; exact le_of_lt ereal_zero_lt_one
          · rw [hu1]
        have h1_le : (1 : EReal) ≤ ((⌊propBound C ρPre j⌋ : ℝ) : EReal) :=
          calc (1 : EReal) = ρPre.ℓ j := hℓ1.symm
            _ = ρPost.ℓ j := hℓ.symm
            _ ≤ ρPost.u j := hlu
            _ = ((⌊propBound C ρPre j⌋ : ℝ) : EReal) := hu
        exact absurd (lt_of_le_of_lt h1_le (lt_of_lt_of_le hlt hu_le1)) (lt_irrefl (1 : EReal))
      have hu1 : ρPre.u j = 1 := (hbds j).2.resolve_left fun hu0 ↦ by
        have h0_le : ((0 : ℝ) : EReal) ≤ ((⌊propBound C ρPre j⌋ : ℝ) : EReal) := by
          simpa [hℓ, hℓ0, hu] using hlu
        have hlt0 : ((⌊propBound C ρPre j⌋ : ℝ) : EReal) < 0 := hu0 ▸ hlt
        exact absurd (lt_of_le_of_lt h0_le hlt0) (lt_irrefl (0 : EReal))
      have hf_ge : 0 ≤ ⌊propBound C ρPre j⌋ := by
        have h0_le : ((0 : ℝ) : EReal) ≤ ((⌊propBound C ρPre j⌋ : ℝ) : EReal) := by
          simpa [hℓ, hℓ0, hu] using hlu
        exact_mod_cast EReal.coe_le_coe_iff.mp h0_le
      have hf_lt : ⌊propBound C ρPre j⌋ < 1 := by
        rw [hu1] at hlt
        exact_mod_cast EReal.coe_lt_coe_iff.mp hlt
      have hf0 : ⌊propBound C ρPre j⌋ = 0 := by omega
      rw [hℓ, hℓ0, hu, hf0]; exact ⟨Or.inl rfl, Or.inl (by norm_num)⟩
  · rcases hsame j hjr with ⟨hℓj, huj⟩; rw [hℓj, huj]; exact hbds j

/-- Binary validity and resolution-infeasibility preservation for `cMIRReduceGeneral`. -/
theorem cMIRReduceGeneral_valid_and_infeasible {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hbds : ∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1))
    (hprop : PropagatesStep Set.univ C ρPre ρPost r)
    (hntight : ¬ IsTightProp Set.univ C ρPre r) :
    (∀ x, IsBinaryVec x → C.Satisfies x → (cMIRReduceGeneral C ρPre r).Satisfies x) ∧
      ∀ {Cconfl : LinearConstraint n}, IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
        IsInfeasible (resolve Cconfl (cMIRReduceGeneral C ρPre r) r) ρPre := by
  have har0 : C.a r ≠ 0 := by
    rcases (propagatesStep_iff.mp hprop).2.2.2.2.2 with ⟨hp, _⟩ | ⟨hn, _⟩ <;> linarith
  have hrf := normalizeReason_reasonForm hbds hprop hntight
  have hbinPre : IsExtendedBox ρPre.ℓ ρPre.u := (propagatesStep_iff.mp hprop).1
  have hbinPost : IsExtendedBox ρPost.ℓ ρPost.u := (propagatesStep_iff.mp hprop).2.1
  have hbdsPost := binBounds_post_of_propagatesStep hbds hprop
  constructor
  · intro x hx hsat
    simp only [cMIRReduceGeneral, har0, ↓reduceIte]
    let y := complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) x
    have hx_eq : x = complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) y :=
      (complementVec_involutive (negCoefVars C) (fun _ ↦ (1 : ℝ)) x).symm
    rw [hx_eq, complementSet_satisfies_iff]
    exact reasoncMIR_satisfies hrf (isBinaryVec_complementVec (negCoefVars C) hx)
      ((normalizeReason_satisfies_iff har0).2.2 x |>.mpr hsat)
  · intro Cconfl hfeas hinf
    simp only [cMIRReduceGeneral, har0, ↓reduceIte]
    have hfeas₁ : IsFeasible (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl)
        (complementNodeState (negCoefVars C) ρPre) := by
      by_contra hnot
      exact (not_isFeasible_iff.mpr ((isInfeasible_complementNodeState_iff (negCoefVars C)
        hbinPre hbds).mp (not_isFeasible_iff.mp hnot))) hfeas
    have hinf₁ : IsInfeasible (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl)
        (complementNodeState (negCoefVars C) ρPost) :=
      (isInfeasible_complementNodeState_iff (negCoefVars C) hbinPost hbdsPost).mpr hinf
    have hres_inf := (reasoncMIR_propagatesTightlyStep hrf).2.2.2 _ hfeas₁ hinf₁
    have hcomm : complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
          (resolve Cconfl (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
            (reasoncMIR (normalizeReason C r) (complementNodeState (negCoefVars C) ρPre) r)) r) =
        resolve (reasoncMIR (normalizeReason C r) (complementNodeState (negCoefVars C) ρPre) r)
          (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl) r := by
      rw [complementSet_zero_one_resolve, complementSet_involutive, resolve_comm]
    exact (isInfeasible_complementNodeState_iff (negCoefVars C) hbinPre hbds).mp
      (hcomm ▸ hres_inf)

/-- Binary validity and resolution-infeasibility preservation for `reduceCTFullGeneral`. -/
theorem reduceCTFullGeneral_valid_and_infeasible {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hbds : ∀ j, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1))
    (hprop : PropagatesStep Set.univ C ρPre ρPost r)
    (hntight : ¬ IsTightProp Set.univ C ρPre r) :
    (∀ x, IsBinaryVec x → C.Satisfies x → (reduceCTFullGeneral C ρPre r).Satisfies x) ∧
      ∀ {Cconfl : LinearConstraint n}, IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
        IsInfeasible (resolve Cconfl (reduceCTFullGeneral C ρPre r) r) ρPre := by
  have har0 : C.a r ≠ 0 := by
    rcases (propagatesStep_iff.mp hprop).2.2.2.2.2 with ⟨hp, _⟩ | ⟨hn, _⟩ <;> linarith
  have hrf := normalizeReason_reasonForm hbds hprop hntight
  have hbinPre : IsExtendedBox ρPre.ℓ ρPre.u := (propagatesStep_iff.mp hprop).1
  have hbinPost : IsExtendedBox ρPost.ℓ ρPost.u := (propagatesStep_iff.mp hprop).2.1
  have hbdsPost := binBounds_post_of_propagatesStep hbds hprop
  constructor
  · intro x hx hsat
    simp only [reduceCTFullGeneral, har0, ↓reduceIte]
    let y := complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) x
    have hx_eq : x = complementVec (negCoefVars C) (fun _ ↦ (1 : ℝ)) y :=
      (complementVec_involutive (negCoefVars C) (fun _ ↦ (1 : ℝ)) x).symm
    rw [hx_eq, complementSet_satisfies_iff]
    exact (reduceCTFull_propagatesTightlyStep hrf).1 y
      (isBinaryVec_complementVec (negCoefVars C) hx)
      ((normalizeReason_satisfies_iff har0).2.2 x |>.mpr hsat)
  · intro Cconfl hfeas hinf
    simp only [reduceCTFullGeneral, har0, ↓reduceIte]
    have hfeas₁ : IsFeasible (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl)
        (complementNodeState (negCoefVars C) ρPre) := by
      by_contra hnot
      exact (not_isFeasible_iff.mpr ((isInfeasible_complementNodeState_iff (negCoefVars C)
        hbinPre hbds).mp (not_isFeasible_iff.mp hnot))) hfeas
    have hinf₁ : IsInfeasible (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl)
        (complementNodeState (negCoefVars C) ρPost) :=
      (isInfeasible_complementNodeState_iff (negCoefVars C) hbinPost hbdsPost).mpr hinf
    have hres_inf := (reduceCTFull_propagatesTightlyStep hrf).2.2.2 _ hfeas₁ hinf₁
    have hcomm : complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
          (resolve Cconfl (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ))
            (reduceCTFull (normalizeReason C r) (complementNodeState (negCoefVars C) ρPre) r)) r) =
        resolve (reduceCTFull (normalizeReason C r) (complementNodeState (negCoefVars C) ρPre) r)
          (complementSet (negCoefVars C) (fun _ ↦ (1 : ℝ)) Cconfl) r := by
      rw [complementSet_zero_one_resolve, complementSet_involutive, resolve_comm]
    exact (isInfeasible_complementNodeState_iff (negCoefVars C) hbinPre hbds).mp
      (hcomm ▸ hres_inf)

/-- Reduction operator for `conflictAnalysisLoop` using `cMIRReduceGeneral` whenever `Creason`
propagates `(stateOf idx).varidx` non-tightly from `{0, 1}` bounds at `predIdx idx`, leaving
tight propagations unchanged. -/
noncomputable def cMIRReduceOp {n : Type*} [Fintype n]
    (stateOf : StateIndex → NodeState n) (predIdx : StateIndex → StateIndex) :
    LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n :=
  fun Creason _ idx ↦
    match (stateOf idx).varidx with
    | none => Creason
    | some r =>
      @ite _ (PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
          ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
          ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
            ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1))
        (Classical.propDecidable _)
        (cMIRReduceGeneral Creason (stateOf (predIdx idx)) r) Creason

/-- Reduction operator for `conflictAnalysisLoop` using `reduceCTFullGeneral` whenever `Creason`
propagates `(stateOf idx).varidx` non-tightly from `{0, 1}` bounds at `predIdx idx`, leaving
tight propagations unchanged. -/
noncomputable def ctFullReduceOp {n : Type*} [Fintype n]
    (stateOf : StateIndex → NodeState n) (predIdx : StateIndex → StateIndex) :
    LinearConstraint n → LinearConstraint n → StateIndex → LinearConstraint n :=
  fun Creason _ idx ↦
    match (stateOf idx).varidx with
    | none => Creason
    | some r =>
      @ite _ (PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
          ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
          ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
            ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1))
        (Classical.propDecidable _)
        (reduceCTFullGeneral Creason (stateOf (predIdx idx)) r) Creason

/-- End-to-end soundness of Algorithm 1 (`\label{algo:CA}`) instantiated with complemented MIR
reason reduction (`cMIRReduceOp`) on a pure-binary propagation trace: returns a learned constraint
within `states.card` iterations that is valid on `P.IsFeasible` and satisfies the
FUIP/global-infeasibility/root-decision postcondition. -/
theorem conflictAnalysisLoop_cMIR_sound {m n : Type*} [Fintype n] (P : MixedIntegerProgram m n)
    (hbinP : P.IsPureBinaryProgram) (states : Finset StateIndex)
    (stateOf : StateIndex → NodeState n) (predIdx : StateIndex → StateIndex)
    (isAsserting : LinearConstraint n → Prop)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (hstr_valid : ∀ C, (∀ x, P.IsFeasible x → C.Satisfies x) →
      ∀ x, P.IsFeasible x → (strengthenOp C).Satisfies x)
    (hstr_inf : ∀ C ρ, IsExtendedBox ρ.ℓ ρ.u → IsInfeasible C ρ → IsInfeasible (strengthenOp C) ρ)
    (hbds : ∀ idx ∈ states, ∀ j, ((stateOf idx).ℓ j = 0 ∨ (stateOf idx).ℓ j = 1) ∧
      ((stateOf idx).u j = 0 ∨ (stateOf idx).u j = 1))
    (hpropTrace : ∀ idx ∈ states, ∀ r Creason,
      (stateOf idx).varidx = some r → (stateOf idx).reason = some Creason →
      predIdx idx ∈ states ∧ predIdx idx < idx ∧
        PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r)
    (hreasons : ∀ idx ∈ states, ∀ Creason, (stateOf idx).reason = some Creason →
      ∀ x, P.IsFeasible x → Creason.Satisfies x)
    {Cconfl : LinearConstraint n} (hconfl : ∀ x, P.IsFeasible x → Cconfl.Satisfies x)
    (hne₀ : (infeasStates states stateOf Cconfl).Nonempty) :
    let reduceOp := cMIRReduceOp stateOf predIdx
    let Clearn := conflictAnalysisLoop P.ℓ P.u states stateOf isAsserting reduceOp
      strengthenOp Cconfl
    conflictAnalysisSteps P.ℓ P.u states stateOf isAsserting reduceOp strengthenOp Cconfl ≤
        states.card ∧
      (∀ x, P.IsFeasible x → Clearn.Satisfies x) ∧
      ∃ hne : (infeasStates states stateOf Clearn).Nonempty,
        isAsserting Clearn ∨ IsInfeasible Clearn (NodeState.ofBounds P.ℓ P.u) ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne)).varidx = none ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne)).reason = none := by
  intro reduceOp Clearn
  have hvalid : ∀ x, P.IsFeasible x → Clearn.Satisfies x := by
    refine conflictAnalysisLoop_valid P states stateOf isAsserting reduceOp strengthenOp hreasons
      (fun Creason _ idx _ hCr _ x hx ↦ ?_) hstr_valid hconfl
    dsimp only [reduceOp, cMIRReduceOp]
    rcases (stateOf idx).varidx with _ | r
    · exact hCr x hx
    · dsimp only
      split_ifs with hcond
      · have hxbin : IsBinaryVec x := isBinaryVec_iff.mpr fun j ↦
          P.isBinary_of_isMixedBinaryProgram
            (MixedIntegerProgram.isPureBinaryProgram_iff.mp hbinP).1 hx
            ((MixedIntegerProgram.isPureBinaryProgram_iff.mp hbinP).2.symm ▸ Set.mem_univ j)
        exact (cMIRReduceGeneral_valid_and_infeasible hcond.2.2 hcond.1 hcond.2.1).1
          x hxbin (hCr x hx)
      · exact hCr x hx
  have hpost := conflictAnalysisLoop_postcondition P.ℓ P.u states stateOf isAsserting reduceOp
    strengthenOp (fun Ccur hne r Creason _ hvar hrsn ↦ ?_) hne₀
  · exact ⟨conflictAnalysisSteps_le_card _ _ _ _ _ _ _ _, hvalid, hpost⟩
  · let idx := (infeasStates states stateOf Ccur).min' hne
    have hidx_mem := (mem_infeasStates_iff.mp ((infeasStates states stateOf Ccur).min'_mem hne)).1
    have hidx_inf := (mem_infeasStates_iff.mp ((infeasStates states stateOf Ccur).min'_mem hne)).2
    rcases hpropTrace idx hidx_mem r Creason hvar hrsn with ⟨hpred_mem, hpred_lt, hprop⟩
    have hfeas_pred : IsFeasible Ccur (stateOf (predIdx idx)) := by
      by_contra hnot
      have hle := (infeasStates states stateOf Ccur).min'_le (predIdx idx)
        (mem_infeasStates_iff.mpr ⟨hpred_mem, not_isFeasible_iff.mp hnot⟩)
      exact not_le_of_gt hpred_lt hle
    have hbox_pred := (propagatesStep_iff.mp hprop).1
    have hinf_res :
        IsInfeasible (resolve Ccur (reduceOp Creason Ccur idx) r) (stateOf (predIdx idx)) := by
      dsimp only [reduceOp, cMIRReduceOp]; rw [hvar]; dsimp only
      by_cases htight : IsTightProp Set.univ Creason (stateOf (predIdx idx)) r
      · have hc : ¬ (PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
            ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
            ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
              ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1)) :=
          fun hc' ↦ hc'.2.1 htight
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), resolve_comm]
        exact (tight_prop_resolution (propagatesTightlyStep_iff.mpr ⟨hprop, htight⟩)
          hfeas_pred hidx_inf).2.1
      · have hc : PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
            ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
            ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
              ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1) :=
          ⟨hprop, htight, hbds _ hpred_mem⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact (cMIRReduceGeneral_valid_and_infeasible hc.2.2 hprop htight).2 hfeas_pred hidx_inf
    exact ⟨predIdx idx, mem_infeasStates_iff.mpr ⟨hpred_mem, hstr_inf _ _ hbox_pred hinf_res⟩,
      hpred_lt⟩

/-- End-to-end soundness of Algorithm 1 (`\label{algo:CA}`) instantiated with complete
coefficient-tightening reduction (`ctFullReduceOp`) on a pure-binary propagation trace. -/
theorem conflictAnalysisLoop_reduceCTFull_sound {m n : Type*} [Fintype n]
    (P : MixedIntegerProgram m n) (hbinP : P.IsPureBinaryProgram) (states : Finset StateIndex)
    (stateOf : StateIndex → NodeState n) (predIdx : StateIndex → StateIndex)
    (isAsserting : LinearConstraint n → Prop)
    (strengthenOp : LinearConstraint n → LinearConstraint n)
    (hstr_valid : ∀ C, (∀ x, P.IsFeasible x → C.Satisfies x) →
      ∀ x, P.IsFeasible x → (strengthenOp C).Satisfies x)
    (hstr_inf : ∀ C ρ, IsExtendedBox ρ.ℓ ρ.u → IsInfeasible C ρ → IsInfeasible (strengthenOp C) ρ)
    (hbds : ∀ idx ∈ states, ∀ j, ((stateOf idx).ℓ j = 0 ∨ (stateOf idx).ℓ j = 1) ∧
      ((stateOf idx).u j = 0 ∨ (stateOf idx).u j = 1))
    (hpropTrace : ∀ idx ∈ states, ∀ r Creason,
      (stateOf idx).varidx = some r → (stateOf idx).reason = some Creason →
      predIdx idx ∈ states ∧ predIdx idx < idx ∧
        PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r)
    (hreasons : ∀ idx ∈ states, ∀ Creason, (stateOf idx).reason = some Creason →
      ∀ x, P.IsFeasible x → Creason.Satisfies x)
    {Cconfl : LinearConstraint n} (hconfl : ∀ x, P.IsFeasible x → Cconfl.Satisfies x)
    (hne₀ : (infeasStates states stateOf Cconfl).Nonempty) :
    let reduceOp := ctFullReduceOp stateOf predIdx
    let Clearn := conflictAnalysisLoop P.ℓ P.u states stateOf isAsserting reduceOp
      strengthenOp Cconfl
    conflictAnalysisSteps P.ℓ P.u states stateOf isAsserting reduceOp strengthenOp Cconfl ≤
        states.card ∧
      (∀ x, P.IsFeasible x → Clearn.Satisfies x) ∧
      ∃ hne : (infeasStates states stateOf Clearn).Nonempty,
        isAsserting Clearn ∨ IsInfeasible Clearn (NodeState.ofBounds P.ℓ P.u) ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne)).varidx = none ∨
          (stateOf ((infeasStates states stateOf Clearn).min' hne)).reason = none := by
  intro reduceOp Clearn
  have hvalid : ∀ x, P.IsFeasible x → Clearn.Satisfies x := by
    refine conflictAnalysisLoop_valid P states stateOf isAsserting reduceOp strengthenOp hreasons
      (fun Creason _ idx _ hCr _ x hx ↦ ?_) hstr_valid hconfl
    dsimp only [reduceOp, ctFullReduceOp]
    rcases (stateOf idx).varidx with _ | r
    · exact hCr x hx
    · dsimp only
      split_ifs with hcond
      · have hxbin : IsBinaryVec x := isBinaryVec_iff.mpr fun j ↦
          P.isBinary_of_isMixedBinaryProgram
            (MixedIntegerProgram.isPureBinaryProgram_iff.mp hbinP).1 hx
            ((MixedIntegerProgram.isPureBinaryProgram_iff.mp hbinP).2.symm ▸ Set.mem_univ j)
        exact (reduceCTFullGeneral_valid_and_infeasible hcond.2.2 hcond.1 hcond.2.1).1
          x hxbin (hCr x hx)
      · exact hCr x hx
  have hpost := conflictAnalysisLoop_postcondition P.ℓ P.u states stateOf isAsserting reduceOp
    strengthenOp (fun Ccur hne r Creason _ hvar hrsn ↦ ?_) hne₀
  · exact ⟨conflictAnalysisSteps_le_card _ _ _ _ _ _ _ _, hvalid, hpost⟩
  · let idx := (infeasStates states stateOf Ccur).min' hne
    have hidx_mem := (mem_infeasStates_iff.mp ((infeasStates states stateOf Ccur).min'_mem hne)).1
    have hidx_inf := (mem_infeasStates_iff.mp ((infeasStates states stateOf Ccur).min'_mem hne)).2
    rcases hpropTrace idx hidx_mem r Creason hvar hrsn with ⟨hpred_mem, hpred_lt, hprop⟩
    have hfeas_pred : IsFeasible Ccur (stateOf (predIdx idx)) := by
      by_contra hnot
      have hle := (infeasStates states stateOf Ccur).min'_le (predIdx idx)
        (mem_infeasStates_iff.mpr ⟨hpred_mem, not_isFeasible_iff.mp hnot⟩)
      exact not_le_of_gt hpred_lt hle
    have hbox_pred := (propagatesStep_iff.mp hprop).1
    have hinf_res :
        IsInfeasible (resolve Ccur (reduceOp Creason Ccur idx) r) (stateOf (predIdx idx)) := by
      dsimp only [reduceOp, ctFullReduceOp]; rw [hvar]; dsimp only
      by_cases htight : IsTightProp Set.univ Creason (stateOf (predIdx idx)) r
      · have hc : ¬ (PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
            ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
            ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
              ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1)) :=
          fun hc' ↦ hc'.2.1 htight
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), resolve_comm]
        exact (tight_prop_resolution (propagatesTightlyStep_iff.mpr ⟨hprop, htight⟩)
          hfeas_pred hidx_inf).2.1
      · have hc : PropagatesStep Set.univ Creason (stateOf (predIdx idx)) (stateOf idx) r ∧
            ¬ IsTightProp Set.univ Creason (stateOf (predIdx idx)) r ∧
            ∀ j, ((stateOf (predIdx idx)).ℓ j = 0 ∨ (stateOf (predIdx idx)).ℓ j = 1) ∧
              ((stateOf (predIdx idx)).u j = 0 ∨ (stateOf (predIdx idx)).u j = 1) :=
          ⟨hprop, htight, hbds _ hpred_mem⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact (reduceCTFullGeneral_valid_and_infeasible hc.2.2 hprop htight).2 hfeas_pred hidx_inf
    exact ⟨predIdx idx, mem_infeasStates_iff.mpr ⟨hpred_mem, hstr_inf _ _ hbox_pred hinf_res⟩,
      hpred_lt⟩

/-- Concrete non-vacuity execution of `conflictAnalysisLoop_cMIR_sound` on Example 1 (`Fin 5`):
starting from `ex1Conflict` at `toLex (1, 1)` (`ex1PostState`), one iteration resolves `ex1Conflict`
with `cMIRReduceGeneral ex1Reason ex1PreState 2` (`x₀ + x₂ ≥ 1`) to yield `3 x₀ + x₃ + x₄ ≥ 3`,
which is globally valid on `{ex1Reason, ex1Conflict} ∩ {0, 1}⁵` and infeasible at branching state
`toLex (1, 0)` (`ex1PreState`). -/
theorem ex1_conflictAnalysisLoop_cMIR :
    let P : MixedIntegerProgram (Fin 2) (Fin 5) :=
      { c := 0, A := Matrix.of ![ex1Reason.a, ex1Conflict.a],
        b := ![ex1Reason.rhs, ex1Conflict.rhs], ℓ := fun _ ↦ 0, u := fun _ ↦ 1, I := Set.univ }
    let i₀ : StateIndex := toLex (1, 0)
    let i₁ : StateIndex := toLex (1, 1)
    let states : Finset StateIndex := {i₀, i₁}
    let stateOf : StateIndex → NodeState (Fin 5) := fun i ↦
      if i = i₀ then { ℓ := ex1PreState.ℓ, u := ex1PreState.u, varidx := some 0, reason := none }
      else { ℓ := ex1PostState.ℓ, u := ex1PostState.u, varidx := some 2, reason := some ex1Reason }
    let predIdx : StateIndex → StateIndex := fun _ ↦ i₀
    let Clearn := conflictAnalysisLoop P.ℓ P.u states stateOf (fun _ ↦ False)
      (cMIRReduceOp stateOf predIdx) id ex1Conflict
    P.IsPureBinaryProgram ∧
      conflictAnalysisSteps P.ℓ P.u states stateOf (fun _ ↦ False)
        (cMIRReduceOp stateOf predIdx) id ex1Conflict = 1 ∧
      Clearn = ⟨![3, 0, 0, 1, 1], 3⟩ ∧
      (∀ x, P.IsFeasible x → Clearn.Satisfies x) ∧
      IsInfeasible Clearn (stateOf i₀) := by
  intro P i₀ i₁ states stateOf predIdx Clearn
  have hPbin : P.IsPureBinaryProgram :=
    MixedIntegerProgram.isPureBinaryProgram_iff.mpr
      ⟨MixedIntegerProgram.isMixedBinaryProgram_iff.mpr fun _ _ ↦ ⟨rfl, rfl⟩, rfl⟩
  have hs0 : stateOf i₀ = NodeState.mk ex1PreState.ℓ ex1PreState.u (some 0) none := by
    simp [stateOf, i₀]
  have hi10 : i₁ ≠ i₀ := toLex.injective.ne (by decide)
  have hs1 : stateOf i₁ = NodeState.mk ex1PostState.ℓ ex1PostState.u (some 2) (some ex1Reason) := by
    simp only [stateOf, hi10, ↓reduceIte]
  have hmax_eq0 : ∀ D : LinearConstraint (Fin 5), maxAct D (stateOf i₀) = maxAct D ex1PreState :=
    fun D ↦ by rw [maxAct_def, maxAct_def, hs0]
  have hmax_eq1 : ∀ D : LinearConstraint (Fin 5), maxAct D (stateOf i₁) = maxAct D ex1PostState :=
    fun D ↦ by rw [maxAct_def, maxAct_def, hs1]
  have hres_eq0 : ∀ (D : LinearConstraint (Fin 5)) r,
      resMaxAct D (stateOf i₀) r = resMaxAct D ex1PreState r :=
    fun D r ↦ by rw [resMaxAct_def, resMaxAct_def, hs0]
  have hpb_eq0 : ∀ (D : LinearConstraint (Fin 5)) r,
      propBound D (stateOf i₀) r = propBound D ex1PreState r :=
    fun D r ↦ by rw [propBound_def, propBound_def, hres_eq0]
  have hdedL_eq0 : deducedLower Set.univ ex1Reason (stateOf i₀) 2 =
      deducedLower Set.univ ex1Reason ex1PreState 2 := by
    rw [deducedLower_of_mem _ _ (Set.mem_univ 2), deducedLower_of_mem _ _ (Set.mem_univ 2), hpb_eq0]
  have hdedU_eq0 : deducedUpper Set.univ ex1Reason (stateOf i₀) 2 =
      deducedUpper Set.univ ex1Reason ex1PreState 2 := by
    rw [deducedUpper_of_mem _ _ (Set.mem_univ 2), deducedUpper_of_mem _ _ (Set.mem_univ 2), hpb_eq0]
  have hstep1 : PropagatesStep Set.univ ex1Reason (stateOf i₀) (stateOf i₁) 2 := by
    rcases propagatesStep_iff.mp ex1_propagatesStep with ⟨hb1, hb2, hf, hr, hsm, hdir⟩
    refine propagatesStep_iff.mpr
      ⟨by rw [hs0]; exact hb1, by rw [hs1]; exact hb2,
       by rw [isFeasible_iff, hmax_eq0]; exact isFeasible_iff.mp hf,
       by rw [hres_eq0]; exact hr, fun j hj ↦ by simpa [hs0, hs1] using hsm j hj, ?_⟩
    rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
    · exact Or.inl ⟨ha, by rw [hdedL_eq0, hs0]; exact hlt,
        by rw [hdedL_eq0, hs1]; exact hℓ, by rw [hs1, hs0]; exact hu⟩
    · exact Or.inr ⟨ha, by rw [hdedU_eq0, hs0]; exact hlt,
        by rw [hdedU_eq0, hs1]; exact hu, by rw [hs1, hs0]; exact hℓ⟩
  have hnt1 : ¬ IsTightProp Set.univ ex1Reason (stateOf i₀) 2 := by
    simpa [isTightProp_iff, hpb_eq0] using ex1_not_isTightProp
  have hfeas0 : IsFeasible ex1Conflict (stateOf i₀) := by
    rw [isFeasible_iff, hmax_eq0]; exact isFeasible_iff.mp ex1_conflict_pre_post.1
  have hinf1 : IsInfeasible ex1Conflict (stateOf i₁) := by
    rw [isInfeasible_iff, hmax_eq1]; exact isInfeasible_iff.mp ex1_conflict_pre_post.2
  have hred_eq : cMIRReduceGeneral ex1Reason (stateOf i₀) 2 = ⟨![1, 0, 1, 0, 0], 1⟩ := by
    have hP_empty : negCoefVars ex1Reason = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      rw [mem_negCoefVars_iff, ex1Reason_a] at hj
      fin_cases j <;> norm_num at hj
    have hnorm : normalizeReason ex1Reason 2 = ⟨![1 / 2, 1 / 2, 1, 0, 0], 1⟩ := by
      ext j
      · rw [normalizeReason_def, LinearConstraint.scale_a,
          complementSet_a_of_notMem _ _ (hP_empty ▸ Finset.notMem_empty j), ex1Reason_a]
        fin_cases j <;> simp
      · rw [normalizeReason_def, LinearConstraint.scale_rhs, complementSet_rhs, hP_empty,
          Finset.sum_empty, sub_zero, ex1Reason_a, ex1Reason_rhs]
        norm_num
    have hact : activeUpperVars (complementNodeState ∅ (stateOf i₀)) 2 = {1, 3, 4} := by
      ext j; rw [mem_activeUpperVars_iff, complementNodeState_u_of_notMem _ (Finset.notMem_empty j),
        hs0]
      fin_cases j <;> simp
    have hsum_act : ∑ x ∈ activeUpperVars (complementNodeState ∅ (stateOf i₀)) 2,
        (![1 / 2, 1 / 2, 1, 0, 0] : Fin 5 → ℝ) x = 1 / 2 := by
      rw [hact, Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      norm_num
    have hm12 : mirCoeff (1 / 2 : ℝ) (1 / 2) = 1 := by
      have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [mirCoeff_def, Int.fract, hf]; norm_num
    have hmn12 : mirCoeff (1 / 2 : ℝ) (-(1 / 2)) = 0 := by
      have hf : ⌊(-(1 / 2) : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [mirCoeff_def, Int.fract, hf]; norm_num
    have har2 : ex1Reason.a 2 ≠ 0 := by rw [ex1Reason_a]; norm_num
    ext j
    · rw [cMIRReduceGeneral, ite_eq_right_of_eq_false _ _ (eq_false har2), hP_empty, hnorm,
        complementSet_a_of_notMem _ _ (Finset.notMem_empty j)]
      fin_cases j
      · rw [reasoncMIR_a_of_notMem _ _ (by decide) (by simp [hact]), hsum_act,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        simpa using hm12
      · rw [reasoncMIR_a_of_mem _ _ (by simp [hact]), hsum_act,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        change -mirCoeff (1 / 2 : ℝ) (-(1 / 2)) = 0
        rw [hmn12, neg_zero]
      · change (reasoncMIR { a := ![1 / 2, 1 / 2, 1, 0, 0], rhs := 1 }
          (complementNodeState ∅ (stateOf i₀)) 2).a 2 = 1
        exact reasoncMIR_a_self _ _ _
      · rw [reasoncMIR_a_of_mem _ _ (by simp [hact])]; simp
      · rw [reasoncMIR_a_of_mem _ _ (by simp [hact])]; simp
    · rw [cMIRReduceGeneral, ite_eq_right_of_eq_false _ _ (eq_false har2), hP_empty, hnorm,
        complementSet_rhs, Finset.sum_empty, sub_zero, reasoncMIR_rhs, hsum_act,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hact,
        Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, neg_zero,
        mirCoeff_zero]
      rw [hmn12]; norm_num
  have hres_eq : resolve ex1Conflict ⟨![1, 0, 1, 0, 0], 1⟩ 2 = ⟨![3, 0, 0, 1, 1], 3⟩ := by
    ext j
    · simp only [resolve_a, ex1Conflict_a]; fin_cases j <;> simp; norm_num
    · simp only [resolve_rhs, ex1Conflict_a, ex1Conflict_rhs]; norm_num
  have hinf0_res :
      IsInfeasible (⟨![3, 0, 0, 1, 1], 3⟩ : LinearConstraint (Fin 5)) (stateOf i₀) := by
    have h01 : (0 : EReal) ≤ 1 := le_of_lt ereal_zero_lt_one
    rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_five, hs0]
    simp only [ex1PreState_ℓ, ex1PreState_u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, termMaxAct_zero]
    rw [termMaxAct_of_pos (by norm_num : (0 : ℝ) < 3) le_rfl,
      termMaxAct_of_pos (by norm_num : (0 : ℝ) < 1) h01]
    simp only [mul_zero, add_zero, zero_add, mul_one]
    change ((1 : ℝ) : EReal) + ((1 : ℝ) : EReal) < ((3 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; norm_num
  have hinfs_c : infeasStates states stateOf ex1Conflict = {i₁} := by
    ext i; rw [mem_infeasStates_iff, Finset.mem_singleton]; constructor
    · rintro ⟨hi, hinf⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact False.elim ((not_isFeasible_iff.mpr hinf) hfeas0)
      · exact Finset.mem_singleton.mp hi'
    · rintro rfl; exact ⟨by simp [states], hinf1⟩
  have hinfs_l : infeasStates states stateOf ⟨![3, 0, 0, 1, 1], 3⟩ = {i₀, i₁} := by
    ext i; rw [mem_infeasStates_iff]; constructor
    · exact fun ⟨hi, _⟩ ↦ hi
    · intro hi; refine ⟨hi, ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hinf0_res
      · rw [Finset.mem_singleton.mp hi']; rw [isInfeasible_iff] at hinf0_res ⊢
        refine lt_of_le_of_lt (maxAct_anti _ ?_ (propagatesStep_iff.mp hstep1).2.1) hinf0_res
        rw [NodeState.tightens_iff, hs0, hs1]; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
          fin_cases j <;> simp [le_of_lt ereal_zero_lt_one]
  have hres_one : conflictAnalysisLoop P.ℓ P.u states stateOf (fun _ ↦ False)
        (cMIRReduceOp stateOf predIdx) id ex1Conflict = ⟨![3, 0, 0, 1, 1], 3⟩ ∧
      conflictAnalysisSteps P.ℓ P.u states stateOf (fun _ ↦ False)
        (cMIRReduceOp stateOf predIdx) id ex1Conflict = 1 := by
    have hcard : 2 ≤ states.card := by decide
    have hnot_infG : ¬ (False ∨ IsInfeasible ex1Conflict (NodeState.ofBounds P.ℓ P.u)) := by
      rintro (h | hinf); · exact h
      have hboxG : IsExtendedBox (NodeState.ofBounds P.ℓ P.u).ℓ (NodeState.ofBounds P.ℓ P.u).u := by
        rw [isExtendedBox_iff]; intro j; simp only [NodeState.ofBounds_ℓ, NodeState.ofBounds_u, P]
        exact ⟨le_of_lt ereal_zero_lt_one, EReal.coe_ne_top 0, EReal.coe_one ▸ EReal.coe_ne_bot 1⟩
      refine (isInfeasible_iff_forall_not_satisfies hboxG).mp hinf ![1, 0, 0, 0, 0]
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> simp [P, le_of_lt ereal_zero_lt_one])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex1Conflict_a,
          ex1Conflict_rhs])
    have hne_c : (infeasStates states stateOf ex1Conflict).Nonempty := ⟨i₁, by simp [hinfs_c]⟩
    have hmin_c : (infeasStates states stateOf ex1Conflict).min' hne_c = i₁ := by simp [hinfs_c]
    have hbds0 : ∀ j, ((stateOf i₀).ℓ j = 0 ∨ (stateOf i₀).ℓ j = 1) ∧
        ((stateOf i₀).u j = 0 ∨ (stateOf i₀).u j = 1) := fun j ↦ by
      fin_cases j <;> simp [hs0]
    have hcond : PropagatesStep Set.univ ex1Reason (stateOf i₀) (stateOf i₁) 2 ∧
        ¬ IsTightProp Set.univ ex1Reason (stateOf i₀) 2 ∧
        ∀ j, ((stateOf i₀).ℓ j = 0 ∨ (stateOf i₀).ℓ j = 1) ∧
          ((stateOf i₀).u j = 0 ∨ (stateOf i₀).u j = 1) := ⟨hstep1, hnt1, hbds0⟩
    have hCnext_eq : resolve ex1Conflict (cMIRReduceOp stateOf predIdx ex1Reason ex1Conflict
        ((infeasStates states stateOf ex1Conflict).min' hne_c)) 2 =
        ⟨![3, 0, 0, 1, 1], 3⟩ := by
      have hs1_var : (stateOf i₁).varidx = some 2 := by simp [hs1]
      rw [hmin_c]; dsimp only [cMIRReduceOp, predIdx]
      rw [hs1_var]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hred_eq, hres_eq]
    have hstep := conflictAnalysisLoop_step_stop (ℓG := P.ℓ) (uG := P.u)
      (states := states) (stateOf := stateOf) (isAsserting := fun _ ↦ False)
      (reduceOp := cMIRReduceOp stateOf predIdx) (strengthenOp := id) (Cconfl := ex1Conflict)
      hcard hnot_infG hne_c (r := 2) (Creason := ex1Reason) (by simp [hmin_c, hs1])
      (by simp [hmin_c, hs1])
      (by dsimp only [id_eq]; rw [hCnext_eq, hmin_c]
          exact ⟨i₀, by simp [hinfs_l],
            (lexLe_iff 1 0 1 1).mpr (Or.inr ⟨rfl, by omega⟩) |>.lt_of_ne (by decide)⟩)
      (Or.inr fun hne_l ↦ by
        have hmin_l : (infeasStates states stateOf _).min' hne_l = i₀ := by
          apply le_antisymm
          · refine Finset.min'_le _ _ ?_
            dsimp only [id_eq]; rw [hCnext_eq]; simp [hinfs_l]
          · rw [Finset.le_min'_iff]; intro j hj
            dsimp only [id_eq] at hj; rw [hCnext_eq, hinfs_l] at hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact le_rfl
            · rw [Finset.mem_singleton.mp hj']
              exact (lexLe_iff 1 0 1 1).mpr (Or.inr ⟨rfl, by omega⟩)
        dsimp only [id_eq] at hmin_l ⊢
        exact Or.inr (by rw [hmin_l, hs0]))
    simpa [hCnext_eq] using hstep
  have hlearn_eq : Clearn = ⟨![3, 0, 0, 1, 1], 3⟩ := hres_one.1
  refine ⟨hPbin, hres_one.2, hlearn_eq, fun x hx ↦ ?_, by rw [hlearn_eq]; exact hinf0_res⟩
  have h0 : ex1Reason.Satisfies x := by
    simpa [LinearConstraint.satisfies_iff, P, dotProduct] using
      (MixedIntegerProgram.isFeasible_iff.mp hx).1 0
  have h1 : ex1Conflict.Satisfies x := by
    simpa [LinearConstraint.satisfies_iff, P, dotProduct] using
      (MixedIntegerProgram.isFeasible_iff.mp hx).1 1
  have hxbin : IsBinaryVec x :=
    isBinaryVec_iff.mpr fun j ↦ P.isBinary_of_isMixedBinaryProgram
      (MixedIntegerProgram.isPureBinaryProgram_iff.mp hPbin).1 hx (Set.mem_univ j)
  have hred_sat : (cMIRReduceGeneral ex1Reason (stateOf i₀) 2).Satisfies x :=
    (cMIRReduceGeneral_valid_and_infeasible
      (fun j ↦ by fin_cases j <;> simp [hs0]) hstep1 hnt1).1 x hxbin h0
  rw [hred_eq] at hred_sat
  rw [hlearn_eq, ← hres_eq]
  exact resolve_satisfies 2 h1 hred_sat

end Papers.arxiv_2410_15110

