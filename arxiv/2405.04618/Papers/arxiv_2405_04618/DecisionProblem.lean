module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.Defs
public import PaperLib.Computability.Complexity.BinaryNat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite Decision Language and Binary Encoding for the $n_d$-UFT Problem

Defines the finite natural-number representation `UFTDecisionInstance`, its MIP conversion
`UFTDecisionInstance.toUFTInstance`, the decision language `uftDecisionLanguage`, the canonical
flattened list encoding `uftDecisionFlatList` and prefix-free binary encoding `encodeUFTDecision`,
injectivity (`encodeUFTDecision_injective`), and concrete yes/no non-vacuity witnesses
(`yesWitnessUFTDecision`, `noWitnessUFTDecision`) used in Proposition 1 (Section 3.3,
`template.tex:227-238`) of Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini,
*Underground Freight Transportation for Package Delivery in Urban Environments*
(`arXiv:2405.04618`).

## Main declarations

- `Papers.arxiv_2405_04618.UFTDecisionInstance`,
  `Papers.arxiv_2405_04618.UFTDecisionInstance.decodeNode`,
  `Papers.arxiv_2405_04618.UFTDecisionInstance.toArc`,
  `Papers.arxiv_2405_04618.UFTDecisionInstance.arcDist`,
  `Papers.arxiv_2405_04618.UFTDecisionInstance.toUFTInstance`: finite instance bundle and its
  bridge to `UFTInstance (Fin I.numMicrohubs) (Fin I.numDepotsPool)`.
- `Papers.arxiv_2405_04618.uftDecisionLanguage`,
  `Papers.arxiv_2405_04618.uftDecisionFlatList`,
  `Papers.arxiv_2405_04618.encodeUFTDecision`,
  `Papers.arxiv_2405_04618.encodeUFTDecision_injective`: decision language and injective
  prefix-free binary encoding for $n_d$-UFT feasibility-and-objective threshold instances.
- `Papers.arxiv_2405_04618.yesWitnessUFTDecision`,
  `Papers.arxiv_2405_04618.noWitnessUFTDecision`,
  `Papers.arxiv_2405_04618.exists_mem_and_not_mem_uftDecisionLanguage`: concrete positive and
  negative witnesses proving `uftDecisionLanguage` is nontrivial.

## Source correspondence

- `template.tex`, Section 3.3 (Proposition 1).
-/

public section

namespace Papers.arxiv_2405_04618

open Finset Computability

/-- Finite natural-number encoding of an $n_d$-UFT network design decision instance, where nodes
`0 .. numMicrohubs - 1` represent microhubs $\mathcal{M}$ and nodes
`numMicrohubs .. numMicrohubs + numDepotsPool - 1` represent candidate depots $\mathcal{H}$. -/
@[ext]
structure UFTDecisionInstance where
  /-- Number $|\mathcal{M}|$ of potential microhub locations. -/
  numMicrohubs : ℕ
  /-- Number $|\mathcal{H}|$ of candidate depot locations. -/
  numDepotsPool : ℕ
  /-- Number $n_d$ of depots to open. -/
  numDepots : ℕ
  /-- Candidate directed arcs `((u, v), d_{uv})` with integer lengths. -/
  arcs : List ((ℕ × ℕ) × ℕ)
  /-- Daily package demands $P_i$ for microhubs $0, \dots, |\mathcal{M}| - 1$. -/
  demands : List ℕ
  /-- Depot loading capacity $P_{\max}$. -/
  maxLoad : ℕ
  /-- Total tunnel distance budget $D$. -/
  distBudget : ℕ
  /-- Target served demand threshold. -/
  targetDemand : ℕ
  deriving DecidableEq

/-- Decode a natural-number node index `k` into
`Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)`. -/
def UFTDecisionInstance.decodeNode (I : UFTDecisionInstance) (k : ℕ) :
    Option (Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)) :=
  if hk : k < I.numMicrohubs then some (Node.microhub ⟨k, hk⟩)
  else if hk' : k < I.numMicrohubs + I.numDepotsPool then
    some (Node.depot ⟨k - I.numMicrohubs, by omega⟩)
  else none

/-- Definitional unfolding of `UFTDecisionInstance.decodeNode`. -/
lemma UFTDecisionInstance.decodeNode_def (I : UFTDecisionInstance) (k : ℕ) :
    I.decodeNode k =
      if hk : k < I.numMicrohubs then some (Node.microhub ⟨k, hk⟩)
      else if hk' : k < I.numMicrohubs + I.numDepotsPool then
        some (Node.depot ⟨k - I.numMicrohubs, by omega⟩)
      else none := by
  unfold UFTDecisionInstance.decodeNode; rfl

/-- Decode an integer pair `(u, v)` into a valid loopless arc entering a microhub, if valid. -/
def UFTDecisionInstance.toArc (I : UFTDecisionInstance) (u v : ℕ) :
    Option (Node (Fin I.numMicrohubs) (Fin I.numDepotsPool) ×
      Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)) :=
  if u ≠ v then
    if hv : v < I.numMicrohubs then
      match I.decodeNode u with
      | some uNode => some (uNode, Node.microhub ⟨v, hv⟩)
      | none => none
    else none
  else none

/-- Definitional unfolding of `UFTDecisionInstance.toArc`. -/
lemma UFTDecisionInstance.toArc_def (I : UFTDecisionInstance) (u v : ℕ) :
    I.toArc u v =
      if u ≠ v then
        if hv : v < I.numMicrohubs then
          match I.decodeNode u with
          | some uNode => some (uNode, Node.microhub ⟨v, hv⟩)
          | none => none
        else none
      else none := by
  unfold UFTDecisionInstance.toArc; rfl

private lemma decodeNode_injective {I : UFTDecisionInstance} {u₁ u₂ : ℕ}
    {n : Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)}
    (h₁ : I.decodeNode u₁ = some n) (h₂ : I.decodeNode u₂ = some n) : u₁ = u₂ := by
  have hval : ∀ {u}, I.decodeNode u = some n →
      u = match n with | Sum.inl j => j.1 | Sum.inr h => I.numMicrohubs + h.1 := fun {u} hu ↦ by
    unfold UFTDecisionInstance.decodeNode at hu; split_ifs at hu
    · obtain rfl := Option.some.inj hu; rfl
    · obtain rfl := Option.some.inj hu; dsimp only; omega
  exact (hval h₁).trans (hval h₂).symm

private lemma toArc_valid {I : UFTDecisionInstance} {u v : ℕ}
    {e : Node (Fin I.numMicrohubs) (Fin I.numDepotsPool) ×
      Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)}
    (h : I.toArc u v = some e) :
    e.1 ≠ e.2 ∧ ∃ j : Fin I.numMicrohubs, e.2 = Node.microhub j := by
  unfold UFTDecisionInstance.toArc at h; split_ifs at h with hne hv
  cases hd : I.decodeNode u with
  | none => simp [hd] at h
  | some uNode =>
    simp only [hd] at h; injection h with he; subst he
    refine ⟨fun heq ↦ hne (decodeNode_injective (hd.trans (congrArg some heq)) ?_), ⟨v, hv⟩, rfl⟩
    unfold UFTDecisionInstance.decodeNode; simp only [hv, ↓reduceDIte]

/-- Arc distance lookup for `UFTDecisionInstance.toUFTInstance`. -/
def UFTDecisionInstance.arcDist (I : UFTDecisionInstance)
    (e : Node (Fin I.numMicrohubs) (Fin I.numDepotsPool) ×
      Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)) : ℝ :=
  match I.arcs.find? (fun a ↦ I.toArc a.1.1 a.1.2 == some e) with
  | some a => (a.2 : ℝ)
  | none => 0

/-- Definitional unfolding of `UFTDecisionInstance.arcDist`. -/
lemma UFTDecisionInstance.arcDist_def (I : UFTDecisionInstance)
    (e : Node (Fin I.numMicrohubs) (Fin I.numDepotsPool) ×
      Node (Fin I.numMicrohubs) (Fin I.numDepotsPool)) :
    I.arcDist e =
      match I.arcs.find? (fun a ↦ I.toArc a.1.1 a.1.2 == some e) with
      | some a => (a.2 : ℝ)
      | none => 0 := by
  unfold UFTDecisionInstance.arcDist; rfl

/-- Convert a finite `UFTDecisionInstance` into a `UFTInstance (Fin I.numMicrohubs)
(Fin I.numDepotsPool)`. -/
def UFTDecisionInstance.toUFTInstance (I : UFTDecisionInstance) :
    UFTInstance (Fin I.numMicrohubs) (Fin I.numDepotsPool) where
  arcs := (I.arcs.filterMap fun a ↦ I.toArc a.1.1 a.1.2).toFinset
  arcs_valid := by
    intro e he; rw [List.mem_toFinset, List.mem_filterMap] at he
    rcases he with ⟨a, _, ha⟩; exact toArc_valid ha
  numDepots := I.numDepots
  demand := fun i ↦ (I.demands.getD i.1 0 : ℝ)
  maxLoad := (I.maxLoad : ℝ)
  distBudget := (I.distBudget : ℝ)
  dist := I.arcDist

/-- Arc set of `I.toUFTInstance`. -/
lemma toUFTInstance_arcs (I : UFTDecisionInstance) :
    I.toUFTInstance.arcs = (I.arcs.filterMap fun a ↦ I.toArc a.1.1 a.1.2).toFinset := by
  unfold UFTDecisionInstance.toUFTInstance; rfl

/-- Number of depots of `I.toUFTInstance`. -/
@[simp, grind =]
lemma toUFTInstance_numDepots (I : UFTDecisionInstance) :
    I.toUFTInstance.numDepots = I.numDepots := by unfold UFTDecisionInstance.toUFTInstance; rfl

/-- Demand function of `I.toUFTInstance`. -/
@[simp, grind =]
lemma toUFTInstance_demand (I : UFTDecisionInstance) (i : Fin I.numMicrohubs) :
    I.toUFTInstance.demand i = (I.demands.getD i.1 0 : ℝ) := by
  unfold UFTDecisionInstance.toUFTInstance; rfl

/-- Depot capacity of `I.toUFTInstance`. -/
@[simp, grind =]
lemma toUFTInstance_maxLoad (I : UFTDecisionInstance) :
    I.toUFTInstance.maxLoad = (I.maxLoad : ℝ) := by unfold UFTDecisionInstance.toUFTInstance; rfl

/-- Distance budget of `I.toUFTInstance`. -/
@[simp, grind =]
lemma toUFTInstance_distBudget (I : UFTDecisionInstance) :
    I.toUFTInstance.distBudget = (I.distBudget : ℝ) := by
  unfold UFTDecisionInstance.toUFTInstance; rfl

/-- Arc distance function of `I.toUFTInstance`. -/
lemma toUFTInstance_dist (I : UFTDecisionInstance) :
    I.toUFTInstance.dist = I.arcDist := by unfold UFTDecisionInstance.toUFTInstance; rfl

/-- The $n_d$-UFT decision language: instances admitting a feasible solution serving total daily
demand at least `I.targetDemand`. -/
def uftDecisionLanguage : Set UFTDecisionInstance :=
  {I | ∃ s, I.toUFTInstance.IsFeasible s ∧ (I.targetDemand : ℝ) ≤ I.toUFTInstance.objective s}

/-- Definitional unfolding of `uftDecisionLanguage`. -/
lemma uftDecisionLanguage_def :
    uftDecisionLanguage =
      {I : UFTDecisionInstance |
        ∃ s, I.toUFTInstance.IsFeasible s ∧ (I.targetDemand : ℝ) ≤ I.toUFTInstance.objective s} :=
  by unfold uftDecisionLanguage; rfl

/-- Membership characterization for `uftDecisionLanguage`. -/
@[simp, grind =]
lemma mem_uftDecisionLanguage_iff (I : UFTDecisionInstance) :
    I ∈ uftDecisionLanguage ↔
      ∃ s, I.toUFTInstance.IsFeasible s ∧ (I.targetDemand : ℝ) ≤ I.toUFTInstance.objective s := by
  unfold uftDecisionLanguage; rfl

/-- Canonical flattened natural-number list encoding of `UFTDecisionInstance`. -/
def uftDecisionFlatList (I : UFTDecisionInstance) : List ℕ :=
  [I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget, I.targetDemand,
    I.demands.length, I.arcs.length] ++
  I.demands ++
  I.arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2])

/-- Definitional unfolding of `uftDecisionFlatList`. -/
lemma uftDecisionFlatList_def (I : UFTDecisionInstance) :
    uftDecisionFlatList I =
      [I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget, I.targetDemand,
        I.demands.length, I.arcs.length] ++
      I.demands ++
      I.arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2]) := by
  unfold uftDecisionFlatList; rfl

/-- Length of `flatMap (fun a ↦ [a.1.1, a.1.2, a.2])` equals `3 * arcs.length`. -/
lemma length_flatMap_triple (arcs : List ((ℕ × ℕ) × ℕ)) :
    (arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2])).length = 3 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]; omega

/-- Length of `uftDecisionFlatList I` is `8 + I.demands.length + 3 * I.arcs.length`. -/
@[simp, grind =]
lemma length_uftDecisionFlatList (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).length = 8 + I.demands.length + 3 * I.arcs.length := by
  rw [uftDecisionFlatList_def, List.length_append, List.length_append, length_flatMap_triple]
  simp only [List.length_cons, List.length_nil]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ}
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) (k : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + k) d = l₂.getD k d := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.getD_cons_succ, ih]

/-- Indexing into the flattened arc-triple list at `3 * j`, `3 * j + 1`, and `3 * j + 2`. -/
lemma flatMap_triple_getD (arcs : List ((ℕ × ℕ) × ℕ)) (j : ℕ) :
    (arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2])).getD (3 * j) 0 =
      (arcs.map fun a ↦ a.1.1).getD j 0 ∧
    (arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2])).getD (3 * j + 1) 0 =
      (arcs.map fun a ↦ a.1.2).getD j 0 ∧
    (arcs.flatMap (fun a ↦ [a.1.1, a.1.2, a.2])).getD (3 * j + 2) 0 =
      (arcs.map Prod.snd).getD j 0 := by
  induction arcs generalizing j with
  | nil => simp
  | cons a as ih =>
    cases j with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ j' =>
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        show 3 * (j' + 1) = (3 * j' + 2) + 1 by omega,
        show 3 * (j' + 1) + 1 = (3 * j' + 3) + 1 by omega,
        show 3 * (j' + 1) + 2 = (3 * j' + 4) + 1 by omega, List.getD_cons_succ] using ih j'

/-- Reading index `0` of `uftDecisionFlatList I` returns `I.numMicrohubs`. -/
@[grind =]
lemma uftDecisionFlatList_getD_zero (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 0 0 = I.numMicrohubs := by unfold uftDecisionFlatList; rfl

/-- Reading index `1` of `uftDecisionFlatList I` returns `I.numDepotsPool`. -/
@[grind =]
lemma uftDecisionFlatList_getD_one (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 1 0 = I.numDepotsPool := by unfold uftDecisionFlatList; rfl

/-- Reading index `2` of `uftDecisionFlatList I` returns `I.numDepots`. -/
@[grind =]
lemma uftDecisionFlatList_getD_two (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 2 0 = I.numDepots := by unfold uftDecisionFlatList; rfl

/-- Reading index `3` of `uftDecisionFlatList I` returns `I.maxLoad`. -/
@[grind =]
lemma uftDecisionFlatList_getD_three (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 3 0 = I.maxLoad := by unfold uftDecisionFlatList; rfl

/-- Reading index `4` of `uftDecisionFlatList I` returns `I.distBudget`. -/
@[grind =]
lemma uftDecisionFlatList_getD_four (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 4 0 = I.distBudget := by unfold uftDecisionFlatList; rfl

/-- Reading index `5` of `uftDecisionFlatList I` returns `I.targetDemand`. -/
@[grind =]
lemma uftDecisionFlatList_getD_five (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 5 0 = I.targetDemand := by unfold uftDecisionFlatList; rfl

/-- Reading index `6` of `uftDecisionFlatList I` returns `I.demands.length`. -/
@[grind =]
lemma uftDecisionFlatList_getD_six (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 6 0 = I.demands.length := by unfold uftDecisionFlatList; rfl

/-- Reading index `7` of `uftDecisionFlatList I` returns `I.arcs.length`. -/
@[grind =]
lemma uftDecisionFlatList_getD_seven (I : UFTDecisionInstance) :
    (uftDecisionFlatList I).getD 7 0 = I.arcs.length := by unfold uftDecisionFlatList; rfl

/-- Reading index `8 + j` (`j < I.demands.length`) of `uftDecisionFlatList I` recovers the
`j`-th demand. -/
@[grind =]
lemma uftDecisionFlatList_getD_demand (I : UFTDecisionInstance) {j : ℕ}
    (hj : j < I.demands.length) :
    (uftDecisionFlatList I).getD (8 + j) 0 = I.demands.getD j 0 := by
  rw [uftDecisionFlatList_def, List.append_assoc,
    show 8 + j = [I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget,
      I.targetDemand, I.demands.length, I.arcs.length].length + j from rfl,
    list_getD_append_right, list_getD_append_left _ _ _ hj]

private lemma uftFlat_hdr_len (I : UFTDecisionInstance) :
    ([I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget, I.targetDemand,
      I.demands.length, I.arcs.length] ++ I.demands).length = 8 + I.demands.length := by
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- Reading index `8 + I.demands.length + 3 * j` of `uftDecisionFlatList I` recovers the source
of the `j`-th arc. -/
@[grind =]
lemma uftDecisionFlatList_getD_arcFst (I : UFTDecisionInstance) (j : ℕ) :
    (uftDecisionFlatList I).getD (8 + I.demands.length + 3 * j) 0 =
      (I.arcs.map fun a ↦ a.1.1).getD j 0 := by
  rw [uftDecisionFlatList_def, ← uftFlat_hdr_len I, list_getD_append_right,
    (flatMap_triple_getD _ j).1]

/-- Reading index `8 + I.demands.length + 3 * j + 1` of `uftDecisionFlatList I` recovers the
target of the `j`-th arc. -/
@[grind =]
lemma uftDecisionFlatList_getD_arcSnd (I : UFTDecisionInstance) (j : ℕ) :
    (uftDecisionFlatList I).getD (8 + I.demands.length + 3 * j + 1) 0 =
      (I.arcs.map fun a ↦ a.1.2).getD j 0 := by
  rw [uftDecisionFlatList_def, show 8 + I.demands.length + 3 * j + 1 =
    ([I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget, I.targetDemand,
      I.demands.length, I.arcs.length] ++ I.demands).length + (3 * j + 1) by
    rw [uftFlat_hdr_len]; omega, list_getD_append_right, (flatMap_triple_getD _ j).2.1]

/-- Reading index `8 + I.demands.length + 3 * j + 2` of `uftDecisionFlatList I` recovers the
distance of the `j`-th arc. -/
@[grind =]
lemma uftDecisionFlatList_getD_arcDist (I : UFTDecisionInstance) (j : ℕ) :
    (uftDecisionFlatList I).getD (8 + I.demands.length + 3 * j + 2) 0 =
      (I.arcs.map Prod.snd).getD j 0 := by
  rw [uftDecisionFlatList_def, show 8 + I.demands.length + 3 * j + 2 =
    ([I.numMicrohubs, I.numDepotsPool, I.numDepots, I.maxLoad, I.distBudget, I.targetDemand,
      I.demands.length, I.arcs.length] ++ I.demands).length + (3 * j + 2) by
    rw [uftFlat_hdr_len]; omega, list_getD_append_right, (flatMap_triple_getD _ j).2.2]

/-- `uftDecisionFlatList` is injective on `UFTDecisionInstance`. -/
theorem uftDecisionFlatList_injective : Function.Injective uftDecisionFlatList := by
  intro I₁ I₂ heq
  have hg (k : ℕ) : (uftDecisionFlatList I₁).getD k 0 = (uftDecisionFlatList I₂).getD k 0 :=
    congrArg (fun l : List ℕ ↦ l.getD k 0) heq
  have h6 : I₁.demands.length = I₂.demands.length := by
    rw [← uftDecisionFlatList_getD_six I₁, ← uftDecisionFlatList_getD_six I₂, hg 6]
  have h7 : I₁.arcs.length = I₂.arcs.length := by
    rw [← uftDecisionFlatList_getD_seven I₁, ← uftDecisionFlatList_getD_seven I₂, hg 7]
  refine UFTDecisionInstance.ext
    (by rw [← uftDecisionFlatList_getD_zero I₁, ← uftDecisionFlatList_getD_zero I₂, hg 0])
    (by rw [← uftDecisionFlatList_getD_one I₁, ← uftDecisionFlatList_getD_one I₂, hg 1])
    (by rw [← uftDecisionFlatList_getD_two I₁, ← uftDecisionFlatList_getD_two I₂, hg 2])
    (List.ext_getElem h7 fun j hj₁ hj₂ ↦ ?_) (List.ext_getElem h6 fun j hj₁ hj₂ ↦ ?_)
    (by rw [← uftDecisionFlatList_getD_three I₁, ← uftDecisionFlatList_getD_three I₂, hg 3])
    (by rw [← uftDecisionFlatList_getD_four I₁, ← uftDecisionFlatList_getD_four I₂, hg 4])
    (by rw [← uftDecisionFlatList_getD_five I₁, ← uftDecisionFlatList_getD_five I₂, hg 5])
  · have hg0 := hg (8 + I₁.demands.length + 3 * j)
    have hg1 := hg (8 + I₁.demands.length + 3 * j + 1)
    have hg2 := hg (8 + I₁.demands.length + 3 * j + 2)
    rw [uftDecisionFlatList_getD_arcFst I₁ j, h6, uftDecisionFlatList_getD_arcFst I₂ j] at hg0
    rw [uftDecisionFlatList_getD_arcSnd I₁ j, h6, uftDecisionFlatList_getD_arcSnd I₂ j] at hg1
    rw [uftDecisionFlatList_getD_arcDist I₁ j, h6, uftDecisionFlatList_getD_arcDist I₂ j] at hg2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.map_some,
      Option.getD_some] at hg0 hg1 hg2
    exact Prod.ext (Prod.ext hg0 hg1) hg2
  · have h := hg (8 + j)
    rw [uftDecisionFlatList_getD_demand I₁ hj₁, uftDecisionFlatList_getD_demand I₂ hj₂] at h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂] using h

/-- Canonical prefix-free binary encoding of `UFTDecisionInstance`. -/
def encodeUFTDecision (I : UFTDecisionInstance) : List Bool :=
  encodeBinaryNatList (uftDecisionFlatList I)

/-- Definitional unfolding of `encodeUFTDecision`. -/
lemma encodeUFTDecision_def (I : UFTDecisionInstance) :
    encodeUFTDecision I = encodeBinaryNatList (uftDecisionFlatList I) := by
  unfold encodeUFTDecision; rfl

/-- `encodeUFTDecision` is injective on `UFTDecisionInstance`. -/
theorem encodeUFTDecision_injective : Function.Injective encodeUFTDecision := by
  intro _ _ h
  rw [encodeUFTDecision_def, encodeUFTDecision_def] at h
  exact uftDecisionFlatList_injective (encodeBinaryNatList_injective h)

/-- Concrete positive witness for `uftDecisionLanguage`: a single-microhub, single-depot network
serving demand `5` across unit arc `(depot 0, microhub 0)`. -/
def yesWitnessUFTDecision : UFTDecisionInstance :=
  { numMicrohubs := 1, numDepotsPool := 1, numDepots := 1, arcs := [((1, 0), 1)],
    demands := [5], maxLoad := 10, distBudget := 1, targetDemand := 5 }

/-- Definitional unfolding of `yesWitnessUFTDecision`. -/
lemma yesWitnessUFTDecision_def :
    yesWitnessUFTDecision =
      { numMicrohubs := 1, numDepotsPool := 1, numDepots := 1, arcs := [((1, 0), 1)],
        demands := [5], maxLoad := 10, distBudget := 1, targetDemand := 5 } := by
  unfold yesWitnessUFTDecision; rfl

/-- Concrete negative witness for `uftDecisionLanguage`: requires `2` open depots from a pool of
`1` candidate depot. -/
def noWitnessUFTDecision : UFTDecisionInstance :=
  { numMicrohubs := 1, numDepotsPool := 1, numDepots := 2, arcs := [],
    demands := [0], maxLoad := 1, distBudget := 0, targetDemand := 1 }

/-- Definitional unfolding of `noWitnessUFTDecision`. -/
lemma noWitnessUFTDecision_def :
    noWitnessUFTDecision =
      { numMicrohubs := 1, numDepotsPool := 1, numDepots := 2, arcs := [],
        demands := [0], maxLoad := 1, distBudget := 0, targetDemand := 1 } := by
  unfold noWitnessUFTDecision; rfl

/-- `yesWitnessUFTDecision` belongs to `uftDecisionLanguage`. -/
theorem yesWitnessUFTDecision_mem : yesWitnessUFTDecision ∈ uftDecisionLanguage := by
  let I : UFTDecisionInstance :=
    { numMicrohubs := 1, numDepotsPool := 1, numDepots := 1, arcs := [((1, 0), 1)],
      demands := [5], maxLoad := 10, distBudget := 1, targetDemand := 5 }
  rw [yesWitnessUFTDecision_def]; change I ∈ uftDecisionLanguage; rw [mem_uftDecisionLanguage_iff]
  have harc : I.toArc 1 0 = some (Node.depot 0, Node.microhub 0) := by
    unfold UFTDecisionInstance.toArc UFTDecisionInstance.decodeNode; simp [I]
  have harcs_eq : I.toUFTInstance.arcs = {(Node.depot 0, Node.microhub 0)} := by
    rw [toUFTInstance_arcs]; simp [I, harc]
  have hdist : I.toUFTInstance.dist (Node.depot 0, Node.microhub 0) = 1 := by
    rw [toUFTInstance_dist]; unfold UFTDecisionInstance.arcDist; simp [I, harc]
  let s : UFTSolution (Fin 1) (Fin 1) :=
    { y := fun _ ↦ 1, x := fun e ↦ if e = (Node.depot 0, Node.microhub 0) then 1 else 0
      f := fun _ e ↦ if e = (Node.depot 0, Node.microhub 0) then 1 else 0 }
  refine ⟨s, ?_, by simp [UFTInstance.objective_def, s, I]⟩
  rw [UFTInstance.isFeasible_def, UFTInstance.flowConservationAtTarget_def,
    UFTInstance.flowConservationAtOther_def, UFTInstance.withinDistBudget_def,
    UFTInstance.depotOutDegree_def, UFTInstance.exactDepotCount_def,
    UFTInstance.microhubInDegree_def, UFTInstance.depotLoadCapacity_def,
    UFTInstance.flowBounds_def, UFTInstance.binaryNodeVars_def, UFTInstance.binaryArcVars_def]
  refine ⟨fun v ↦ by fin_cases v; simp [harcs_eq, s],
    fun i v hiv ↦ by fin_cases i; fin_cases v; exact (hiv rfl).elim,
    by rw [harcs_eq, Finset.sum_singleton, hdist]; norm_num [s, I],
    fun h ↦ by fin_cases h; simp [harcs_eq, s], by simp [s, I],
    fun j ↦ by fin_cases j; simp [harcs_eq, s],
    fun h ↦ by fin_cases h; simp [harcs_eq, s, I]; norm_num,
    fun e he _ ↦ by rw [harcs_eq, Finset.mem_singleton] at he; subst he; simp [s],
    fun _ ↦ Or.inr rfl,
    fun e he ↦ by rw [harcs_eq, Finset.mem_singleton] at he; subst he; exact Or.inr (by simp [s])⟩

/-- `noWitnessUFTDecision` does not belong to `uftDecisionLanguage`. -/
theorem noWitnessUFTDecision_not_mem : noWitnessUFTDecision ∉ uftDecisionLanguage := by
  rw [noWitnessUFTDecision_def, mem_uftDecisionLanguage_iff]; rintro ⟨s, hs, _⟩
  have h1 := hs; rw [UFTInstance.isFeasible_def, UFTInstance.exactDepotCount_def] at h1
  have hcnt : s.y (Node.depot (0 : Fin 1)) = 2 := by
    simpa [toUFTInstance_numDepots, Fin.sum_univ_one] using h1.2.2.2.2.1
  linarith [hs.y_le_one (Node.depot 0)]

/-- Non-vacuity: `uftDecisionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_uftDecisionLanguage :
    ∃ I₁ I₂ : UFTDecisionInstance, I₁ ∈ uftDecisionLanguage ∧ I₂ ∉ uftDecisionLanguage :=
  ⟨yesWitnessUFTDecision, noWitnessUFTDecision,
    yesWitnessUFTDecision_mem, noWitnessUFTDecision_not_mem⟩

end Papers.arxiv_2405_04618
