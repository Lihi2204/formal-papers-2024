module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Norouzifar, Marcus Dees, Wil van der
   Aalst, "Imposing Rules in Process Discovery: an Inductive Mining Approach", arXiv:2408.17326,
   https://arxiv.org/abs/2408.17326. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17326.Defs

import Mathlib.Data.List.Count
import Mathlib.Tactic.Common

/-!
# Binary Cuts, Declare Rules, Constraint Violation, and Pruning Tables

Formalizes Section 5 (Definition of Binary Cut), Section 5.1 (The Set of Rules and Definition of
Constraint violation), and the syntactic pruning tables of Section 5.2 (Tables 1 and 2) of
Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`).

## Main definitions

- `Papers.arxiv_2408_17326.BinaryCut`: binary cut `(⊕, Σ₁, Σ₂)` partitioning a finite
  activity set into disjoint parts `Σ₁` and `Σ₂` (Section 5, Definition of Binary Cut).
- `Papers.arxiv_2408_17326.BinaryCut.treesOfCut`: process-tree family `M_c` realizing a
  binary cut `c` (Section 5.1, Definition of Constraint violation).
- `Papers.arxiv_2408_17326.DeclareRule`, `Papers.arxiv_2408_17326.DeclareRule.Satisfies`:
  the eight Declare templates of Section 5.1 and their finite-trace satisfaction semantics.
- `Papers.arxiv_2408_17326.CutViolates`: semantic constraint violation `c ⊭ r`.
- `Papers.arxiv_2408_17326.CutTableRejects`, `Papers.arxiv_2408_17326.cutTableRejectsBool`:
  propositional and computable encodings of Tables 1 and 2 (Section 5.2).
- `Papers.arxiv_2408_17326.pruneCuts`, `Papers.arxiv_2408_17326.pruneCutsWithFallback`:
  strict and fallback candidate cut pruning.
-/

public section

namespace Papers.arxiv_2408_17326

universe u

/-! ### Section 5: Binary Cuts -/

/-- A binary cut `c = (⊕, Σ₁, Σ₂)` partitioning a finite activity set into two disjoint finite
parts `Σ₁` and `Σ₂` with cut operator `⊕ ∈ {→, ×, ∧, ↺}`
(Section 5, Definition of Binary Cut). -/
@[ext]
structure BinaryCut (α : Type u) : Type u where
  /-- Cut type operator `⊕`. -/
  op : Operator
  /-- First partition `Σ₁`. -/
  left : Finset α
  /-- Second partition `Σ₂`. -/
  right : Finset α
  /-- Disjointness `Σ₁ ∩ Σ₂ = ∅`. -/
  disjoint : Disjoint left right

namespace BinaryCut

/-- Combined activity set `Σ₁ ∪ Σ₂` of a binary cut. -/
def alphabet {α : Type u} (c : BinaryCut α) : Set α :=
  (c.left : Set α) ∪ (c.right : Set α)

/-- Membership in a binary cut's alphabet. -/
theorem mem_alphabet_iff {α : Type u} {c : BinaryCut α} {a : α} :
    a ∈ c.alphabet ↔ a ∈ c.left ∨ a ∈ c.right := by
  rfl

/-- Predicate stating that `c` partitions a target activity set `S` (`Σ₁ ∪ Σ₂ = S`). -/
def IsCutOf {α : Type u} (c : BinaryCut α) (S : Set α) : Prop :=
  c.alphabet = S

/-- Characterization of `BinaryCut.IsCutOf`. -/
theorem isCutOf_iff {α : Type u} {c : BinaryCut α} {S : Set α} :
    c.IsCutOf S ↔ c.alphabet = S := by
  rfl

/-- Predicate stating that both sides of the binary cut are nonempty. -/
def IsNonTrivial {α : Type u} (c : BinaryCut α) : Prop :=
  c.left.Nonempty ∧ c.right.Nonempty

/-- Characterization of `BinaryCut.IsNonTrivial`. -/
theorem isNonTrivial_iff {α : Type u} {c : BinaryCut α} :
    c.IsNonTrivial ↔ c.left.Nonempty ∧ c.right.Nonempty := by
  rfl

/-- A binary sequence cut `(→, Σ₁, Σ₂)` is zero-deviation (perfect) on a DFG `G` when it is
non-trivial, partitions `G.activities`, and has no backward edge from `Σ₂` to `Σ₁`. -/
def IsZeroDeviationSeqCut {α : Type u} (c : BinaryCut α) (G : DirectlyFollowsGraph α) : Prop :=
  c.op = .seq ∧ c.IsCutOf G.activities ∧ c.IsNonTrivial ∧
    ∀ a ∈ c.right, ∀ b ∈ c.left, ¬ G.graph.Adj a b

/-- Characterization of `BinaryCut.IsZeroDeviationSeqCut`. -/
theorem isZeroDeviationSeqCut_iff {α : Type u} {c : BinaryCut α} {G : DirectlyFollowsGraph α} :
    c.IsZeroDeviationSeqCut G ↔
      c.op = .seq ∧ c.IsCutOf G.activities ∧ c.IsNonTrivial ∧
        ∀ a ∈ c.right, ∀ b ∈ c.left, ¬ G.graph.Adj a b := by
  rfl

/-- The family `M_c = {⊕(M₁, M₂) | M₁ ∈ M_{Σ₁} ∧ M₂ ∈ M_{Σ₂}}` of process trees realizing a
binary cut `c = (⊕, Σ₁, Σ₂)` (Section 5.1, Definition of Constraint violation). -/
def treesOfCut {α : Type u} (c : BinaryCut α) : Set (ProcessTree α) :=
  {M | ∃ M₁ ∈ ProcessTree.treesOver (c.left : Set α),
       ∃ M₂ ∈ ProcessTree.treesOver (c.right : Set α),
       M = ProcessTree.binary c.op M₁ M₂}

/-- Membership characterization for `BinaryCut.treesOfCut`. -/
theorem mem_treesOfCut {α : Type u} {c : BinaryCut α} {M : ProcessTree α} :
    M ∈ c.treesOfCut ↔
      ∃ M₁ ∈ ProcessTree.treesOver (c.left : Set α),
        ∃ M₂ ∈ ProcessTree.treesOver (c.right : Set α),
        M = ProcessTree.binary c.op M₁ M₂ := by
  rfl

/-- `M_c` is nonempty for every binary cut `c`. -/
theorem treesOfCut_nonempty {α : Type u} (c : BinaryCut α) : c.treesOfCut.Nonempty := by
  obtain ⟨M₁, hM₁⟩ := ProcessTree.treesOver_nonempty c.left
  obtain ⟨M₂, hM₂⟩ := ProcessTree.treesOver_nonempty c.right
  exact ⟨ProcessTree.binary c.op M₁ M₂, M₁, hM₁, M₂, hM₂, rfl⟩

/-- Elements of `c.left` and `c.right` are distinct. -/
theorem ne_of_mem_left_mem_right {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.left) (hb : b ∈ c.right) : a ≠ b := by
  rintro rfl
  exact Finset.disjoint_left.mp c.disjoint ha hb

/-- Membership in `c.left` excludes membership in `c.right`. -/
theorem not_mem_right_of_mem_left {α : Type u} {c : BinaryCut α} {a : α}
    (ha : a ∈ c.left) : a ∉ c.right :=
  Finset.disjoint_left.mp c.disjoint ha

/-- Membership in `c.right` excludes membership in `c.left`. -/
theorem not_mem_left_of_mem_right {α : Type u} {c : BinaryCut α} {a : α}
    (ha : a ∈ c.right) : a ∉ c.left :=
  Finset.disjoint_right.mp c.disjoint ha

end BinaryCut

/-! ### Section 5.1: Declarative Rules and Constraint Violation -/

/-- The eight Declare rule templates considered in Section 5.1 (lines 240–249). -/
inductive DeclareRule (α : Type u) : Type u
  | atMost (a : α)
  | existence (a : α)
  | response (a b : α)
  | precedence (a b : α)
  | coExistence (a b : α)
  | notCoExistence (a b : α)
  | notSuccession (a b : α)
  | respondedExistence (a b : α)
  deriving DecidableEq, Repr

namespace DeclareRule

/-- Set of activities referenced by a Declare rule. -/
def activities {α : Type u} : DeclareRule α → Set α
  | .atMost a => {a}
  | .existence a => {a}
  | .response a b => {a, b}
  | .precedence a b => {a, b}
  | .coExistence a b => {a, b}
  | .notCoExistence a b => {a, b}
  | .notSuccession a b => {a, b}
  | .respondedExistence a b => {a, b}

@[simp] theorem activities_atMost {α : Type u} (a : α) :
    (DeclareRule.atMost a).activities = {a} := by rfl

@[simp] theorem activities_existence {α : Type u} (a : α) :
    (DeclareRule.existence a).activities = {a} := by rfl

@[simp] theorem activities_response {α : Type u} (a b : α) :
    (DeclareRule.response a b).activities = {a, b} := by rfl

@[simp] theorem activities_precedence {α : Type u} (a b : α) :
    (DeclareRule.precedence a b).activities = {a, b} := by rfl

@[simp] theorem activities_coExistence {α : Type u} (a b : α) :
    (DeclareRule.coExistence a b).activities = {a, b} := by rfl

@[simp] theorem activities_notCoExistence {α : Type u} (a b : α) :
    (DeclareRule.notCoExistence a b).activities = {a, b} := by rfl

@[simp] theorem activities_notSuccession {α : Type u} (a b : α) :
    (DeclareRule.notSuccession a b).activities = {a, b} := by rfl

@[simp] theorem activities_respondedExistence {α : Type u} (a b : α) :
    (DeclareRule.respondedExistence a b).activities = {a, b} := by rfl

/-- A rule has distinct parameters (vacuously true for 1-activity templates; `a ≠ b` for
2-activity templates). -/
def DistinctParams {α : Type u} : DeclareRule α → Prop
  | .atMost _ => True
  | .existence _ => True
  | .response a b => a ≠ b
  | .precedence a b => a ≠ b
  | .coExistence a b => a ≠ b
  | .notCoExistence a b => a ≠ b
  | .notSuccession a b => a ≠ b
  | .respondedExistence a b => a ≠ b

@[simp] theorem distinctParams_atMost {α : Type u} (a : α) :
    (DeclareRule.atMost a).DistinctParams = True := by rfl

@[simp] theorem distinctParams_existence {α : Type u} (a : α) :
    (DeclareRule.existence a).DistinctParams = True := by rfl

@[simp] theorem distinctParams_response {α : Type u} (a b : α) :
    (DeclareRule.response a b).DistinctParams = (a ≠ b) := by rfl

@[simp] theorem distinctParams_precedence {α : Type u} (a b : α) :
    (DeclareRule.precedence a b).DistinctParams = (a ≠ b) := by rfl

@[simp] theorem distinctParams_coExistence {α : Type u} (a b : α) :
    (DeclareRule.coExistence a b).DistinctParams = (a ≠ b) := by rfl

@[simp] theorem distinctParams_notCoExistence {α : Type u} (a b : α) :
    (DeclareRule.notCoExistence a b).DistinctParams = (a ≠ b) := by rfl

@[simp] theorem distinctParams_notSuccession {α : Type u} (a b : α) :
    (DeclareRule.notSuccession a b).DistinctParams = (a ≠ b) := by rfl

@[simp] theorem distinctParams_respondedExistence {α : Type u} (a b : α) :
    (DeclareRule.respondedExistence a b).DistinctParams = (a ≠ b) := by rfl

/-- Trace satisfaction `σ ⊨ r` for each of the eight Declare templates (Section 5.1,
lines 240–250). -/
def Satisfies {α : Type u} : DeclareRule α → Trace α → Prop
  | .atMost a, σ =>
      ∀ (i j : ℕ) (hi : i < σ.length) (hj : j < σ.length),
        σ[i] = a → σ[j] = a → i = j
  | .existence a, σ => a ∈ σ
  | .response a b, σ =>
      ∀ (i : ℕ) (hi : i < σ.length), σ[i] = a →
        ∃ (j : ℕ) (hj : j < σ.length), i < j ∧ σ[j] = b
  | .precedence a b, σ =>
      ∀ (j : ℕ) (hj : j < σ.length), σ[j] = b →
        ∃ (i : ℕ) (hi : i < σ.length), i < j ∧ σ[i] = a
  | .coExistence a b, σ => a ∈ σ ↔ b ∈ σ
  | .notCoExistence a b, σ => ¬ (a ∈ σ ∧ b ∈ σ)
  | .notSuccession a b, σ =>
      ∀ (i j : ℕ) (hi : i < σ.length) (hj : j < σ.length),
        i < j → σ[i] = a → σ[j] ≠ b
  | .respondedExistence a b, σ => a ∈ σ → b ∈ σ

/-- Characterization of `Satisfies (.atMost a)`. -/
theorem satisfies_atMost_iff {α : Type u} {a : α} {σ : Trace α} :
    Satisfies (.atMost a) σ ↔
      ∀ (i j : ℕ) (hi : i < σ.length) (hj : j < σ.length),
        σ[i] = a → σ[j] = a → i = j := by rfl

/-- Characterization of `Satisfies (.existence a)`. -/
theorem satisfies_existence_iff {α : Type u} {a : α} {σ : Trace α} :
    Satisfies (.existence a) σ ↔ a ∈ σ := by rfl

/-- Characterization of `Satisfies (.response a b)`. -/
theorem satisfies_response_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.response a b) σ ↔
      ∀ (i : ℕ) (hi : i < σ.length), σ[i] = a →
        ∃ (j : ℕ) (hj : j < σ.length), i < j ∧ σ[j] = b := by rfl

/-- Characterization of `Satisfies (.precedence a b)`. -/
theorem satisfies_precedence_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.precedence a b) σ ↔
      ∀ (j : ℕ) (hj : j < σ.length), σ[j] = b →
        ∃ (i : ℕ) (hi : i < σ.length), i < j ∧ σ[i] = a := by rfl

/-- Characterization of `Satisfies (.coExistence a b)`. -/
theorem satisfies_coExistence_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.coExistence a b) σ ↔ (a ∈ σ ↔ b ∈ σ) := by rfl

/-- Characterization of `Satisfies (.notCoExistence a b)`. -/
theorem satisfies_notCoExistence_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.notCoExistence a b) σ ↔ ¬ (a ∈ σ ∧ b ∈ σ) := by rfl

/-- Characterization of `Satisfies (.notSuccession a b)`. -/
theorem satisfies_notSuccession_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.notSuccession a b) σ ↔
      ∀ (i j : ℕ) (hi : i < σ.length) (hj : j < σ.length),
        i < j → σ[i] = a → σ[j] ≠ b := by rfl

/-- Characterization of `Satisfies (.respondedExistence a b)`. -/
theorem satisfies_respondedExistence_iff {α : Type u} {a b : α} {σ : Trace α} :
    Satisfies (.respondedExistence a b) σ ↔ (a ∈ σ → b ∈ σ) := by rfl

/-- Equivalence between `Satisfies (.atMost a) σ` and `σ.count a ≤ 1`. -/
theorem satisfies_atMost_iff_count_le_one {α : Type u} [BEq α] [LawfulBEq α]
    (a : α) (σ : Trace α) :
    Satisfies (.atMost a) σ ↔ σ.count a ≤ 1 := by
  induction σ with
  | nil => simp [Satisfies]
  | cons x xs ih =>
    constructor
    · intro h
      have hxs : Satisfies (.atMost a) xs := by
        intro i j hi hj hia hja
        have := h (i + 1) (j + 1) (by simp [hi]) (by simp [hj])
          (by simpa using hia) (by simpa using hja)
        omega
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ xs := by
          intro hmem
          rcases List.getElem_of_mem hmem with ⟨j, hj, hja⟩
          have := h 0 (j + 1) (by simp) (by simp [hj]) rfl (by simpa using hja)
          omega
        simp [List.count_eq_zero.mpr hnot]
      · have hcount : xs.count a ≤ 1 := ih.mp hxs
        have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp [List.count_cons, hbeq, hcount]
    · intro h
      by_cases hxa : x = a
      · subst hxa
        have hbeq : (x == x) = true := beq_self_eq_true x
        simp only [List.count_cons, hbeq, ↓reduceIte] at h
        have hzero : xs.count x = 0 := by omega
        have hnot : x ∉ xs := List.count_eq_zero.mp hzero
        intro i j hi hj hia hja
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_succ] at hja
            exact absurd (hja ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnot
        | succ i' =>
          simp only [List.getElem_cons_succ] at hia
          exact absurd (hia ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnot
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp only [List.count_cons, hbeq] at h
        have hxs : Satisfies (.atMost a) xs := ih.mpr (by simpa using h)
        intro i j hi hj hia hja
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hia
          exact absurd hia hxa
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hja
            exact absurd hja hxa
          | succ j' =>
            simp only [List.getElem_cons_succ] at hia hja
            exact congrArg Nat.succ (hxs i' j' (Nat.lt_of_succ_lt_succ hi)
              (Nat.lt_of_succ_lt_succ hj) hia hja)

/-- A nodup trace satisfies `atMost a` for every activity `a`. -/
theorem satisfies_atMost_of_nodup {α : Type u} {σ : Trace α} (hnd : σ.Nodup) (a : α) :
    Satisfies (.atMost a) σ := by
  intro i j hi hj hia hja
  exact (List.Nodup.getElem_inj_iff hnd).mp (hia.trans hja.symm)

/-- A trace of length at most 1 satisfies `atMost a`. -/
theorem satisfies_atMost_of_length_le_one {α : Type u} {σ : Trace α} (hlen : σ.length ≤ 1)
    (a : α) : Satisfies (.atMost a) σ := by
  intro i j hi hj _ _
  omega

/-- A trace of length at most 1 satisfies `notCoExistence a b` whenever `a ≠ b`. -/
theorem satisfies_notCoExistence_of_length_le_one {α : Type u} {σ : Trace α}
    (hlen : σ.length ≤ 1) {a b : α} (hab : a ≠ b) :
    Satisfies (.notCoExistence a b) σ := by
  rintro ⟨ha, hb⟩
  rcases List.getElem_of_mem ha with ⟨i, hi, hia⟩
  rcases List.getElem_of_mem hb with ⟨j, hj, hjb⟩
  have hij : i = j := by omega
  subst hij
  exact hab (hia.symm.trans hjb)

/-- A trace of length at most 1 satisfies `notSuccession a b`. -/
theorem satisfies_notSuccession_of_length_le_one {α : Type u} {σ : Trace α}
    (hlen : σ.length ≤ 1) (a b : α) :
    Satisfies (.notSuccession a b) σ := by
  intro i j hi hj hij _ _
  omega

/-- Violation of `atMost a` when `a` appears in both halves of a concatenation. -/
theorem not_satisfies_atMost_append {α : Type u} {a : α} {u v : List α}
    (hu : a ∈ u) (hv : a ∈ v) : ¬ Satisfies (.atMost a) (u ++ v) := by
  intro h
  rcases List.getElem_of_mem hu with ⟨i, hi, hia⟩
  rcases List.getElem_of_mem hv with ⟨j, hj, hja⟩
  have hEq := h i (u.length + j) (by simp [Nat.lt_add_right _ hi]) (by simp [hj])
    (by simp [List.getElem_append_left hi, hia])
    (by simp [List.getElem_append_right (Nat.le_add_right u.length j), hja])
  omega

/-- Violation of `response a b` when `a ∈ v` and `b ∉ v` in `u ++ v`. -/
theorem not_satisfies_response_append_absent {α : Type u} {a b : α} {u v : List α}
    (ha : a ∈ v) (hb : b ∉ v) : ¬ Satisfies (.response a b) (u ++ v) := by
  intro h
  rcases List.getElem_of_mem ha with ⟨i, hi, hia⟩
  have hiu : u.length + i < (u ++ v).length := by simp [hi]
  have hval : (u ++ v)[u.length + i]'hiu = a := by
    simp [List.getElem_append_right (Nat.le_add_right u.length i), hia]
  rcases h (u.length + i) hiu hval with ⟨j, hj, hij, hjb⟩
  have hge : u.length ≤ j := by omega
  have hjv : j - u.length < v.length := by simp at hj; omega
  have hbv : v[j - u.length]'hjv = b := by
    rw [← List.getElem_append_right hge]
    exact hjb
  exact hb (hbv ▸ List.getElem_mem hjv)

/-- Violation of `precedence a b` when `b ∈ u` and `a ∉ u` in `u ++ v`. -/
theorem not_satisfies_precedence_append_absent {α : Type u} {a b : α} {u v : List α}
    (hb : b ∈ u) (ha : a ∉ u) : ¬ Satisfies (.precedence a b) (u ++ v) := by
  intro h
  rcases List.getElem_of_mem hb with ⟨j, hj, hjb⟩
  have hju : j < (u ++ v).length := by simp [Nat.lt_add_right _ hj]
  have hval : (u ++ v)[j]'hju = b := by
    simp [List.getElem_append_left hj, hjb]
  rcases h j hju hval with ⟨i, hi, hij, hia⟩
  have hiu : i < u.length := by omega
  have hau : u[i]'hiu = a := by
    rw [← List.getElem_append_left hiu]
    exact hia
  exact ha (hau ▸ List.getElem_mem hiu)

/-- Violation of `notSuccession a b` when `a ∈ u` and `b ∈ v` in `u ++ v`. -/
theorem not_satisfies_notSuccession_append {α : Type u} {a b : α} {u v : List α}
    (ha : a ∈ u) (hb : b ∈ v) : ¬ Satisfies (.notSuccession a b) (u ++ v) := by
  intro h
  rcases List.getElem_of_mem ha with ⟨i, hi, hia⟩
  rcases List.getElem_of_mem hb with ⟨j, hj, hjb⟩
  have hiu : i < (u ++ v).length := by simp [Nat.lt_add_right _ hi]
  have hjv : u.length + j < (u ++ v).length := by simp [hj]
  exact h i (u.length + j) hiu hjv (by omega)
    (by simp [List.getElem_append_left hi, hia])
    (by simp [List.getElem_append_right (Nat.le_add_right u.length j), hjb])

/-- Interleaving with a trace not containing `a` preserves `atMost a`. -/
theorem satisfies_atMost_of_interleaving_absent {α : Type u} {a : α} {u v w : List α}
    (hint : IsInterleaving u v w) (hu : Satisfies (.atMost a) u) (hv : a ∉ v) :
    Satisfies (.atMost a) w := by
  classical
  rw [satisfies_atMost_iff_count_le_one] at hu ⊢
  rw [hint.count_eq, List.count_eq_zero.mpr hv, Nat.add_zero]
  exact hu

/-- A trace without `a` satisfies `atMost a`. -/
theorem satisfies_atMost_of_absent {α : Type u} {a : α} {σ : List α} (ha : a ∉ σ) :
    Satisfies (.atMost a) σ := by
  intro i _ hi _ hia
  exact absurd (hia ▸ List.getElem_mem hi) ha

/-- A nodup trace starting with `a :: b :: rest` satisfies `response a b`. -/
theorem satisfies_response_of_ordered_list {α : Type u} {a b : α} {rest : List α}
    (hnd : (a :: b :: rest).Nodup) : Satisfies (.response a b) (a :: b :: rest) := by
  intro i hi hia
  cases i with
  | zero => exact ⟨1, by simp, Nat.zero_lt_one, rfl⟩
  | succ i' =>
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    simp only [List.getElem_cons_succ] at hia
    exact absurd (hia ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) ha_not

/-- A nodup trace starting with `a :: b :: rest` satisfies `precedence a b`. -/
theorem satisfies_precedence_of_ordered_list {α : Type u} {a b : α} {rest : List α}
    (hnd : (a :: b :: rest).Nodup) : Satisfies (.precedence a b) (a :: b :: rest) := by
  intro j hj hjb
  cases j with
  | zero =>
    simp only [List.getElem_cons_zero] at hjb
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    exact absurd hjb hab
  | succ j' => exact ⟨0, by simp, Nat.zero_lt_succ j', rfl⟩

/-- Interleaving with a trace absent of `a` preserves `response a b`. -/
theorem satisfies_response_of_interleaving_left {α : Type u} {a b : α}
    {u v w : List α} (hint : IsInterleaving u v w)
    (hu : Satisfies (.response a b) u) (hav : a ∉ v) :
    Satisfies (.response a b) w := by
  induction hint with
  | nil_nil =>
    intro i hi
    simp at hi
  | @cons_left c u' v' w' h' ih =>
    intro i hi hia
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hia
      rcases hu 0 (by simp) (by simpa using hia) with ⟨j, hj, h0j, hjb⟩
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hjb
        have hbu' : b ∈ u' := hjb ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        have hbw' : b ∈ w' := (h'.mem_iff b).mpr (Or.inl hbu')
        rcases List.getElem_of_mem hbw' with ⟨k, hk, hkb⟩
        exact ⟨k + 1, by simp [hk], Nat.zero_lt_succ k, by simpa using hkb⟩
    | succ i' =>
      have hu' : Satisfies (.response a b) u' := by
        intro p hp hpa
        rcases hu (p + 1) (by simp [hp]) (by simpa using hpa) with ⟨q, hq, hpq, hqb⟩
        cases q with
        | zero => omega
        | succ q' => exact ⟨q', Nat.lt_of_succ_lt_succ hq, by omega, by simpa using hqb⟩
      simp only [List.getElem_cons_succ] at hia
      rcases ih hu' hav i' (Nat.lt_of_succ_lt_succ hi) hia with ⟨k, hk, hik, hkb⟩
      exact ⟨k + 1, by simp [hk], by omega, by simpa using hkb⟩
  | @cons_right d u' v' w' h' ih =>
    have hda : d ≠ a := fun h => hav (h ▸ List.mem_cons_self)
    have hav' : a ∉ v' := fun h => hav (List.mem_cons_of_mem d h)
    intro i hi hia
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hia
      exact absurd hia hda
    | succ i' =>
      simp only [List.getElem_cons_succ] at hia
      rcases ih hu hav' i' (Nat.lt_of_succ_lt_succ hi) hia with ⟨k, hk, hik, hkb⟩
      exact ⟨k + 1, by simp [hk], by omega, by simpa using hkb⟩

/-- Interleaving with a trace absent of `b` preserves `precedence a b`. -/
theorem satisfies_precedence_of_interleaving_left {α : Type u} {a b : α}
    {u v w : List α} (hint : IsInterleaving u v w)
    (hu : Satisfies (.precedence a b) u) (hbv : b ∉ v) :
    Satisfies (.precedence a b) w := by
  induction hint with
  | nil_nil =>
    intro j hj
    simp at hj
  | @cons_left c u' v' w' h' ih =>
    intro j hj hjb
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hjb
      rcases hu 0 (by simp) (by simpa using hjb) with ⟨i, _, hi0, _⟩
      omega
    | succ j' =>
      by_cases hca : c = a
      · exact ⟨0, by simp, Nat.zero_lt_succ j', hca⟩
      · have hu' : Satisfies (.precedence a b) u' := by
          intro q hq hqb
          rcases hu (q + 1) (by simp [hq]) (by simpa using hqb) with ⟨p, hp, hpq, hpa⟩
          cases p with
          | zero =>
            simp only [List.getElem_cons_zero] at hpa
            exact absurd hpa hca
          | succ p' => exact ⟨p', Nat.lt_of_succ_lt_succ hp, by omega, by simpa using hpa⟩
        simp only [List.getElem_cons_succ] at hjb
        rcases ih hu' hbv j' (Nat.lt_of_succ_lt_succ hj) hjb with ⟨k, hk, hkj, hka⟩
        exact ⟨k + 1, by simp [hk], by omega, by simpa using hka⟩
  | @cons_right d u' v' w' h' ih =>
    have hdb : d ≠ b := fun h => hbv (h ▸ List.mem_cons_self)
    have hbv' : b ∉ v' := fun h => hbv (List.mem_cons_of_mem d h)
    intro j hj hjb
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hjb
      exact absurd hjb hdb
    | succ j' =>
      simp only [List.getElem_cons_succ] at hjb
      rcases ih hu hbv' j' (Nat.lt_of_succ_lt_succ hj) hjb with ⟨k, hk, hkj, hka⟩
      exact ⟨k + 1, by simp [hk], by omega, by simpa using hka⟩

/-- Concatenation preserves `response a b`. -/
theorem satisfies_response_append {α : Type u} {a b : α} {u v : List α}
    (hu : Satisfies (.response a b) u) (hv : Satisfies (.response a b) v) :
    Satisfies (.response a b) (u ++ v) := by
  intro i hi hia
  by_cases hiu : i < u.length
  · rw [List.getElem_append_left hiu] at hia
    rcases hu i hiu hia with ⟨j, hj, hij, hjb⟩
    exact ⟨j, by simp [Nat.lt_add_right _ hj], hij, by simp [List.getElem_append_left hj, hjb]⟩
  · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
    have hiv : i - u.length < v.length := by simp at hi; omega
    rw [List.getElem_append_right hge] at hia
    rcases hv (i - u.length) hiv hia with ⟨j, hj, hij, hjb⟩
    exact ⟨u.length + j, by simp [hj], by omega,
      by simp [List.getElem_append_right (Nat.le_add_right u.length j), hjb]⟩

/-- Concatenation preserves `precedence a b`. -/
theorem satisfies_precedence_append {α : Type u} {a b : α} {u v : List α}
    (hu : Satisfies (.precedence a b) u) (hv : Satisfies (.precedence a b) v) :
    Satisfies (.precedence a b) (u ++ v) := by
  intro j hj hjb
  by_cases hju : j < u.length
  · rw [List.getElem_append_left hju] at hjb
    rcases hu j hju hjb with ⟨i, hi, hij, hia⟩
    exact ⟨i, by simp [Nat.lt_add_right _ hi], hij, by simp [List.getElem_append_left hi, hia]⟩
  · have hge : u.length ≤ j := Nat.le_of_not_lt hju
    have hjv : j - u.length < v.length := by simp at hj; omega
    rw [List.getElem_append_right hge] at hjb
    rcases hv (j - u.length) hjv hjb with ⟨i, hi, hij, hia⟩
    exact ⟨u.length + i, by simp [hi], by omega,
      by simp [List.getElem_append_right (Nat.le_add_right u.length i), hia]⟩

/-- Flattening preserves `response a b`. -/
theorem satisfies_response_flatten {α : Type u} {a b : α} {L : List (List α)}
    (hL : ∀ y ∈ L, Satisfies (.response a b) y) :
    Satisfies (.response a b) L.flatten := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons y ys ih =>
    simp only [List.flatten_cons]
    exact satisfies_response_append (hL y List.mem_cons_self)
      (ih (fun z hz => hL z (List.mem_cons_of_mem y hz)))

/-- Flattening preserves `precedence a b`. -/
theorem satisfies_precedence_flatten {α : Type u} {a b : α} {L : List (List α)}
    (hL : ∀ y ∈ L, Satisfies (.precedence a b) y) :
    Satisfies (.precedence a b) L.flatten := by
  induction L with
  | nil => intro j hj; simp at hj
  | cons y ys ih =>
    simp only [List.flatten_cons]
    exact satisfies_precedence_append (hL y List.mem_cons_self)
      (ih (fun z hz => hL z (List.mem_cons_of_mem y hz)))

/-- A trace without `a` vacuously satisfies `response a b`. -/
theorem satisfies_response_of_absent_a {α : Type u} {a b : α} {σ : List α}
    (ha : a ∉ σ) : Satisfies (.response a b) σ := by
  intro i hi hia
  exact absurd (hia ▸ List.getElem_mem hi) ha

/-- A trace without `b` vacuously satisfies `precedence a b`. -/
theorem satisfies_precedence_of_absent_b {α : Type u} {a b : α} {σ : List α}
    (hb : b ∉ σ) : Satisfies (.precedence a b) σ := by
  intro j hj hjb
  exact absurd (hjb ▸ List.getElem_mem hj) hb

/-- If `b ∈ v` and `a ∉ v`, then `u ++ v` satisfies `response a b`. -/
theorem satisfies_response_append_of_mem_right {α : Type u} {a b : α} {u v : List α}
    (hb : b ∈ v) (hav : a ∉ v) : Satisfies (.response a b) (u ++ v) := by
  intro i hi hia
  by_cases hiu : i < u.length
  · rcases List.getElem_of_mem hb with ⟨j, hj, hjb⟩
    exact ⟨u.length + j, by simp [hj], by omega,
      by simp [List.getElem_append_right (Nat.le_add_right u.length j), hjb]⟩
  · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
    have hiv : i - u.length < v.length := by simp at hi; omega
    rw [List.getElem_append_right hge] at hia
    exact absurd (hia ▸ List.getElem_mem hiv) hav

/-- If `a ∈ u` and `b ∉ u`, then `u ++ v` satisfies `precedence a b`. -/
theorem satisfies_precedence_append_of_mem_left {α : Type u} {a b : α} {u v : List α}
    (ha : a ∈ u) (hbu : b ∉ u) : Satisfies (.precedence a b) (u ++ v) := by
  intro j hj hjb
  by_cases hju : j < u.length
  · rw [List.getElem_append_left hju] at hjb
    exact absurd (hjb ▸ List.getElem_mem hju) hbu
  · rcases List.getElem_of_mem ha with ⟨i, hi, hia⟩
    exact ⟨i, by simp [Nat.lt_add_right _ hi], by omega,
      by simp [List.getElem_append_left hi, hia]⟩

/-- Interleaving with a trace disjoint from `{a, b}` preserves `notSuccession a b`. -/
theorem satisfies_notSuccession_of_interleaving_absent {α : Type u} {a b : α}
    {u v w : List α} (hint : IsInterleaving u v w)
    (hu : Satisfies (.notSuccession a b) u) (hav : a ∉ v) (hbv : b ∉ v) :
    Satisfies (.notSuccession a b) w := by
  intro i j hi hj hij hia hjb
  rcases hint.exists_order_left hav hbv hij hj hia hjb with ⟨i', j', hij', hj', hi', hjb'⟩
  exact hu i' j' (Nat.lt_trans hij' hj') hj' hij' hi' hjb'

/-- If `a ∉ u` and `b ∉ v`, then `u ++ v` satisfies `notSuccession a b`. -/
theorem satisfies_notSuccession_append_of_absent {α : Type u} {a b : α} {u v : List α}
    (hau : a ∉ u) (hbv : b ∉ v) : Satisfies (.notSuccession a b) (u ++ v) := by
  intro i j hi hj hij hia hjb
  by_cases hiu : i < u.length
  · rw [List.getElem_append_left hiu] at hia
    exact hau (hia ▸ List.getElem_mem hiu)
  · have hge : u.length ≤ j := by omega
    have hjv : j - u.length < v.length := by simp at hj; omega
    rw [List.getElem_append_right hge] at hjb
    exact hbv (hjb ▸ List.getElem_mem hjv)

/-- A trace missing either `a` or `b` satisfies `notSuccession a b`. -/
theorem satisfies_notSuccession_of_absent_left {α : Type u} {a b : α} {σ : List α}
    (ha : a ∉ σ) : Satisfies (.notSuccession a b) σ := by
  intro i _ hi _ _ hia _
  exact absurd (hia ▸ List.getElem_mem hi) ha

/-- A trace missing `b` satisfies `notSuccession a b`. -/
theorem satisfies_notSuccession_of_absent_right {α : Type u} {a b : α} {σ : List α}
    (hb : b ∉ σ) : Satisfies (.notSuccession a b) σ := by
  intro _ j _ hj _ _ hjb
  exact absurd (hjb ▸ List.getElem_mem hj) hb

/-- Every trace of an event log satisfies a rule set `R`. -/
def LogSatisfies {α : Type u} (L : EventLog α) (R : Set (DeclareRule α)) : Prop :=
  ∀ σ ∈ L, ∀ r ∈ R, r.Satisfies σ

/-- Characterization of `LogSatisfies`. -/
theorem logSatisfies_iff {α : Type u} {L : EventLog α} {R : Set (DeclareRule α)} :
    LogSatisfies L R ↔ ∀ σ ∈ L, ∀ r ∈ R, r.Satisfies σ := by rfl

end DeclareRule

/-- Semantic constraint violation `c ⊭ r` (Section 5.1, Definition of Constraint violation,
lines 253–255): every process tree `M ∈ M_c` allows at least one trace `σ ∈ φ(M)` violating `r`. -/
def CutViolates {α : Type u} (c : BinaryCut α) (r : DeclareRule α) : Prop :=
  ∀ M ∈ c.treesOfCut, ∃ σ ∈ M.language, ¬ r.Satisfies σ

/-- Characterization of `CutViolates`. -/
theorem cutViolates_iff {α : Type u} {c : BinaryCut α} {r : DeclareRule α} :
    CutViolates c r ↔ ∀ M ∈ c.treesOfCut, ∃ σ ∈ M.language, ¬ r.Satisfies σ := by rfl

/-- Syntactic rejection predicate encoding Tables 1 and 2 of Section 5.2 (lines 272–315)
for an active rule whose activities belong to `c.alphabet`. -/
def CutTableRejects {α : Type u} (c : BinaryCut α) : DeclareRule α → Prop
  | .atMost a =>
      a ∈ c.alphabet ∧ c.op = .loop
  | .existence a =>
      a ∈ c.alphabet ∧ (c.op = .xor ∨ (c.op = .loop ∧ a ∈ c.right))
  | .response a b =>
      (c.op = .seq ∧ a ∈ c.right ∧ b ∈ c.left) ∨
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.left ∧ b ∈ c.right)
  | .precedence a b =>
      (c.op = .seq ∧ a ∈ c.right ∧ b ∈ c.left) ∨
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.right ∧ b ∈ c.left)
  | .coExistence a b =>
      (c.op = .xor ∨ c.op = .loop) ∧
      ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))
  | .notCoExistence a b =>
      (a ∈ c.alphabet ∧ b ∈ c.alphabet) ∧
      (c.op = .loop ∨
        ((c.op = .seq ∨ c.op = .par) ∧
          ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))))
  | .notSuccession a b =>
      (a ∈ c.alphabet ∧ b ∈ c.alphabet) ∧
      (c.op = .loop ∨
        (c.op = .seq ∧ a ∈ c.left ∧ b ∈ c.right) ∨
        (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))))
  | .respondedExistence a b =>
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.left ∧ b ∈ c.right)

/-- Equation lemma for `CutTableRejects` on `atMost`. -/
theorem cutTableRejects_atMost_iff {α : Type u} {c : BinaryCut α} {a : α} :
    CutTableRejects c (.atMost a) ↔ a ∈ c.alphabet ∧ c.op = .loop := by rfl

/-- Equation lemma for `CutTableRejects` on `existence`. -/
theorem cutTableRejects_existence_iff {α : Type u} {c : BinaryCut α} {a : α} :
    CutTableRejects c (.existence a) ↔
      a ∈ c.alphabet ∧ (c.op = .xor ∨ (c.op = .loop ∧ a ∈ c.right)) := by rfl

/-- Equation lemma for `CutTableRejects` on `response`. -/
theorem cutTableRejects_response_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.response a b) ↔
      (c.op = .seq ∧ a ∈ c.right ∧ b ∈ c.left) ∨
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.left ∧ b ∈ c.right) := by rfl

/-- Equation lemma for `CutTableRejects` on `precedence`. -/
theorem cutTableRejects_precedence_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.precedence a b) ↔
      (c.op = .seq ∧ a ∈ c.right ∧ b ∈ c.left) ∨
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.right ∧ b ∈ c.left) := by rfl

/-- Equation lemma for `CutTableRejects` on `coExistence`. -/
theorem cutTableRejects_coExistence_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.coExistence a b) ↔
      (c.op = .xor ∨ c.op = .loop) ∧
      ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) := by rfl

/-- Equation lemma for `CutTableRejects` on `notCoExistence`. -/
theorem cutTableRejects_notCoExistence_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.notCoExistence a b) ↔
      (a ∈ c.alphabet ∧ b ∈ c.alphabet) ∧
      (c.op = .loop ∨
        ((c.op = .seq ∨ c.op = .par) ∧
          ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)))) := by rfl

/-- Equation lemma for `CutTableRejects` on `notSuccession`. -/
theorem cutTableRejects_notSuccession_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.notSuccession a b) ↔
      (a ∈ c.alphabet ∧ b ∈ c.alphabet) ∧
      (c.op = .loop ∨
        (c.op = .seq ∧ a ∈ c.left ∧ b ∈ c.right) ∨
        (c.op = .par ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)))) := by rfl

/-- Equation lemma for `CutTableRejects` on `respondedExistence`. -/
theorem cutTableRejects_respondedExistence_iff {α : Type u} {c : BinaryCut α} {a b : α} :
    CutTableRejects c (.respondedExistence a b) ↔
      (c.op = .xor ∧ ((a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left))) ∨
      (c.op = .loop ∧ a ∈ c.left ∧ b ∈ c.right) := by rfl

/-- Computable boolean decision procedure for the pruning tables (Tables 1 and 2). -/
@[expose]
def cutTableRejectsBool {α : Type u} [DecidableEq α] (c : BinaryCut α) :
    DeclareRule α → Bool
  | .atMost a =>
      (a ∈ c.left || a ∈ c.right) && (c.op == .loop)
  | .existence a =>
      (a ∈ c.left || a ∈ c.right) &&
        ((c.op == .xor) || (c.op == .loop && decide (a ∈ c.right)))
  | .response a b =>
      (c.op == .seq && decide (a ∈ c.right) && decide (b ∈ c.left)) ||
      ((c.op == .xor || c.op == .par) &&
        ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
         (decide (a ∈ c.right) && decide (b ∈ c.left)))) ||
      (c.op == .loop && decide (a ∈ c.left) && decide (b ∈ c.right))
  | .precedence a b =>
      (c.op == .seq && decide (a ∈ c.right) && decide (b ∈ c.left)) ||
      ((c.op == .xor || c.op == .par) &&
        ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
         (decide (a ∈ c.right) && decide (b ∈ c.left)))) ||
      (c.op == .loop && decide (a ∈ c.right) && decide (b ∈ c.left))
  | .coExistence a b =>
      (c.op == .xor || c.op == .loop) &&
        ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
         (decide (a ∈ c.right) && decide (b ∈ c.left)))
  | .notCoExistence a b =>
      (a ∈ c.left || a ∈ c.right) && (b ∈ c.left || b ∈ c.right) &&
        ((c.op == .loop) ||
          ((c.op == .seq || c.op == .par) &&
            ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
             (decide (a ∈ c.right) && decide (b ∈ c.left)))))
  | .notSuccession a b =>
      (a ∈ c.left || a ∈ c.right) && (b ∈ c.left || b ∈ c.right) &&
        ((c.op == .loop) ||
          (c.op == .seq && decide (a ∈ c.left) && decide (b ∈ c.right)) ||
          (c.op == .par &&
            ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
             (decide (a ∈ c.right) && decide (b ∈ c.left)))))
  | .respondedExistence a b =>
      (c.op == .xor &&
        ((decide (a ∈ c.left) && decide (b ∈ c.right)) ||
         (decide (a ∈ c.right) && decide (b ∈ c.left)))) ||
      (c.op == .loop && decide (a ∈ c.left) && decide (b ∈ c.right))

/-- Agreement between `cutTableRejectsBool` and `CutTableRejects`. -/
theorem cutTableRejectsBool_eq_true_iff {α : Type u} [DecidableEq α]
    (c : BinaryCut α) (r : DeclareRule α) :
    cutTableRejectsBool c r = true ↔ CutTableRejects c r := by
  cases r <;>
    simp only [cutTableRejectsBool, CutTableRejects, BinaryCut.mem_alphabet_iff,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] <;>
    tauto

/-- Strict candidate cut pruning (Section 5.2, line 262 & Section 7, line 538): keeps only cuts
not violating any active rule in `R` (a rule whose activities all belong to `c.alphabet`). -/
def pruneCuts {α : Type u} (C : Set (BinaryCut α)) (R : Set (DeclareRule α)) :
    Set (BinaryCut α) :=
  {c ∈ C | ∀ r ∈ R, r.activities ⊆ c.alphabet → ¬ CutViolates c r}

/-- Membership characterization for `pruneCuts`. -/
theorem mem_pruneCuts {α : Type u} {C : Set (BinaryCut α)} {R : Set (DeclareRule α)}
    {c : BinaryCut α} :
    c ∈ pruneCuts C R ↔ c ∈ C ∧ ∀ r ∈ R, r.activities ⊆ c.alphabet → ¬ CutViolates c r := by
  rfl

/-- Candidate cut pruning with fallback (Section 5.2, lines 262–263 & Section 7, line 534):
returns `pruneCuts C R` when nonempty, otherwise falls back to the unpruned candidate set `C`. -/
noncomputable def pruneCutsWithFallback {α : Type u}
    (C : Set (BinaryCut α)) (R : Set (DeclareRule α)) : Set (BinaryCut α) := by
  classical
  exact if (pruneCuts C R).Nonempty then pruneCuts C R else C

/-- When all candidate cuts are rejected by `R`, `pruneCutsWithFallback` returns `C`. -/
theorem pruneCutsWithFallback_of_empty {α : Type u} {C : Set (BinaryCut α)}
    {R : Set (DeclareRule α)} (h : pruneCuts C R = ∅) :
    pruneCutsWithFallback C R = C := by
  classical
  simp [pruneCutsWithFallback, h]

/-- When at least one candidate cut survives `R`, `pruneCutsWithFallback` returns
`pruneCuts C R`. -/
theorem pruneCutsWithFallback_of_nonempty {α : Type u} {C : Set (BinaryCut α)}
    {R : Set (DeclareRule α)} (h : (pruneCuts C R).Nonempty) :
    pruneCutsWithFallback C R = pruneCuts C R := by
  classical
  simp [pruneCutsWithFallback, h]

end Papers.arxiv_2408_17326

end
