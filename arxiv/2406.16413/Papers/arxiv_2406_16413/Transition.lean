module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Marin, "Counting Polyominoes in a Rectangle b x h", arXiv:2406.16413 (v1),
https://arxiv.org/abs/2406.16413v1, EPTCS 403 (2024), pp. 145-149, DOI: 10.4204/EPTCS.403.30.
Original paper copyright (c) 2024 Louis Marin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2406_16413.StateSpace

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation

/-!
# Transition Function $\delta_b$ and Automaton $\mathcal{A}_b$

This module defines Marin's partial transition function $\delta_b : Q_b \times \Sigma_b
\rightharpoonup Q_b$ via its *no-lost-component* domain guard, *Vertical connexity* labeling
$x$, *Horizontal connexity* run-linking equivalence closure and left-to-right renumbering $w'$,
and *Adjacency* update $(l', r') = (l \vee u_1, r \vee u_b)$, together with the deterministic
finite automaton $\mathcal{A}_b$ (realized both as an `Option`-valued partial transition system on
$Q_b$ and as a Mathlib `DFA (PolyominoRow b) (Option (AutomatonState b))` with a dead sink
`none`).

We prove that every valid transition preserves the state invariants (*Empty row*, *Inscription*,
*Separation*, *Non-crossing*, and canonicality) so $\delta_b$ maps $Q_b \times \Sigma_b$ into
`Option (AutomatonState b)` without ever dropping a valid state, and we verify Marin's Example 1
and Figure 1 traces.

## Main declarations

- `CanTransition`: the domain guard of $\delta_b$: every nonzero label $a$
  occurring in $w$ satisfies $\mathrm{Pos}_a(w) \cap \mathrm{Pos}_1(u) \neq \emptyset$.
- `verticalWord`: the *Vertical connexity* intermediate word $x : \mathrm{Fin}\,b \to \mathbb{N}$.
- `NextRowStep`, `NextRowRel`, `nextRowWord`: the *Horizontal connexity* equivalence closure on
  selected cells of $u$ and left-to-right incremental assignment of labels in
  $\{1, \dots, \lceil b/2 \rceil\}$.
- `transitionPartial`, `polyominoDFA`: Marin's partial transition function $\delta_b$ and the
  deterministic finite automaton $\mathcal{A}_b$.
- `example1_vertical_and_nextRowWord`, `figure1_accepted`: exact verification of Example 1 and the
  Figure 1 $5 \times 9$ polyomino trace.

## Source correspondence

- `main.tex` (arXiv:2406.16413v1), Section 2 (lines 198–337):
  definition of $\mathcal{A}_b = (\Sigma_b, Q_b, q_{0,b}, F_b, \delta_b)$, *Vertical connexity*,
  *Horizontal connexity*, *Adjacency*, Example 1, and Figure 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16413

open Combinatorics.Grid

/-! ### Domain Guard and Vertical Connexity -/

section TransitionConstruction

/-- The domain guard of Marin's partial transition function $\delta_b$: for every label
$a \in \{1, \dots, \lceil b/2 \rceil\}$, if $\mathrm{Pos}_a(w)$ is nonempty then
$\mathrm{Pos}_a(w) \cap \mathrm{Pos}_1(u) \neq \emptyset$ (no connected component is lost). -/
def CanTransition {b : ℕ} (w : RowWord b) (u : Fin b → Bool) : Prop :=
  ∀ a : Fin (maxCompLabel b + 1), a.1 ≠ 0 →
    (posSet a w).Nonempty → (posSet a w ∩ posSet true u).Nonempty

/-- Logical characterization of `CanTransition`. -/
@[simp, grind =] lemma canTransition_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool} :
    CanTransition w u ↔
      ∀ a : Fin (maxCompLabel b + 1), a.1 ≠ 0 →
        (posSet a w).Nonempty → (posSet a w ∩ posSet true u).Nonempty := Iff.rfl

/-- Elementwise characterization of `CanTransition`: for every column $i$
with $w_i \neq 0$, there exists a column $j$ with $w_j = w_i$ and $u_j = \mathbf{T}$. -/
lemma canTransition_iff_forall_col {b : ℕ} {w : RowWord b} {u : Fin b → Bool} :
    CanTransition w u ↔ ∀ i : Fin b, (w i).1 ≠ 0 → ∃ j : Fin b, w j = w i ∧ u j = true := by
  constructor
  · intro h i hwi
    obtain ⟨j, hj⟩ := h (w i) hwi ⟨i, mem_posSet.mpr rfl⟩
    simp only [Finset.mem_inter, mem_posSet] at hj
    exact ⟨j, hj.1, hj.2⟩
  · intro h a ha ⟨i, hi⟩
    rw [mem_posSet] at hi
    obtain ⟨j, hjw, hju⟩ := h i (hi.symm ▸ ha)
    exact ⟨j, Finset.mem_inter.mpr ⟨mem_posSet.mpr (hjw.trans hi), mem_posSet.mpr hju⟩⟩

instance instDecidableCanTransition {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    Decidable (CanTransition w u) := by
  unfold CanTransition
  infer_instance

/-- Every binary row $u$ can transition from the all-zero initial word $0^b$. -/
lemma canTransition_zeroRowWord {b : ℕ} (u : Fin b → Bool) :
    CanTransition (zeroRowWord b) u := by
  rw [canTransition_iff_forall_col]
  intro i hi
  simp at hi

/-- Maximum label occurring in a row-state word $w$. -/
def maxWordLabel {b : ℕ} (w : RowWord b) : ℕ :=
  Finset.univ.sup fun i : Fin b ↦ (w i).1

/-- Definitional unfolding of `maxWordLabel`. -/
lemma maxWordLabel_def {b : ℕ} (w : RowWord b) :
    maxWordLabel w = Finset.univ.sup fun i : Fin b ↦ (w i).1 := rfl

/-- Every entry of $w$ is bounded above by `maxWordLabel w`. -/
lemma le_maxWordLabel {b : ℕ} (w : RowWord b) (i : Fin b) : (w i).1 ≤ maxWordLabel w :=
  Finset.le_sup (f := fun j : Fin b ↦ (w j).1) (Finset.mem_univ i)

/-- The number of fresh-component positions strictly to the left of index $i$: positions $j < i$
with $u_j = \mathbf{T}$ and $w_j = 0$. -/
def freshCountBefore {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) : ℕ :=
  (Finset.univ.filter fun j : Fin b ↦ j < i ∧ u j = true ∧ (w j).1 = 0).card

/-- Definitional unfolding of `freshCountBefore`. -/
lemma freshCountBefore_def {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    freshCountBefore w u i =
      (Finset.univ.filter fun j : Fin b ↦ j < i ∧ u j = true ∧ (w j).1 = 0).card := rfl

/-- Monotonicity of `freshCountBefore`: if $j < i$ and $u_j = \mathbf{T}$ with $w_j = 0$, then
`freshCountBefore w u j < freshCountBefore w u i`. -/
lemma freshCountBefore_lt_of_lt {b : ℕ} (w : RowWord b) (u : Fin b → Bool) {j i : Fin b}
    (hji : j < i) (huj : u j = true) (hwj : (w j).1 = 0) :
    freshCountBefore w u j < freshCountBefore w u i := by
  rw [freshCountBefore_def, freshCountBefore_def]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨lt_trans hk.1 hji, hk.2⟩
  · have hj_mem : j ∈ Finset.univ.filter (fun k : Fin b ↦ k < i ∧ u k = true ∧ (w k).1 = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, huj, hwj⟩
    rw [← heq] at hj_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
    exact lt_irrefl j hj_mem.1

/-- The *Vertical connexity* intermediate word $x : \mathrm{Fin}\,b \to \mathbb{N}$:
- if $u_i = \mathbf{F}$ then $x_i = 0$;
- if $u_i = \mathbf{T}$ and $w_i \neq 0$ then $x_i = w_i$;
- if $u_i = \mathbf{T}$ and $w_i = 0$ then $x_i = N + 1$ where
  $N = \max \{w_1, \dots, w_b, x_1, \dots, x_{i-1}\}$, which equals
  `maxWordLabel w + freshCountBefore w u i + 1`. -/
def verticalWord {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) : ℕ :=
  if u i = false then 0
  else if (w i).1 ≠ 0 then (w i).1
  else maxWordLabel w + freshCountBefore w u i + 1

/-- Definitional unfolding of `verticalWord`. -/
lemma verticalWord_def {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    verticalWord w u i =
      if u i = false then 0
      else if (w i).1 ≠ 0 then (w i).1
      else maxWordLabel w + freshCountBefore w u i + 1 := rfl

/-- `verticalWord w u i = 0` if and only if `u i = false`. -/
@[simp, grind =] lemma verticalWord_eq_zero_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {i : Fin b} : verticalWord w u i = 0 ↔ u i = false := by
  rw [verticalWord_def]
  split_ifs with hu hw
  · simp [hu]
  · simp [hu, hw]
  · simp [hu]

/-- `verticalWord w u i ≠ 0` if and only if `u i = true`. -/
@[grind =] lemma verticalWord_ne_zero_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {i : Fin b} : verticalWord w u i ≠ 0 ↔ u i = true := by
  rw [ne_eq, verticalWord_eq_zero_iff]
  cases u i <;> simp

/-- Exact match with Marin's recursive *Vertical connexity* specification
$x_i = \max(\{w_1, \dots, w_b\} \cup \{x_1, \dots, x_{i-1}\}) + 1$ when $u_i = \mathbf{T}$ and
$w_i = 0$. -/
theorem verticalWord_eq_max_succ {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b)
    (hui : u i = true) (hwi : (w i).1 = 0) :
    verticalWord w u i =
      max (maxWordLabel w)
        ((Finset.univ.filter fun j : Fin b ↦ j < i).sup (verticalWord w u)) + 1 := by
  have hsup : ∀ k : Fin b,
      max (maxWordLabel w)
        ((Finset.univ.filter fun j : Fin b ↦ j < k).sup (verticalWord w u)) =
      maxWordLabel w + freshCountBefore w u k := by
    intro k
    induction hk : k.1 using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      by_cases hfresh : freshCountBefore w u k = 0
      · rw [hfresh, Nat.add_zero]
        apply max_eq_left
        refine Finset.sup_le fun j hj ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hj).2
        rw [verticalWord_def]
        split_ifs with huj hwj
        · exact Nat.zero_le _
        · exact le_maxWordLabel w j
        · exfalso
          have hpos : 0 < freshCountBefore w u k := by
            rw [freshCountBefore_def, Finset.card_pos]
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, by simpa using huj,
              by simpa using hwj⟩⟩
          omega
      · set S := Finset.univ.filter fun j : Fin b ↦ j < k ∧ u j = true ∧ (w j).1 = 0
        have hSne : S.Nonempty := Finset.card_pos.mp (by rw [← freshCountBefore_def]; omega)
        set jmax := S.max' hSne
        have hjmax_mem := Finset.mem_filter.mp (S.max'_mem hSne)
        have hjmax_lt : jmax < k := hjmax_mem.2.1
        have hjmax_u : u jmax = true := hjmax_mem.2.2.1
        have hjmax_w : (w jmax).1 = 0 := hjmax_mem.2.2.2
        have hjmax_cnt : freshCountBefore w u jmax + 1 = freshCountBefore w u k := by
          have hsub :
              (Finset.univ.filter fun j : Fin b ↦ j < jmax ∧ u j = true ∧ (w j).1 = 0) =
              S.erase jmax := by
            ext j
            simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, h3⟩
              exact ⟨ne_of_lt h1, lt_trans h1 hjmax_lt, h2, h3⟩
            · rintro ⟨hne, h1, h2, h3⟩
              have hle : j ≤ jmax := S.le_max' j (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, h1, h2, h3⟩)
              exact ⟨lt_of_le_of_ne hle hne, h2, h3⟩
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          rw [freshCountBefore_def, hsub, Finset.card_erase_of_mem (S.max'_mem hSne)]
          change S.card - 1 + 1 = S.card
          omega
        apply le_antisymm
        · refine max_le (Nat.le_add_right _ _) (Finset.sup_le fun j hj ↦ ?_)
          have hjk : j < k := (Finset.mem_filter.mp hj).2
          rw [verticalWord_def]
          split_ifs with huj hwj
          · exact Nat.zero_le _
          · exact le_trans (le_maxWordLabel w j) (Nat.le_add_right _ _)
          · have hle : j ≤ jmax := S.le_max' j (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hjk, by cases h : u j <;> simp_all, not_not.mp hwj⟩)
            have hcnt_le : freshCountBefore w u j ≤ freshCountBefore w u jmax := by
              rw [freshCountBefore_def, freshCountBefore_def]
              apply Finset.card_le_card
              intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              exact ⟨lt_of_lt_of_le ht.1 hle, ht.2⟩
            omega
        · have hjmax_in : jmax ∈ Finset.univ.filter fun j : Fin b ↦ j < k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmax_lt⟩
          have hval : verticalWord w u jmax = maxWordLabel w + freshCountBefore w u k := by
            rw [verticalWord_def, ite_eq_right (by simp [hjmax_u]),
              ite_eq_right (by simp [hjmax_w])]
            omega
          rw [← hval]
          exact le_trans (Finset.le_sup (f := verticalWord w u) hjmax_in) (le_max_right _ _)
  rw [hsup i, verticalWord_def, ite_eq_right (by simp [hui]), ite_eq_right (by simp [hwi])]

/-- Two columns $i, j$ carry the same nonzero value in `verticalWord w u` iff either $i = j$
(and $u_i = \mathbf{T}$) or both carry the same nonzero label in $w$ (and $u_i = u_j = \mathbf{T}$).
-/
lemma verticalWord_eq_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (hui : u i = true) (huj : u j = true) :
    verticalWord w u i = verticalWord w u j ↔
      i = j ∨ ((w i).1 ≠ 0 ∧ w i = w j) := by
  have hi_nf : u i ≠ false := by simp [hui]
  have hj_nf : u j ≠ false := by simp [huj]
  rw [verticalWord_def, verticalWord_def, ite_eq_right hi_nf, ite_eq_right hj_nf]
  by_cases hwi : (w i).1 ≠ 0 <;> by_cases hwj : (w j).1 ≠ 0
  · rw [ite_eq_left hwi, ite_eq_left hwj]
    constructor
    · intro h; exact Or.inr ⟨hwi, Fin.ext h⟩
    · rintro (rfl | ⟨-, heq⟩)
      · rfl
      · exact congrArg Fin.val heq
  · rw [ite_eq_left hwi, ite_eq_right hwj]
    have hle := le_maxWordLabel w i
    constructor
    · intro h; omega
    · rintro (rfl | ⟨-, heq⟩)
      · exact absurd hwi hwj
      · exact absurd (heq ▸ hwi) hwj
  · rw [ite_eq_right hwi, ite_eq_left hwj]
    have hle := le_maxWordLabel w j
    constructor
    · intro h; omega
    · rintro (rfl | ⟨h1, -⟩)
      · exact absurd hwj hwi
      · exact absurd h1 hwi
  · rw [ite_eq_right hwi, ite_eq_right hwj]
    have hwi0 : (w i).1 = 0 := not_not.mp hwi
    have hwj0 : (w j).1 = 0 := not_not.mp hwj
    constructor
    · intro h
      left
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := freshCountBefore_lt_of_lt w u (show i < j from hlt) hui hwi0
        omega
      · have := freshCountBefore_lt_of_lt w u (show j < i from hgt) huj hwj0
        omega
    · rintro (rfl | ⟨h1, -⟩)
      · rfl
      · exact absurd h1 hwi

/-! ### Horizontal Connexity, Run Linking, and Next-Row Labeling -/

/-- One-step connectivity on selected columns of row $u$: two columns $i, j$ are directly
connected in the new row if both have $u_i = u_j = \mathbf{T}$ and either they are horizontally
adjacent ($|i - j| = 1$) or they carry the same nonzero label in `verticalWord w u` (i.e., are
connected through the previous row $w$). -/
def NextRowStep {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i j : Fin b) : Prop :=
  u i = true ∧ u j = true ∧
    (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ verticalWord w u i = verticalWord w u j)

/-- Logical characterization of `NextRowStep`. -/
@[simp, grind =] lemma nextRowStep_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b} :
    NextRowStep w u i j ↔
      u i = true ∧ u j = true ∧
        (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ verticalWord w u i = verticalWord w u j) := Iff.rfl

/-- Symmetry of `NextRowStep`. -/
lemma NextRowStep.symm {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (h : NextRowStep w u i j) : NextRowStep w u j i := by
  obtain ⟨hi, hj, h1 | h2 | h3⟩ := h
  · exact ⟨hj, hi, Or.inr (Or.inl h1)⟩
  · exact ⟨hj, hi, Or.inl h2⟩
  · exact ⟨hj, hi, Or.inr (Or.inr h3.symm)⟩

/-- Equivalence closure (reflexive-transitive closure of the symmetric step relation) of
`NextRowStep w u` on $\mathrm{Fin}\,b$. On selected columns ($u_i = u_j = \mathbf{T}$), this is
exact horizontal-plus-vertical component connectivity in the new row: two selected columns are
related iff their horizontally connected runs in $x$ are *linked* (directly or indirectly) in
Marin's *Horizontal connexity* construction. -/
def NextRowRel {b : ℕ} (w : RowWord b) (u : Fin b → Bool) : Fin b → Fin b → Prop :=
  Relation.ReflTransGen (NextRowStep w u)

/-- `NextRowRel` is reflexive. -/
lemma NextRowRel.refl {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    NextRowRel w u i i := Relation.ReflTransGen.refl

/-- `NextRowRel` is symmetric. -/
lemma NextRowRel.symm {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (h : NextRowRel w u i j) : NextRowRel w u j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- `NextRowRel` is transitive. -/
lemma NextRowRel.trans {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j k : Fin b}
    (h1 : NextRowRel w u i j) (h2 : NextRowRel w u j k) : NextRowRel w u i k :=
  Relation.ReflTransGen.trans h1 h2

/-- If two columns are related by `NextRowRel` and distinct, both must be selected in $u$. -/
lemma NextRowRel.selected_of_ne {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (h : NextRowRel w u i j) (hne : i ≠ j) : u i = true ∧ u j = true := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail y z _ hyz ih =>
    by_cases hxyeq : i = y
    · subst hxyeq; exact ⟨hyz.1, hyz.2.1⟩
    · exact ⟨(ih hxyeq).1, hyz.2.1⟩

/-- If $u_i = \mathbf{T}$ and $i \le k \le j$ lies inside an all-true horizontal run of $u$,
then $i$ and $j$ are related by `NextRowRel w u`. -/
lemma NextRowRel.of_horiz_run {b : ℕ} (w : RowWord b) (u : Fin b → Bool) {i j : Fin b}
    (hij : i ≤ j) (hall : ∀ k : Fin b, i ≤ k → k ≤ j → u k = true) :
    NextRowRel w u i j := by
  induction hd : j.1 - i.1 generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by have : i.1 ≤ j.1 := hij; omega)
    subst heq; exact NextRowRel.refl w u i
  | succ d ih =>
    have hjpos : 0 < j.1 := by omega
    let j' : Fin b := ⟨j.1 - 1, by omega⟩
    have hij' : i ≤ j' := by change i.1 ≤ j.1 - 1; have : i.1 ≤ j.1 := hij; omega
    have hj'j : j' ≤ j := by change j.1 - 1 ≤ j.1; omega
    have hprev : NextRowRel w u i j' :=
      ih hij' (fun k h1 h2 ↦ hall k h1 (le_trans h2 hj'j)) (by change j.1 - 1 - i.1 = d; omega)
    have hstep : NextRowStep w u j' j :=
      ⟨hall j' hij' hj'j, hall j hij le_rfl, Or.inl (by change j.1 - 1 + 1 = j.1; omega)⟩
    exact Relation.ReflTransGen.tail hprev hstep

/-- Two positions with the same nonzero `verticalWord` value are related by `NextRowRel`. -/
lemma NextRowRel.of_same_vertical {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (hui : u i = true) (huj : u j = true) (hvert : verticalWord w u i = verticalWord w u j) :
    NextRowRel w u i j :=
  Relation.ReflTransGen.single ⟨hui, huj, Or.inr (Or.inr hvert)⟩

/-- Bounded-step reachability for `NextRowStep w u`, used for computable decidability of
`NextRowRel w u`. -/
def nextRowReachIn {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    ℕ → Fin b → Fin b → Bool
  | 0, i, j => decide (i = j)
  | n + 1, i, j =>
      nextRowReachIn w u n i j ||
        (List.finRange b).any fun k ↦
          nextRowReachIn w u n i k &&
            decide (u k = true ∧ u j = true ∧
              (k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 ∨ verticalWord w u k = verticalWord w u j))

/-- Soundness of `nextRowReachIn`. -/
lemma nextRowReachIn_true_implies {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {n : ℕ} {i j : Fin b} (h : nextRowReachIn w u n i j = true) : NextRowRel w u i j := by
  induction n generalizing j with
  | zero =>
    simp only [nextRowReachIn, decide_eq_true_eq] at h
    subst h; exact NextRowRel.refl w u i
  | succ n ih =>
    simp only [nextRowReachIn, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h1 | ⟨k, hk, hstep⟩
    · exact ih h1
    · exact Relation.ReflTransGen.tail (ih hk) hstep

private lemma nextRowReachIn_mono {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {n m : ℕ} (hnm : n ≤ m) {i j : Fin b} (h : nextRowReachIn w u n i j = true) :
    nextRowReachIn w u m i j = true := by
  induction hnm with
  | refl => exact h
  | step _ ih =>
    simp only [nextRowReachIn, Bool.or_eq_true]
    exact Or.inl ih

/-- Completeness of `nextRowReachIn` in at most $b$ steps. -/
lemma nextRowRel_implies_reachIn {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {i j : Fin b} (h : NextRowRel w u i j) : nextRowReachIn w u b i j = true := by
  let G : SimpleGraph (Fin b) :=
    { Adj := fun x y ↦ x ≠ y ∧ NextRowStep w u x y
      symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, hs.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hreach : G.Reachable i j := by
    induction h with
    | refl => exact SimpleGraph.Reachable.refl i
    | @tail y z _ hyz ih =>
      by_cases heq : y = z
      · subst heq; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨heq, hyz⟩)
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hlen : q.1.length ≤ b := by
    have hnd := q.2.support_nodup
    have hcard : q.1.support.length ≤ Fintype.card (Fin b) := hnd.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  have hwalk_step : ∀ {a c : Fin b} (wk : G.Walk a c) {m : ℕ},
      nextRowReachIn w u m i a = true →
      nextRowReachIn w u (m + wk.length) i c = true := by
    intro a c wk
    induction wk with
    | nil => intro m hm; simpa using hm
    | @cons a₁ a₂ a₃ h12 rest ih =>
      intro m hm
      have hstep : nextRowReachIn w u (m + 1) i a₂ = true := by
        simp only [nextRowReachIn, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
          true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨a₁, hm, h12.2⟩
      have hres := ih hstep
      have heq : m + 1 + rest.length = m + (rest.length + 1) := by omega
      rwa [heq] at hres
  have h0 : nextRowReachIn w u 0 i i = true := by simp [nextRowReachIn]
  have hq := hwalk_step q.1 h0
  rw [Nat.zero_add] at hq
  exact nextRowReachIn_mono hlen hq

/-- Computable decidability of `NextRowRel w u`. -/
instance instDecidableNextRowRel {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    DecidableRel (NextRowRel w u) := fun i j ↦
  decidable_of_iff (nextRowReachIn w u b i j = true)
    ⟨nextRowReachIn_true_implies, nextRowRel_implies_reachIn⟩

/-- The canonical representative (leftmost column index) of the `NextRowRel w u` equivalence class
of column $i$ when $u_i = \mathbf{T}$. -/
def nextRowMinCol {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) : Fin b :=
  (Finset.univ.filter fun j : Fin b ↦ NextRowRel w u i j).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, NextRowRel.refl w u i⟩⟩

/-- Definitional unfolding of `nextRowMinCol`. -/
lemma nextRowMinCol_def {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    nextRowMinCol w u i =
      (Finset.univ.filter fun j : Fin b ↦ NextRowRel w u i j).min'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, NextRowRel.refl w u i⟩⟩ := rfl

/-- `nextRowMinCol w u i` is related to `i`. -/
lemma nextRowMinCol_rel {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    NextRowRel w u i (nextRowMinCol w u i) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- `nextRowMinCol w u i ≤ j` whenever `NextRowRel w u i j`. -/
lemma nextRowMinCol_le {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (h : NextRowRel w u i j) : nextRowMinCol w u i ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- `nextRowMinCol w u i ≤ i`. -/
lemma nextRowMinCol_le_self {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    nextRowMinCol w u i ≤ i :=
  nextRowMinCol_le (NextRowRel.refl w u i)

/-- Two columns have the same `nextRowMinCol` if and only if they are `NextRowRel`-equivalent. -/
lemma nextRowMinCol_eq_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b} :
    nextRowMinCol w u i = nextRowMinCol w u j ↔ NextRowRel w u i j := by
  constructor
  · intro heq
    have h1 := nextRowMinCol_rel w u i
    have h2 := nextRowMinCol_rel w u j
    rw [heq] at h1
    exact h1.trans h2.symm
  · intro hij
    apply le_antisymm
    · exact nextRowMinCol_le (hij.trans (nextRowMinCol_rel w u j))
    · exact nextRowMinCol_le (hij.symm.trans (nextRowMinCol_rel w u i))

/-- `nextRowMinCol` is idempotent. -/
@[simp, grind =] lemma nextRowMinCol_idem {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    nextRowMinCol w u (nextRowMinCol w u i) = nextRowMinCol w u i :=
  nextRowMinCol_eq_iff.mpr (nextRowMinCol_rel w u i).symm

/-- If $r = \mathrm{nextRowMinCol}\,w\,u\,i$ and $u_i = \mathbf{T}$, then $u_r = \mathbf{T}$ and
if $r > 0$ then $u_{r-1} = \mathbf{F}$. -/
lemma nextRowMinCol_is_run_start {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i : Fin b}
    (hui : u i = true) :
    u (nextRowMinCol w u i) = true ∧
      ∀ k : Fin b, k.1 + 1 = (nextRowMinCol w u i).1 → u k = false := by
  let r := nextRowMinCol w u i
  have hrel : NextRowRel w u i r := nextRowMinCol_rel w u i
  have hur : u r = true := by
    by_cases h : i = r
    · exact h ▸ hui
    · exact (hrel.selected_of_ne h).2
  refine ⟨hur, fun k hk ↦ ?_⟩
  by_contra hne
  have huk : u k = true := by cases h : u k <;> simp_all
  have hkr : NextRowRel w u r k := Relation.ReflTransGen.single ⟨hur, huk, Or.inr (Or.inl hk)⟩
  have hle : r ≤ k := nextRowMinCol_le (hrel.trans hkr)
  have : r.1 ≤ k.1 := hle
  omega

/-- The set of distinct component representatives (`nextRowMinCol` values of selected columns) in
the new row $u$. -/
def nextRowReps {b : ℕ} (w : RowWord b) (u : Fin b → Bool) : Finset (Fin b) :=
  (Finset.univ.filter fun i : Fin b ↦ u i = true).image (nextRowMinCol w u)

/-- Membership in `nextRowReps`: $r \in \mathrm{nextRowReps}\,w\,u$ iff $u_r = \mathbf{T}$ and
`nextRowMinCol w u r = r`. -/
lemma mem_nextRowReps_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {r : Fin b} :
    r ∈ nextRowReps w u ↔ u r = true ∧ nextRowMinCol w u r = r := by
  simp only [nextRowReps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hui, rfl⟩
    exact ⟨(nextRowMinCol_is_run_start hui).1, nextRowMinCol_idem w u i⟩
  · rintro ⟨hur, hfix⟩
    exact ⟨r, hur, hfix⟩

/-- `nextRowReps` has cardinality at most $\lceil b / 2 \rceil = \mathrm{maxCompLabel}\,b$. -/
lemma card_nextRowReps_le_maxCompLabel {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    (nextRowReps w u).card ≤ maxCompLabel b := by
  let S := nextRowReps w u
  have hno_adj : ∀ x ∈ S, ∀ y ∈ S, x.1 + 1 ≠ y.1 := by
    intro x hx y hy hxy
    have hx' := mem_nextRowReps_iff.mp hx
    have hy' := mem_nextRowReps_iff.mp hy
    have hstart := (nextRowMinCol_is_run_start (w := w) (u := u) hy'.1).2 x
      (by rw [hy'.2]; exact hxy)
    rw [hx'.1] at hstart
    exact Bool.noConfusion hstart
  have hdisj : Disjoint (S.image fun x : Fin b ↦ x.1) (S.image fun x : Fin b ↦ x.1 + 1) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_image] at hn1 hn2
    obtain ⟨y, hy, rfl⟩ := hn1
    obtain ⟨x, hx, hxy⟩ := hn2
    exact hno_adj x hx y hy hxy
  have hsub :
      (S.image fun x : Fin b ↦ x.1) ∪ (S.image fun x : Fin b ↦ x.1 + 1) ⊆ Finset.range (b + 1) := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hn ⊢
    rcases hn with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega
  have hcard1 : (S.image fun x : Fin b ↦ x.1).card = S.card :=
    Finset.card_image_of_injective S Fin.val_injective
  have hcard2 : (S.image fun x : Fin b ↦ x.1 + 1).card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hle : 2 * S.card ≤ b + 1 := by
    calc 2 * S.card
        = (S.image fun x : Fin b ↦ x.1).card + (S.image fun x : Fin b ↦ x.1 + 1).card := by omega
      _ = ((S.image fun x : Fin b ↦ x.1) ∪ (S.image fun x : Fin b ↦ x.1 + 1)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range (b + 1)).card := Finset.card_le_card hsub
      _ = b + 1 := Finset.card_range (b + 1)
  have hle' : 2 * (nextRowReps w u).card ≤ b + 1 := hle
  rw [maxCompLabel_def]
  omega

/-- The 1-based label assigned to column $i$ in the next row $w'$: $0$ if $u_i = \mathbf{F}$, and
otherwise $1 + |\{r \in \mathrm{nextRowReps}\,w\,u \mid r < \mathrm{nextRowMinCol}\,w\,u\,i\}|$.
-/
def nextRowLabelNat {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) : ℕ :=
  if u i = false then 0
  else ((nextRowReps w u).filter fun r ↦ r < nextRowMinCol w u i).card + 1

/-- Definitional unfolding of `nextRowLabelNat`. -/
lemma nextRowLabelNat_def {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    nextRowLabelNat w u i =
      if u i = false then 0
      else ((nextRowReps w u).filter fun r ↦ r < nextRowMinCol w u i).card + 1 := rfl

/-- Upper bound `nextRowLabelNat w u i ≤ maxCompLabel b`. -/
lemma nextRowLabelNat_le_maxCompLabel {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    nextRowLabelNat w u i ≤ maxCompLabel b := by
  rw [nextRowLabelNat_def]
  split_ifs with h
  · exact Nat.zero_le _
  · have hui : u i = true := by cases hu : u i <;> simp_all
    have hmem : nextRowMinCol w u i ∈ nextRowReps w u :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩, rfl⟩
    have hssub : (nextRowReps w u).filter (fun r ↦ r < nextRowMinCol w u i) ⊂ nextRowReps w u := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have : nextRowMinCol w u i ∈ (nextRowReps w u).filter (fun r ↦ r < nextRowMinCol w u i) := by
        rw [heq]; exact hmem
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have hlt := Finset.card_lt_card hssub
    have hle := card_nextRowReps_le_maxCompLabel w u
    omega

/-- The next row-state word $w' \in \mathrm{RowWord}\,b$ produced by *Vertical connexity* followed
by *Horizontal connexity* and incremental left-to-right component renumbering. -/
def nextRowWord {b : ℕ} (w : RowWord b) (u : Fin b → Bool) : RowWord b :=
  fun i ↦ ⟨nextRowLabelNat w u i, Nat.lt_succ_of_le (nextRowLabelNat_le_maxCompLabel w u i)⟩

/-- Definitional unfolding of `nextRowWord`. -/
lemma nextRowWord_def {b : ℕ} (w : RowWord b) (u : Fin b → Bool) (i : Fin b) :
    (nextRowWord w u i).1 = nextRowLabelNat w u i := rfl

/-- `nextRowWord w u i = 0` iff `u i = false` ($\mathrm{Pos}_0(u) = \mathrm{Pos}_0(w')$). -/
@[grind =] lemma nextRowWord_val_eq_zero_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {i : Fin b} : (nextRowWord w u i).1 = 0 ↔ u i = false := by
  rw [nextRowWord_def, nextRowLabelNat_def]
  split_ifs with h <;> simp [h]

/-- `nextRowWord w u i ≠ 0` iff `u i = true`. -/
@[grind =] lemma nextRowWord_val_ne_zero_iff {b : ℕ} {w : RowWord b} {u : Fin b → Bool}
    {i : Fin b} : (nextRowWord w u i).1 ≠ 0 ↔ u i = true := by
  rw [ne_eq, nextRowWord_val_eq_zero_iff]
  cases u i <;> simp

/-- For selected columns $i, j$ ($u_i = u_j = \mathbf{T}$), `nextRowWord w u i = nextRowWord w u j`
if and only if `NextRowRel w u i j`. -/
lemma nextRowWord_eq_iff_nextRowRel {b : ℕ} {w : RowWord b} {u : Fin b → Bool} {i j : Fin b}
    (hui : u i = true) (huj : u j = true) :
    nextRowWord w u i = nextRowWord w u j ↔ NextRowRel w u i j := by
  rw [Fin.ext_iff, nextRowWord_def, nextRowWord_def, nextRowLabelNat_def, nextRowLabelNat_def,
    ite_eq_right (by simp [hui]), ite_eq_right (by simp [huj]), Nat.add_right_cancel_iff]
  rw [← nextRowMinCol_eq_iff]
  set ri := nextRowMinCol w u i
  set rj := nextRowMinCol w u j
  have hri : ri ∈ nextRowReps w u :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩, rfl⟩
  have hrj : rj ∈ nextRowReps w u :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩, rfl⟩
  constructor
  · intro hcard
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub :
          (nextRowReps w u).filter (· < ri) ⊂ (nextRowReps w u).filter (· < rj) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hr.2 hlt⟩
        · have : ri ∈ (nextRowReps w u).filter (· < rj) := Finset.mem_filter.mpr ⟨hri, hlt⟩
          rw [← heq] at this
          exact lt_irrefl ri (Finset.mem_filter.mp this).2
      exact (ne_of_lt (Finset.card_lt_card hssub)) hcard
    · have hssub :
          (nextRowReps w u).filter (· < rj) ⊂ (nextRowReps w u).filter (· < ri) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hr.2 hgt⟩
        · have : rj ∈ (nextRowReps w u).filter (· < ri) := Finset.mem_filter.mpr ⟨hrj, hgt⟩
          rw [← heq] at this
          exact lt_irrefl rj (Finset.mem_filter.mp this).2
      exact (ne_of_gt (Finset.card_lt_card hssub)) hcard
  · intro heq; rw [heq]

/-- `nextRowWord w u` always satisfies the *Separation* condition. -/
lemma isSeparated_nextRowWord {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    (nextRowWord w u).IsSeparated := by
  intro i j hij hwi hwj
  have hui : u i = true := nextRowWord_val_ne_zero_iff.mp hwi
  have huj : u j = true := nextRowWord_val_ne_zero_iff.mp hwj
  exact (nextRowWord_eq_iff_nextRowRel hui huj).mpr
    (Relation.ReflTransGen.single ⟨hui, huj, Or.inl hij⟩)

/-- `nextRowWord w u` is always canonical ($w' = [w']$). -/
lemma isCanonical_nextRowWord {b : ℕ} (w : RowWord b) (u : Fin b → Bool) :
    (nextRowWord w u).IsCanonical := by
  intro i m hm1 hm2
  have hnz : (nextRowWord w u i).1 ≠ 0 := by omega
  have hui : u i = true := nextRowWord_val_ne_zero_iff.mp hnz
  rw [nextRowWord_def, nextRowLabelNat_def, ite_eq_right (by simp [hui])] at hm2
  set S := (nextRowReps w u).filter fun r ↦ r < nextRowMinCol w u i
  have hmlt : m - 1 < S.card := by omega
  let L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  let r : Fin b := L[m - 1]'(hlen.symm ▸ hmlt)
  have hr_mem : r ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hr_reps : r ∈ nextRowReps w u := (Finset.mem_filter.mp hr_mem).1
  have hr_lt : r < nextRowMinCol w u i := (Finset.mem_filter.mp hr_mem).2
  have hr_lt_i : r < i := lt_of_lt_of_le hr_lt (nextRowMinCol_le_self w u i)
  have ⟨hur, hrfix⟩ := mem_nextRowReps_iff.mp hr_reps
  refine ⟨r, hr_lt_i, ?_⟩
  rw [nextRowWord_def, nextRowLabelNat_def, ite_eq_right (by simp [hur]), hrfix]
  have hfilter_eq : (nextRowReps w u).filter (· < r) = S.filter (· < r) := by
    ext x
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨hx, hxr⟩ ↦ ⟨⟨hx, lt_trans hxr hr_lt⟩, hxr⟩, fun ⟨⟨hx, _⟩, hxr⟩ ↦ ⟨hx, hxr⟩⟩
  rw [hfilter_eq]
  have hsorted : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun a c ha hc hac ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle a c ha hc hac)
        (fun heq ↦ (ne_of_lt hac) ((List.Nodup.getElem_inj_iff hnd).mp heq)))
  have hcard_eq : (S.filter (· < r)).card = m - 1 := by
    have hbij : (S.filter (· < r)).card = (Finset.range (m - 1)).card := by
      refine Finset.card_bij (fun x _ ↦ L.idxOf x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hxL : x ∈ L := (Finset.mem_sort _).mpr hx.1
        have hidx_lt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hxL
        rw [Finset.mem_range]
        by_contra hge
        have hle : m - 1 ≤ L.idxOf x := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hx_eq : x = r := by
            have := List.getElem_idxOf hidx_lt
            rw [← this]
            dsimp only [r]
            congr 1
            exact heq.symm
          exact lt_irrefl r (hx_eq ▸ hx.2)
        · have hr_lt_x : r < x := by
            have := List.pairwise_iff_getElem.mp hsorted (m - 1) (L.idxOf x)
              (hlen.symm ▸ hmlt) hidx_lt hlt
            rwa [List.getElem_idxOf hidx_lt] at this
          exact lt_asymm hx.2 hr_lt_x
      · intro x hx y hy hxy
        have hxL : x ∈ L := (Finset.mem_sort _).mpr (Finset.mem_filter.mp hx).1
        have hyL : y ∈ L := (Finset.mem_sort _).mpr (Finset.mem_filter.mp hy).1
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hxL)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hyL)
        have h3 : L[L.idxOf x]'(List.idxOf_lt_length_of_mem hxL) =
            L[L.idxOf y]'(List.idxOf_lt_length_of_mem hyL) := by simp [hxy]
        rw [h1, h2] at h3
        exact h3
      · intro k hk
        rw [Finset.mem_range] at hk
        have hkL : k < L.length := lt_trans hk (hlen.symm ▸ hmlt)
        let x := L[k]'hkL
        have hxS : x ∈ S := (Finset.mem_sort _).mp (List.getElem_mem hkL)
        have hxr : x < r := List.pairwise_iff_getElem.mp hsorted k (m - 1) hkL (hlen.symm ▸ hmlt) hk
        have hnd : L.Nodup := Finset.sort_nodup _ _
        exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxr⟩, hnd.idxOf_getElem k hkL⟩
    rw [hbij, Finset.card_range]
  rw [hcard_eq]; omega

/-- **Planar non-crossing preservation under one row transition**: if $w$ is non-crossing, then
`nextRowWord w u` is non-crossing. -/
theorem isNoncrossing_nextRowWord {b : ℕ} {w : RowWord b} (hw : w.IsNoncrossing)
    (u : Fin b → Bool) : (nextRowWord w u).IsNoncrossing := by
  intro i k j l hik hkj hjl hwi hwk hwij hwkl
  have hui : u i = true := nextRowWord_val_ne_zero_iff.mp hwi
  have huk : u k = true := nextRowWord_val_ne_zero_iff.mp hwk
  have huj : u j = true := nextRowWord_val_ne_zero_iff.mp (hwij ▸ hwi)
  have hul : u l = true := nextRowWord_val_ne_zero_iff.mp (hwkl ▸ hwk)
  have hrel_ij : NextRowRel w u i j := (nextRowWord_eq_iff_nextRowRel hui huj).mp hwij
  have hrel_kl : NextRowRel w u k l := (nextRowWord_eq_iff_nextRowRel huk hul).mp hwkl
  rw [nextRowWord_eq_iff_nextRowRel hui huk]
  by_contra hnot
  have hdisj : ∀ x y : Fin b, NextRowRel w u i x → NextRowRel w u k y → x ≠ y := by
    intro x y hx hy heq
    subst heq
    exact hnot (hx.trans hy.symm)
  have hdisj_w : ∀ x y : Fin b, NextRowRel w u i x → NextRowRel w u k y →
      u x = true → u y = true → (w x).1 ≠ 0 → w x ≠ w y := by
    intro x y hx hy hux huy hwx hweq
    have hv : verticalWord w u x = verticalWord w u y :=
      (verticalWord_eq_iff hux huy).mpr (Or.inr ⟨hwx, hweq⟩)
    exact hnot ((hx.trans (NextRowRel.of_same_vertical hux huy hv)).trans hy.symm)
  have hstep_jump : ∀ {p q : Fin b}, NextRowStep w u p q → p.1 + 1 < q.1 →
      (w p).1 ≠ 0 ∧ w p = w q := by
    rintro p q ⟨hup, huq, h1 | h2 | h3⟩ hgap
    · omega
    · omega
    · rcases (verticalWord_eq_iff hup huq).mp h3 with rfl | hwp
      · omega
      · exact hwp
  have hno_cross : ∀ {a c d e : Fin b},
      NextRowRel w u i a → NextRowStep w u a c →
      NextRowRel w u k d → NextRowStep w u d e →
      ((a < d ↔ c < d) ↔ (a < e ↔ c < e)) := by
    intro a c d e hia hac hkd hde
    have hic : NextRowRel w u i c := Relation.ReflTransGen.tail hia hac
    have hke : NextRowRel w u k e := Relation.ReflTransGen.tail hkd hde
    have had : a ≠ d := hdisj a d hia hkd
    have hae : a ≠ e := hdisj a e hia hke
    have hcd : c ≠ d := hdisj c d hic hkd
    have hce : c ≠ e := hdisj c e hic hke
    have hcross : ∀ {p₁ q₁ p₂ q₂ : Fin b},
        NextRowRel w u i p₁ → NextRowStep w u p₁ q₁ →
        NextRowRel w u k p₂ → NextRowStep w u p₂ q₂ →
        p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → False := by
      intro p₁ q₁ p₂ q₂ hp₁ hstep₁ hp₂ hstep₂ h1 h2 h3
      have hgap₁ : p₁.1 + 1 < q₁.1 := by
        have : p₁.1 < p₂.1 := h1; have : p₂.1 < q₁.1 := h2; omega
      have hgap₂ : p₂.1 + 1 < q₂.1 := by
        have : p₂.1 < q₁.1 := h2; have : q₁.1 < q₂.1 := h3; omega
      obtain ⟨hwp₁, hweq₁⟩ := hstep_jump hstep₁ hgap₁
      obtain ⟨hwp₂, hweq₂⟩ := hstep_jump hstep₂ hgap₂
      have hsame := hw p₁ p₂ q₁ q₂ h1 h2 h3 hwp₁ hwp₂ hweq₁ hweq₂
      exact hdisj_w p₁ p₂ hp₁ hp₂ hstep₁.1 hstep₂.1 hwp₁ hsame
    have hcross_symm : ∀ {p₁ q₁ p₂ q₂ : Fin b},
        NextRowRel w u i p₁ → NextRowStep w u p₁ q₁ →
        NextRowRel w u k p₂ → NextRowStep w u p₂ q₂ →
        p₂ < p₁ → p₁ < q₂ → q₂ < q₁ → False := by
      intro p₁ q₁ p₂ q₂ hp₁ hstep₁ hp₂ hstep₂ h1 h2 h3
      have hgap₁ : p₁.1 + 1 < q₁.1 := by
        have : p₁.1 < q₂.1 := h2; have : q₂.1 < q₁.1 := h3; omega
      have hgap₂ : p₂.1 + 1 < q₂.1 := by
        have : p₂.1 < p₁.1 := h1; have : p₁.1 < q₂.1 := h2; omega
      obtain ⟨hwp₁, hweq₁⟩ := hstep_jump hstep₁ hgap₁
      obtain ⟨hwp₂, hweq₂⟩ := hstep_jump hstep₂ hgap₂
      have hsame := hw p₂ p₁ q₂ q₁ h1 h2 h3 hwp₂ hwp₁ hweq₂ hweq₁
      exact hdisj_w p₁ p₂ hp₁ hp₂ hstep₁.1 hstep₂.1 hwp₁ hsame.symm
    -- Symmetry helper: it suffices to refute `(a < d ↔ c < d) ∧ ¬ (a < e ↔ c < e)` for any
    -- edges `(a, c)` in `A` and `(d, e)` in `B` (applying symmetrically to `d ↔ e`!).
    have hrefute : ∀ {a c d e : Fin b},
        NextRowRel w u i a → NextRowStep w u a c →
        NextRowRel w u k d → NextRowStep w u d e →
        a < e → e < c → (a < d ↔ c < d) → False := by
      intro a c d e hia hac hkd hde hae' hec' hsame
      have hic' : NextRowRel w u i c := Relation.ReflTransGen.tail hia hac
      have hke' : NextRowRel w u k e := Relation.ReflTransGen.tail hkd hde
      have had' : a ≠ d := hdisj a d hia hkd
      have hcd' : c ≠ d := hdisj c d hic' hkd
      by_cases h1 : a < d
      · have h2 : c < d := hsame.mp h1
        exact hcross hia hac hke' hde.symm hae' hec' h2
      · have hda : d < a := lt_of_le_of_ne (not_lt.mp h1) had'.symm
        exact hcross_symm hia hac hkd hde hda hae' hec'
    constructor
    · intro h12
      by_contra hne34
      by_cases h3 : a < e
      · have h4 : ¬ c < e := fun h4 ↦ hne34 (iff_of_true h3 h4)
        exact hrefute hia hac hkd hde h3 (lt_of_le_of_ne (not_lt.mp h4) hce.symm) h12
      · have h4 : c < e := by_contra fun h4 ↦ hne34 (iff_of_false h3 h4)
        exact hrefute hic hac.symm hkd hde h4 (lt_of_le_of_ne (not_lt.mp h3) hae.symm) h12.symm
    · intro h34
      by_contra hne12
      by_cases h1 : a < d
      · have h2 : ¬ c < d := fun h2 ↦ hne12 (iff_of_true h1 h2)
        exact hrefute hia hac hke hde.symm h1 (lt_of_le_of_ne (not_lt.mp h2) hcd.symm) h34
      · have h2 : c < d := by_contra fun h2 ↦ hne12 (iff_of_false h1 h2)
        exact hrefute hic hac.symm hke hde.symm h2 (lt_of_le_of_ne (not_lt.mp h1) had.symm) h34.symm
  have hstep_kl : ∀ {a c : Fin b}, NextRowRel w u i a → NextRowStep w u a c →
      ((a < k ↔ c < k) ↔ (a < l ↔ c < l)) := by
    intro a c hia hac
    have hind : ∀ {y : Fin b}, NextRowRel w u k y → ((a < k ↔ c < k) ↔ (a < y ↔ c < y)) := by
      intro y hky
      induction hky with
      | refl => exact Iff.rfl
      | @tail d e hkd hde ih => exact ih.trans (hno_cross hia hac hkd hde)
    exact hind hrel_kl
  have hwalk_ij : ∀ {x : Fin b}, NextRowRel w u i x → ((i < k ↔ x < k) ↔ (i < l ↔ x < l)) := by
    intro x hix
    induction hix with
    | refl => simp
    | @tail a c hia hac ih =>
      have hstep := hstep_kl hia hac
      tauto
  have hfinal := hwalk_ij hrel_ij
  have hil : i < l := lt_trans (lt_trans hik hkj) hjl
  have hjk : ¬ j < k := not_lt_of_ge (le_of_lt hkj)
  simp only [hik, hjk, hil, hjl, iff_false, iff_true, not_true_eq_false] at hfinal

/-- The complete *Adjacency* and word transition step preserves `IsValidStateTuple` whenever
$w$ is non-crossing and $u \in \Sigma_b$ ($|u|_1 > 0$). -/
lemma isValidStateTuple_nextRowWord {b : ℕ} {w : RowWord b} (hw : w.IsNoncrossing)
    (l r : Bool) {u : Fin b → Bool} (hu : 0 < rowWeight u) :
    IsValidStateTuple (nextRowWord w u)
      (if h : 0 < b then l || u ⟨0, h⟩ else l)
      (if h : 0 < b then r || u ⟨b - 1, Nat.sub_lt h Nat.one_pos⟩ else r) := by
  refine ⟨fun hzero ↦ ?_, fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_,
    isSeparated_nextRowWord w u, isNoncrossing_nextRowWord hw u⟩
  · exfalso
    obtain ⟨i, hui⟩ := rowWeight_pos_iff.mp hu
    have hne : (nextRowWord w u i).1 ≠ 0 := nextRowWord_val_ne_zero_iff.mpr hui
    have hz : (nextRowWord w u i).1 = 0 := by rw [hzero]; rfl
    exact hne hz
  · have hu0 : u ⟨0, h0⟩ = true := nextRowWord_val_ne_zero_iff.mp h1
    simp [h0, hu0]
  · have hub : u ⟨b - 1, Nat.sub_lt h0 Nat.one_pos⟩ = true := nextRowWord_val_ne_zero_iff.mp h1
    simp [h0, hub]

/-- Marin's partial transition function $\delta_b : Q_b \times \Sigma_b \rightharpoonup Q_b$,
modeled canonically as `AutomatonState b → PolyominoRow b → Option (AutomatonState b)`. -/
def transitionPartial {b : ℕ} (q : AutomatonState b) (u : PolyominoRow b) :
    Option (AutomatonState b) :=
  if CanTransition q.word u.1 then
    some
      { word := nextRowWord q.word u.1
        touchedLeft := if h : 0 < b then q.touchedLeft || u.1 ⟨0, h⟩ else q.touchedLeft
        touchedRight :=
          if h : 0 < b then q.touchedRight || u.1 ⟨b - 1, Nat.sub_lt h Nat.one_pos⟩
          else q.touchedRight
        valid := isValidStateTuple_nextRowWord q.valid.2.2.2.2 q.touchedLeft q.touchedRight u.2
        canonical := isCanonical_nextRowWord q.word u.1 }
  else none

/-- Definitional unfolding of `transitionPartial`. -/
lemma transitionPartial_def {b : ℕ} (q : AutomatonState b) (u : PolyominoRow b) :
    transitionPartial q u =
      if CanTransition q.word u.1 then
        some
          { word := nextRowWord q.word u.1
            touchedLeft := if h : 0 < b then q.touchedLeft || u.1 ⟨0, h⟩ else q.touchedLeft
            touchedRight :=
              if h : 0 < b then q.touchedRight || u.1 ⟨b - 1, Nat.sub_lt h Nat.one_pos⟩
              else q.touchedRight
            valid := isValidStateTuple_nextRowWord q.valid.2.2.2.2 q.touchedLeft q.touchedRight u.2
            canonical := isCanonical_nextRowWord q.word u.1 }
      else none := rfl

/-- `transitionPartial q u` is `some _` if and only if `CanTransition q.word u.1`. -/
@[simp, grind =] lemma transitionPartial_isSome_iff {b : ℕ} {q : AutomatonState b}
    {u : PolyominoRow b} :
    (transitionPartial q u).isSome ↔ CanTransition q.word u.1 := by
  rw [transitionPartial_def]
  by_cases h : CanTransition q.word u.1
  · rw [ite_eq_left h]; exact iff_of_true rfl h
  · rw [ite_eq_right h]; exact iff_of_false (by simp) h

/-- `transitionPartial q u = none` if and only if `¬ CanTransition q.word u.1`. -/
@[simp, grind =] lemma transitionPartial_eq_none_iff {b : ℕ} {q : AutomatonState b}
    {u : PolyominoRow b} :
    transitionPartial q u = none ↔ ¬ CanTransition q.word u.1 := by
  rw [transitionPartial_def]
  by_cases h : CanTransition q.word u.1
  · rw [ite_eq_left h]; exact iff_of_false (by simp) (not_not.mpr h)
  · rw [ite_eq_right h]; exact iff_of_true rfl h

/-- Totalized transition step on `Option (AutomatonState b)` with `none` as the dead sink state
representing an undefined transition of $\delta_b$. -/
def automatonStep {b : ℕ} (s : Option (AutomatonState b)) (u : PolyominoRow b) :
    Option (AutomatonState b) :=
  s.bind fun q ↦ transitionPartial q u

/-- Definitional unfolding of `automatonStep`. -/
lemma automatonStep_def {b : ℕ} (s : Option (AutomatonState b)) (u : PolyominoRow b) :
    automatonStep s u = s.bind fun q ↦ transitionPartial q u := rfl

@[simp, grind =] lemma automatonStep_none {b : ℕ} (u : PolyominoRow b) :
    automatonStep (none : Option (AutomatonState b)) u = none := rfl

@[simp, grind =] lemma automatonStep_some {b : ℕ} (q : AutomatonState b) (u : PolyominoRow b) :
    automatonStep (some q) u = transitionPartial q u := rfl

/-- Marin's deterministic finite automaton
$\mathcal{A}_b = (\Sigma_b, Q_b, q_{0,b}, F_b, \delta_b)$, represented as a Mathlib `DFA` over
alphabet `PolyominoRow b` ($\Sigma_b$) with state type `Option (AutomatonState b)`. -/
def polyominoDFA (b : ℕ) : DFA (PolyominoRow b) (Option (AutomatonState b)) where
  step := automatonStep
  start := some (AutomatonState.initial b)
  accept := { s | ∃ q : AutomatonState b, s = some q ∧ q.IsAccepting }

/-- Definitional unfolding of `polyominoDFA`. -/
lemma polyominoDFA_def (b : ℕ) :
    polyominoDFA b =
      { step := automatonStep
        start := some (AutomatonState.initial b)
        accept := { s | ∃ q : AutomatonState b, s = some q ∧ q.IsAccepting } } := rfl

@[simp, grind =] lemma polyominoDFA_start (b : ℕ) :
    (polyominoDFA b).start = some (AutomatonState.initial b) := rfl

@[simp, grind =] lemma polyominoDFA_step {b : ℕ} (s : Option (AutomatonState b))
    (u : PolyominoRow b) :
    (polyominoDFA b).step s u = automatonStep s u := rfl

/-- Once `polyominoDFA b` reaches the dead state `none`, it stays in `none`. -/
@[simp, grind =] lemma polyominoDFA_evalFrom_none {b : ℕ} (rows : List (PolyominoRow b)) :
    (polyominoDFA b).evalFrom none rows = none := by
  induction rows with
  | nil => rfl
  | cons u rest ih => simpa [DFA.evalFrom_cons] using ih

/-- Acceptance characterization of `polyominoDFA b`: a stack of rows is recognized by
$\mathcal{A}_b$ iff evaluating from $q_{0,b}$ yields `some q` with $q \in F_b$. -/
lemma mem_accepts_polyominoDFA_iff {b : ℕ} {rows : List (PolyominoRow b)} :
    rows ∈ (polyominoDFA b).accepts ↔
      ∃ q : AutomatonState b, (polyominoDFA b).eval rows = some q ∧ q.IsAccepting := Iff.rfl

/-- The empty stack is not accepted by $\mathcal{A}_b$. -/
@[simp] lemma nil_notMem_accepts_polyominoDFA (b : ℕ) :
    ([] : List (PolyominoRow b)) ∉ (polyominoDFA b).accepts := by
  rw [mem_accepts_polyominoDFA_iff]
  rintro ⟨q, hq, hacc⟩
  simp only [DFA.eval_nil, polyominoDFA_start, Option.some.injEq] at hq
  subst hq
  exact AutomatonState.not_isAccepting_initial b hacc

/-- The subtype of stacks of length $h$ recognized by $\mathcal{A}_b$. -/
abbrev AcceptedStack (b h : ℕ) : Type :=
  { rows : List (PolyominoRow b) // rows.length = h ∧ rows ∈ (polyominoDFA b).accepts }

/-- Boolean acceptance evaluator for `polyominoDFA b`. -/
def isAcceptedBool (b : ℕ) (rows : List (PolyominoRow b)) : Bool :=
  match (polyominoDFA b).eval rows with
  | none => false
  | some q => decide q.IsAccepting

/-- `isAcceptedBool b rows = true` iff `rows ∈ (polyominoDFA b).accepts`. -/
lemma isAcceptedBool_eq_true_iff (b : ℕ) (rows : List (PolyominoRow b)) :
    isAcceptedBool b rows = true ↔ rows ∈ (polyominoDFA b).accepts := by
  rw [isAcceptedBool, mem_accepts_polyominoDFA_iff]
  cases (polyominoDFA b).eval rows <;> simp

/-- Computable decidability of acceptance in `polyominoDFA b`. -/
instance instDecidableMemAcceptsPolyominoDFA (b : ℕ) (rows : List (PolyominoRow b)) :
    Decidable (rows ∈ (polyominoDFA b).accepts) :=
  decidable_of_iff (isAcceptedBool b rows = true) (isAcceptedBool_eq_true_iff b rows)

end TransitionConstruction

/-! ### Benchmark Verification: Example 1 and Figure 1 -/

section Examples

/-- Construct a `RowWord b` from a bounded function `Fin b → ℕ`. -/
def mkRowWord {b : ℕ} (f : Fin b → ℕ) (hf : ∀ i, f i < maxCompLabel b + 1) : RowWord b :=
  fun i ↦ ⟨f i, hf i⟩

/-- Marin's Example 1 (Section 2, lines 246–256): for $b = 11$,
$w = 10203020104$ and $u = 10111011101$, the *Vertical connexity* intermediate word is
$x = 10253026104$ and the *Horizontal connexity* output word is $w' = 10111011102$. -/
theorem example1_vertical_and_nextRowWord :
    let w : RowWord 11 :=
      mkRowWord ![1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 4] (by decide)
    let u : Fin 11 → Bool :=
      ![true, false, true, true, true, false, true, true, true, false, true]
    (∀ i : Fin 11, verticalWord w u i = (![1, 0, 2, 5, 3, 0, 2, 6, 1, 0, 4] : Fin 11 → ℕ) i) ∧
    (∀ i : Fin 11,
      (nextRowWord w u i).1 = (![1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 2] : Fin 11 → ℕ) i) := by
  decide

/-- The $5 \times 9$ stack from Marin's Figure 1 (`\label{Ex_A5}`, lines 266–337), read from top
to bottom: `01111`, `00001`, `10101`, `10101`, `11101`, `01001`, `11111`, `10101`, `11101`. -/
def figure1Stack : List (PolyominoRow 5) :=
  [ ⟨![false, true, true, true, true], by decide⟩,
    ⟨![false, false, false, false, true], by decide⟩,
    ⟨![true, false, true, false, true], by decide⟩,
    ⟨![true, false, true, false, true], by decide⟩,
    ⟨![true, true, true, false, true], by decide⟩,
    ⟨![false, true, false, false, true], by decide⟩,
    ⟨![true, true, true, true, true], by decide⟩,
    ⟨![true, false, true, false, true], by decide⟩,
    ⟨![true, true, true, false, true], by decide⟩ ]

/-- Marin's Figure 1 stack has length $9$ and is accepted by $\mathcal{A}_5$, ending in state
$(11101, \mathbf{T}, \mathbf{T})$. -/
theorem figure1_accepted :
    figure1Stack.length = 9 ∧
      figure1Stack ∈ (polyominoDFA 5).accepts ∧
      ∃ q : AutomatonState 5,
        (polyominoDFA 5).eval figure1Stack = some q ∧
        (∀ i : Fin 5, (q.word i).1 = (![1, 1, 1, 0, 1] : Fin 5 → ℕ) i) ∧
        q.touchedLeft = true ∧ q.touchedRight = true := by
  have hacc : figure1Stack ∈ (polyominoDFA 5).accepts := by decide
  refine ⟨rfl, hacc, ?_⟩
  have hchk :
      (match (polyominoDFA 5).eval figure1Stack with
        | none => false
        | some q =>
            decide (∀ i : Fin 5, (q.word i).1 = (![1, 1, 1, 0, 1] : Fin 5 → ℕ) i) &&
              q.touchedLeft && q.touchedRight) = true := by
    decide
  cases h : (polyominoDFA 5).eval figure1Stack with
  | none => simp [h] at hchk
  | some q =>
    rw [h] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨q, rfl, hchk.1.1, hchk.1.2, hchk.2⟩

/-- Full 10-state trace verification for Marin's Figure 1(c) (`\label{Ex_A5}`, lines 322–331):
reading `figure1Stack` from top to bottom visits, in order,
`(00000, F, F)`, `(01111, F, T)`, `(00001, F, T)`, `(10203, T, T)`, `(10203, T, T)`,
`(11102, T, T)`, `(01002, T, T)`, `(11111, T, T)`, `(10101, T, T)`, and `(11101, T, T)`. -/
theorem figure1_trace :
    List.map
      (fun k ↦
        ((polyominoDFA 5).eval (figure1Stack.take k)).map fun q ↦
          (List.ofFn (fun i : Fin 5 ↦ (q.word i).1), q.touchedLeft, q.touchedRight))
      (List.range 10) =
    [ some ([0, 0, 0, 0, 0], false, false),
      some ([0, 1, 1, 1, 1], false, true),
      some ([0, 0, 0, 0, 1], false, true),
      some ([1, 0, 2, 0, 3], true, true),
      some ([1, 0, 2, 0, 3], true, true),
      some ([1, 1, 1, 0, 2], true, true),
      some ([0, 1, 0, 0, 2], true, true),
      some ([1, 1, 1, 1, 1], true, true),
      some ([1, 0, 1, 0, 1], true, true),
      some ([1, 1, 1, 0, 1], true, true) ] := by
  decide

end Examples

end Papers.arxiv_2406_16413
