module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Greedy on Permutation Initial Trees

This module formalizes Section 4 (`sec:GRpermu`) and the first main theorem of Akash Pareek,
*"Greedy BST on Permutation Initial Tree"* (`arXiv:2407.03666`).

## Main results

- `greedy_no_touch_initial_tree` / `greedy_no_touch_permInitialTree` (`lem:notouchinitial`,
  `main.tex:964–971`): when `I_p = ℳ(S)`, no point of `I_p` forms an arborally unsatisfied
  rectangle with `(S i, i + 1)` at any time step `i`.
- `greedyTouchedAt_mirror_eq_flat` & `greedyCost_mirror_eq_flat` (`lem:samecost`,
  `main.tex:1012–1031`): `Greedy` touches the exact same set of keys at every step on `I_p = ℳ(S)`
  and on the flat initial tree `I_f`, hence `Greedy_{I_p}(S) = Greedy_{I_f}(S)`.
- `exists_nonFlat_permInitialTree_same_cost` (`lem:informalsamecost`, `main.tex:688–690, 731–733`):
  for every permutation search sequence `S` of length `n ≥ 2`, there exists a non-flat permutation
  initial tree `I_p ≠ I_f` with `Greedy_{I_p}(S) = Greedy_{I_f}(S)`.
- `greedyCost_of_seq_eq_mirror_initialTree` (`cor:samecost`, `main.tex:1035–1037`): symmetric
  formulation starting from a permutation initial tree `I_p` and setting `S = ℳ(I_p)`.
- `greedyCost_mirror_eq_opt_of_flat_eq_opt` (`cor:samecost1`, `main.tex:1040–1042`): for any
  search sequence `S`, if `OPT(S) = Greedy_{I_f}(S)` then `Greedy_{ℳ(S)}(S) = OPT(S)`.
-/

public section

namespace Papers.arxiv_2407_03666

section GeneralSequence

variable {α : Type*} [LinearOrder α]

/-- **Lemma 2 (`lem:notouchinitial`, `main.tex:964–971`), general sequence form**: for any search
sequence `S : Fin m → α` and mirrored initial point set `I = ℳ(S)`, every point `z ∈ I` forms an
arborally satisfied rectangle with the search point `(S i, i + 1)` in the `Greedy` state right
before time `i + 1`. -/
public theorem greedy_no_touch_initial_tree {m : ℕ} (S : Fin m → α) (i : Fin m)
    {z : GridPoint α} (hz : z ∈ mirrorSet (seqPoints S)) :
    RectSatisfied (greedyStateAux (mirrorSet (seqPoints S)) S i.val (Nat.le_of_lt i.isLt))
      ⟨S i, (i.val : ℤ) + 1⟩ z := by
  let I := mirrorSet (seqPoints S)
  let X := greedyStateAux I S i.val (Nat.le_of_lt i.isLt)
  rcases mem_seqPoints.mp (mem_mirrorSet.mp hz) with ⟨j, hj⟩
  have hz_eq : z = ⟨S j, -((j.val : ℤ) + 1)⟩ :=
    GridPoint.ext (congrArg GridPoint.key hj).symm (by
      have h := congrArg GridPoint.time hj; simp only [mirrorPoint_time] at h; dsimp only; omega)
  subst hz_eq
  by_cases hkey : S i = S j
  · exact Or.inl hkey
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · -- Case 1: `i < j`, so `z` lies below `z_i = (S i, -(i + 1))` in `I`, and `z_i` satisfies
    -- `□_{(S i, i + 1), z}` (Figure 5 in `main.tex:968`).
    have hzi_I : (⟨S i, -((i.val : ℤ) + 1)⟩ : GridPoint α) ∈ I := by
      rw [mem_mirrorSet, mem_seqPoints]
      exact ⟨i, by simp⟩
    have hzi_X : (⟨S i, -((i.val : ℤ) + 1)⟩ : GridPoint α) ∈ X :=
      greedyStateAux_subset (Nat.zero_le i.val) (Nat.le_of_lt i.isLt) (by simpa using hzi_I)
    refine Or.inr (Or.inr ⟨⟨S i, -((i.val : ℤ) + 1)⟩, hzi_X, ?_, ?_, ?_⟩)
    · intro heq
      have ht : -((i.val : ℤ) + 1) = (i.val : ℤ) + 1 := congrArg GridPoint.time heq
      omega
    · intro heq
      exact hkey (congrArg GridPoint.key heq)
    · refine ⟨min_le_left _ _, le_max_left _ _, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
  · exact absurd (congrArg S (Fin.ext hij)) hkey
  · -- Case 2: `j < i`, so `z` lies above `z_i` in `I`; its search point `(S j, j + 1)` was
    -- already searched before time `i + 1` and satisfies `□_{(S i, i + 1), z}` (`main.tex:970`).
    have hpj_X : (⟨S j, (j.val : ℤ) + 1⟩ : GridPoint α) ∈ X :=
      search_mem_greedyStateAux I S (Nat.le_of_lt i.isLt) hji
    refine Or.inr (Or.inr ⟨⟨S j, (j.val : ℤ) + 1⟩, hpj_X, ?_, ?_, ?_⟩)
    · intro heq
      have ht : (j.val : ℤ) + 1 = (i.val : ℤ) + 1 := congrArg GridPoint.time heq
      omega
    · intro heq
      have ht : (j.val : ℤ) + 1 = -((j.val : ℤ) + 1) := congrArg GridPoint.time heq
      omega
    · refine ⟨min_le_right _ _, le_max_right _ _, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega

/-- Helper: every point of `greedyStateAux emptyInit S k hk` has time `≥ 1`. -/
private theorem one_le_time_of_mem_greedyStateAux_empty {m : ℕ} (S : Fin m → α) {k : ℕ}
    (hk : k ≤ m) {p : GridPoint α} (hp : p ∈ greedyStateAux emptyInit S k hk) :
    1 ≤ p.time := by
  induction k with
  | zero => simp at hp
  | succ k ih =>
    rcases mem_greedyStateAux_succ_iff.mp hp with rfl | hprev | ⟨ht, _⟩
    · dsimp only; omega
    · exact ih (Nat.le_of_succ_le hk) hprev
    · omega

/-- Inductive step-by-step correspondence (`lem:samecost`, `main.tex:1018–1031`): the `Greedy`
point set on `ℳ(S)` after `k` steps equals `ℳ(S)` union the `Greedy` point set on `emptyInit`. -/
public theorem greedyStateAux_mirror_eq {m : ℕ} (S : Fin m → α) (k : ℕ) (hk : k ≤ m) :
    greedyStateAux (mirrorSet (seqPoints S)) S k hk =
      mirrorSet (seqPoints S) ∪ greedyStateAux emptyInit S k hk := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have htouch :
        greedyTouchedAt (mirrorSet (seqPoints S)) S ⟨k, hk⟩ =
          greedyTouchedAt emptyInit S ⟨k, hk⟩ := by
      ext x
      simp only [mem_greedyTouchedAt]
      constructor
      · rintro ⟨hne, z, hzXp, rfl, hlt, hunsat⟩
        have hzX₀ : z ∈ greedyStateAux emptyInit S k (Nat.le_of_succ_le hk) := by
          rw [hprev] at hzXp
          rcases Finset.mem_union.mp hzXp with hzI | hz0
          · exact absurd (greedy_no_touch_initial_tree S ⟨k, hk⟩ hzI) hunsat
          · exact hz0
        refine ⟨hne, z, hzX₀, rfl, hlt, fun hsat => hunsat (hsat.mono ?_)⟩
        rw [hprev]
        exact Finset.subset_union_right
      · rintro ⟨hne, z, hzX₀, rfl, hlt, hunsat⟩
        have hzXp : z ∈ greedyStateAux (mirrorSet (seqPoints S)) S k (Nat.le_of_succ_le hk) := by
          rw [hprev]
          exact Finset.mem_union_right _ hzX₀
        refine ⟨hne, z, hzXp, rfl, hlt, fun hsat => hunsat ?_⟩
        rcases hsat with h1 | h2 | ⟨r, hrXp, hrne1, hrne2, hrin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rw [hprev] at hrXp
          rcases Finset.mem_union.mp hrXp with hrI | hr0
          · have hrt := neg_time_of_mem_mirror_seqPoints hrI
            have hz1 := one_le_time_of_mem_greedyStateAux_empty S (Nat.le_of_succ_le hk) hzX₀
            have hmin := hrin.2.2.1
            dsimp only at hmin
            omega
          · exact Or.inr (Or.inr ⟨r, hr0, hrne1, hrne2, hrin⟩)
    ext p
    simp only [mem_greedyStateAux_succ_iff, Finset.mem_union, htouch, hprev]
    tauto

/-- Condition (a) of Theorem 3 (`lem:samecost`, `main.tex:1020`): at every time step `i`, `Greedy`
touches the exact same set of keys on `ℳ(S)` and on `emptyInit`. -/
public theorem greedyTouchedAt_mirror_eq_empty {m : ℕ} (S : Fin m → α) (i : Fin m) :
    greedyTouchedAt (mirrorSet (seqPoints S)) S i = greedyTouchedAt emptyInit S i := by
  have h1 := greedyStateAux_mirror_eq S (i.val + 1) i.isLt
  have hI0 : ∀ p ∈ mirrorSet (seqPoints S), p.time ≤ 0 := fun p hp => by
    have := neg_time_of_mem_mirror_seqPoints hp; omega
  have hE0 : ∀ p ∈ (emptyInit (α := α)), p.time ≤ 0 := fun p hp => absurd hp (notMem_emptyInit p)
  ext x
  by_cases hxs : x = S i
  · subst hxs
    simp [self_notMem_greedyTouchedAt]
  · have hmem : (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
        greedyStateAux (mirrorSet (seqPoints S)) S (i.val + 1) i.isLt ↔
        (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∈ mirrorSet (seqPoints S) ∪
          greedyStateAux emptyInit S (i.val + 1) i.isLt := by rw [h1]
    have hnotI : (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∉ mirrorSet (seqPoints S) := by
      intro h; have ht := neg_time_of_mem_mirror_seqPoints h; dsimp only at ht; omega
    have hnotPrev : ∀ I : Finset (GridPoint α), (∀ p ∈ I, p.time ≤ 0) →
        (⟨x, (i.val : ℤ) + 1⟩ : GridPoint α) ∉ greedyStateAux I S i.val (Nat.le_of_lt i.isLt) := by
      intro I hI h
      have ht := time_le_of_mem_greedyStateAux hI S (Nat.le_of_lt i.isLt) h
      dsimp only at ht
      omega
    simp only [Finset.mem_union, hnotI, false_or, mem_greedyStateAux_succ_iff, GridPoint.mk.injEq,
      hxs, false_and, false_or, hnotPrev _ hI0, hnotPrev _ hE0, true_and] at hmem
    exact hmem

/-- Condition (a) of Theorem 3 (`lem:samecost`, `main.tex:1020`) against the flat initial tree
`I_f = flatInit keys`: at every step `i`, `Greedy` touches the exact same set of keys on `ℳ(S)`
and on `I_f`. -/
public theorem greedyTouchedAt_mirror_eq_flat (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) (i : Fin m) :
    greedyTouchedAt (mirrorSet (seqPoints S)) S i = greedyTouchedAt (flatInit keys) S i := by
  rw [greedyTouchedAt_mirror_eq_empty, greedyTouchedAt_flatInit_eq_emptyInit keys S hS]

/-- General sequence form of Theorem 3 (`lem:samecost`, `main.tex:1012–1031`):
`Greedy_{ℳ(S)}(S) = Greedy_{I_f}(S)`. -/
public theorem greedyCost_mirror_eq_flat_seq (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) :
    greedyCost (mirrorSet (seqPoints S)) S = greedyCost (flatInit keys) S :=
  greedyCost_congr (greedyTouchedAt_mirror_eq_flat keys S hS)

/-- General sequence form of Corollary 2 (`cor:samecost1`, `main.tex:1040–1042`): for any search
sequence `S`, if `opt = Greedy_{I_f}(S)`, then `Greedy_{ℳ(S)}(S) = opt`. -/
public theorem greedyCost_mirror_eq_of_flat_eq (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) {opt : ℕ} (hopt : opt = greedyCost (flatInit keys) S) :
    greedyCost (mirrorSet (seqPoints S)) S = opt := by
  rw [greedyCost_mirror_eq_flat_seq keys S hS, hopt]

/-- **Corollary 2 (`cor:samecost1`, `main.tex:1040–1042`)**: for any search sequence `S`, if
`OPT(S) = Greedy_{I_f}(S)` (where `OPT(S)` is `optArboralCost (seqPoints S)`), then
`Greedy_{ℳ(S)}(S) = OPT(S)`. -/
public theorem greedyCost_mirror_eq_opt_of_flat_eq_opt (keys : Finset α) {m : ℕ} (S : Fin m → α)
    (hS : ∀ i, S i ∈ keys) (hopt : optArboralCost (seqPoints S) = greedyCost (flatInit keys) S) :
    greedyCost (mirrorSet (seqPoints S)) S = optArboralCost (seqPoints S) :=
  greedyCost_mirror_eq_of_flat_eq keys S hS hopt

end GeneralSequence

section PermutationResults

/-- **Lemma 2 (`lem:notouchinitial`, `main.tex:964–971`)**: for a permutation search sequence
`S : Equiv.Perm (Fin n)` and permutation initial tree `I_p = ℳ(S)`, no point of `I_p` forms an
arborally unsatisfied rectangle with `(S i, i + 1)` at any time `i`. -/
public theorem greedy_no_touch_permInitialTree {n : ℕ} (S : Equiv.Perm (Fin n)) (i : Fin n)
    {z : GridPoint (Fin n)} (hz : z ∈ permInitialTree S) :
    RectSatisfied (greedyStateAux (permInitialTree S) (fun j => S j) i.val (Nat.le_of_lt i.isLt))
      ⟨S i, (i.val : ℤ) + 1⟩ z := by
  rw [permInitialTree_eq_mirror] at hz ⊢
  exact greedy_no_touch_initial_tree (fun j => S j) i hz

/-- **Theorem 3 (`lem:samecost`, `main.tex:1012–1031`)**: for any permutation search sequence
`S : Equiv.Perm (Fin n)` and permutation initial tree `I_p = ℳ(S)`,
`Greedy_{I_p}(S) = Greedy_{I_f}(S)`. -/
public theorem greedyCost_mirror_eq_flat {n : ℕ} (S : Equiv.Perm (Fin n)) :
    greedyCost (permInitialTree S) (fun i => S i) =
      greedyCost (flatInit Finset.univ) (fun i => S i) := by
  rw [permInitialTree_eq_mirror]
  exact greedyCost_mirror_eq_flat_seq Finset.univ (fun i => S i) (fun _ => Finset.mem_univ _)

/-- **Theorem 1 (`lem:informalsamecost`, `main.tex:731–733`)**: for every permutation search
sequence `S`, there exists a permutation initial tree `I_p` such that
`Greedy_{I_p}(S) = Greedy_{I_f}(S)`. -/
public theorem exists_permInitialTree_same_cost {n : ℕ} (S : Equiv.Perm (Fin n)) :
    ∃ I_p : Finset (GridPoint (Fin n)),
      IsPermutationInitialTree I_p ∧
      greedyCost I_p (fun i => S i) = greedyCost (flatInit Finset.univ) (fun i => S i) :=
  ⟨permInitialTree S, isPermutationInitialTree_permInitialTree S, greedyCost_mirror_eq_flat S⟩

/-- **Affirmative answer to Question (`main.tex:688–690, 961`) & Theorem 1 (`lem:informalsamecost`,
`main.tex:731–735`)**: for every permutation search sequence `S` of length `n ≥ 2`, there exists a
non-flat permutation initial tree `I_p ≠ I_f` with `Greedy_{I_p}(S) = Greedy_{I_f}(S)`. -/
public theorem exists_nonFlat_permInitialTree_same_cost {n : ℕ} (hn : 2 ≤ n)
    (S : Equiv.Perm (Fin n)) :
    ∃ I_p : Finset (GridPoint (Fin n)),
      IsPermutationInitialTree I_p ∧
      I_p ≠ flatInit Finset.univ ∧
      greedyCost I_p (fun i => S i) = greedyCost (flatInit Finset.univ) (fun i => S i) :=
  ⟨permInitialTree S, isPermutationInitialTree_permInitialTree S,
    permInitialTree_ne_flatInit hn S, greedyCost_mirror_eq_flat S⟩

/-- **Corollary 1 (`cor:samecost`, `main.tex:1035–1037`)**: for any permutation initial tree `I_p`
and permutation sequence `S` satisfying `seqPoints S = ℳ(I_p)`,
`Greedy_{I_p}(S) = Greedy_{I_f}(S)`. -/
public theorem greedyCost_of_seq_eq_mirror_initialTree {n : ℕ}
    (I_p : Finset (GridPoint (Fin n))) (S : Equiv.Perm (Fin n))
    (hS : seqPoints (fun i => S i) = mirrorSet I_p) :
    greedyCost I_p (fun i => S i) = greedyCost (flatInit Finset.univ) (fun i => S i) := by
  have hI : I_p = permInitialTree S := by
    rw [permInitialTree_eq_mirror, hS, mirrorSet_involutive]
  rw [hI]
  exact greedyCost_mirror_eq_flat S

end PermutationResults

end Papers.arxiv_2407_03666
