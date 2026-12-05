/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09020.Defs

/-!
# Sequential Sums, Clique Chains, and Two-Clique Cuts for `arXiv:2408.09020`

Sequential sums of complete graphs and two-clique edge-connectivity reductions used across the
sharpness constructions of Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of the
Square of a Graph"* (`arXiv:2408.09020`):

1. **Sequential sums (`sequentialSum`, `cliqueSeq`)**: `K_{n_0} + ⋯ + K_{n_{k-1}}`, connectedness,
   exact vertex degrees in `cliqueSeq n` and `(cliqueSeq n).graphPower 2`, and edge-connectivity
   lower bounds (`cliqueSeq_isEdgeConnected`).
2. **Two-clique cuts (`twoCliqueCut_edgeConnectivity_eq`)**: exact edge-connectivity when the
   vertex set partitions into two cliques `L` and `Lᶜ` separated by at most `min (|L|-1) (|Lᶜ|-1)`
   edges, together with the 6-block specialization `cliqueSeq_sixBlock_square_edgeConnectivity`
   for `G_n` and `G_λ`.

## Source correspondence

`main.tex` (`arXiv:2408.09020`):
* Section 2 (Terminology and Notation): `sequentialSum`, `cliqueSeq`.
* Section 3 & Section 5 sharpness families (`G_n`, `G_λ`): `cliqueSeq_isEdgeConnected`,
  `twoCliqueCut_edgeConnectivity_eq`, `cliqueSeq_sixBlock_square_edgeConnectivity`.
-/

public section

open Finset

namespace Papers.arxiv_2408_09020

section SequentialSum

variable {V : Type*}

/-- **Sequential sum** `G₀ + G₁ + ⋯ + G_{k-1}` of graphs `G i : SimpleGraph (V i)` on
`Σ i : Fin k, V i` (`main.tex` L176–180): vertices in the same fiber use `G i`, and every vertex
in `G i` is joined to every vertex in `G (i + 1)`. -/
def sequentialSum {k : ℕ} {V : Fin k → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
    x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨hxy, hadj⟩ | h | h
    · refine Or.inl ⟨hxy.symm, ?_⟩
      cases x with | mk i u => cases y with | mk j v =>
      dsimp only at hxy hadj; subst hxy
      exact (G i).adj_symm hadj
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, hadj⟩ | h | h
    · exact (G x.1).loopless.irrefl x.2 hadj
    · omega
    · omega⟩

/-- Definitional unfolding of `sequentialSum` adjacency. -/
theorem sequentialSum_def {k : ℕ} {V : Fin k → Type*} (G : ∀ i, SimpleGraph (V i)) :
    (sequentialSum G).Adj = fun x y ↦
      (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
        x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1 := by rfl

/-- Adjacency characterization in `sequentialSum G`. -/
@[simp, grind =]
theorem sequentialSum_adj {k : ℕ} {V : Fin k → Type*} (G : ∀ i, SimpleGraph (V i))
    (x y : Σ i, V i) :
    (sequentialSum G).Adj x y ↔
      (∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)) ∨
        x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1 := Iff.rfl

/-- Decidable adjacency for `sequentialSum G`. -/
instance instDecidableRelSequentialSumAdj {k : ℕ} {V : Fin k → Type*}
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (sequentialSum G).Adj := fun x y ↦ by
  rw [sequentialSum_adj]
  by_cases h : x.1 = y.1
  · cases x with | mk i u => cases y with | mk j v =>
    dsimp only at h ⊢
    subst h
    exact if hadj : (G i).Adj u v then isTrue (Or.inl ⟨rfl, hadj⟩)
      else isFalse fun h' ↦ by
        rcases h' with ⟨_, h''⟩ | h'' | h''
        · exact hadj h''
        · omega
        · omega
  · exact if h1 : x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1 then isTrue (Or.inr h1)
      else isFalse fun h' ↦ by
        rcases h' with ⟨heq, _⟩ | h2
        · exact h heq
        · exact h1 h2

/-- Sequential sum of complete graphs `K_{n_0} + ⋯ + K_{n_{k-1}}`. -/
def cliqueSeq {k : ℕ} (n : Fin k → ℕ) : SimpleGraph (Σ i : Fin k, Fin (n i)) :=
  sequentialSum fun i ↦ (⊤ : SimpleGraph (Fin (n i)))

/-- Definitional unfolding of `cliqueSeq`. -/
theorem cliqueSeq_def {k : ℕ} (n : Fin k → ℕ) :
    cliqueSeq n = sequentialSum fun i ↦ (⊤ : SimpleGraph (Fin (n i))) := by rfl

/-- Adjacency characterization in `cliqueSeq n`. -/
@[simp, grind =]
theorem cliqueSeq_adj {k : ℕ} (n : Fin k → ℕ) (x y : Σ i : Fin k, Fin (n i)) :
    (cliqueSeq n).Adj x y ↔
      (x.1 = y.1 ∧ x ≠ y) ∨ x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1 := by
  rw [cliqueSeq_def, sequentialSum_adj]
  refine or_congr ?_ Iff.rfl
  cases x with | mk i u => cases y with | mk j v =>
  dsimp only
  constructor
  · rintro ⟨rfl, huv⟩
    exact ⟨rfl, fun h ↦ huv (by cases h; rfl)⟩
  · rintro ⟨rfl, hne⟩
    exact ⟨rfl, fun huv ↦ hne (congrArg (Sigma.mk i) huv)⟩

/-- Decidable adjacency for `cliqueSeq n`. -/
instance instDecidableRelCliqueSeqAdj {k : ℕ} (n : Fin k → ℕ) :
    DecidableRel (cliqueSeq n).Adj :=
  fun x y ↦ decidable_of_iff _ (cliqueSeq_adj n x y).symm

/-- `cliqueSeq n` is connected whenever `0 < k` and every clique block is nonempty (`0 < n i`). -/
theorem cliqueSeq_connected {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :
    (cliqueSeq n).Connected := by
  have hne : Nonempty (Σ i : Fin k, Fin (n i)) := ⟨⟨⟨0, hk⟩, ⟨0, hn ⟨0, hk⟩⟩⟩⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨hne.some, ?_⟩
  let base : Fin k → Σ i : Fin k, Fin (n i) := fun i ↦ ⟨i, ⟨0, hn i⟩⟩
  have hreach_zero : ∀ m : ℕ, ∀ hm : m < k,
      (cliqueSeq n).Reachable (base ⟨0, hk⟩) (base ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact .rfl
    | succ m ih =>
      intro hm
      refine (ih (Nat.lt_of_succ_lt hm)).trans (SimpleGraph.Adj.reachable ?_)
      rw [cliqueSeq_adj]
      exact Or.inr (Or.inl rfl)
  have hbase_any : ∀ x : Σ i : Fin k, Fin (n i),
      (cliqueSeq n).Reachable (base ⟨0, hk⟩) x := by
    rintro ⟨i, u⟩
    refine (hreach_zero i.1 i.2).trans ?_
    by_cases hu : u = ⟨0, hn i⟩
    · subst hu; exact .rfl
    · exact SimpleGraph.Adj.reachable ((cliqueSeq_adj n _ _).mpr
        (Or.inl ⟨rfl, fun h ↦ hu (by cases h; rfl)⟩))
  exact fun v ↦ (hbase_any hne.some).symm.trans (hbase_any v)

/-- Degree of vertex `⟨i, u⟩` in `cliqueSeq n`. -/
theorem cliqueSeq_degree {k : ℕ} {n : Fin k → ℕ} (i : Fin k) (u : Fin (n i)) :
    (cliqueSeq n).degree ⟨i, u⟩ =
      (n i - 1) +
        (if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : ((cliqueSeq n).neighborFinset ⟨i, u⟩).card =
      ∑ j : Fin k, (Finset.univ.filter fun v : Fin (n j) ↦
        (cliqueSeq n).Adj ⟨i, u⟩ ⟨j, v⟩).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨j, v⟩ hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hj⟩⟩
    · rintro ⟨j₁, v₁⟩ _ ⟨j₂, v₂⟩ _ h
      exact h
    · rintro ⟨j, v⟩ hj
      rw [Finset.mem_sigma, Finset.mem_filter] at hj
      exact ⟨⟨j, v⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hj.2.2, rfl⟩
  rw [hpart]
  have hterm : ∀ j : Fin k,
      (Finset.univ.filter fun v : Fin (n j) ↦ (cliqueSeq n).Adj ⟨i, u⟩ ⟨j, v⟩).card =
        (if j = i then n i - 1 else 0) +
        (if j.1 + 1 = i.1 then n j else 0) +
        (if i.1 + 1 = j.1 then n j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have heq : (Finset.univ.filter fun v : Fin (n j) ↦ (cliqueSeq n).Adj ⟨j, u⟩ ⟨j, v⟩) =
          Finset.univ.erase u := by
        ext v
        rw [Finset.mem_filter, Finset.mem_erase, cliqueSeq_adj]
        constructor
        · rintro ⟨_, ⟨_, hne⟩ | h | h⟩
          · exact ⟨fun h ↦ hne (congrArg (Sigma.mk j) h.symm), Finset.mem_univ v⟩
          · dsimp only at h; omega
          · dsimp only at h; omega
        · intro hne
          exact ⟨Finset.mem_univ v, Or.inl ⟨rfl, fun h ↦ hne.1 (Fin.ext (by cases h; rfl))⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      simp
    · by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
      · have heq : (Finset.univ.filter fun v : Fin (n j) ↦
            (cliqueSeq n).Adj ⟨i, u⟩ ⟨j, v⟩) = Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, cliqueSeq_adj]
          exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Or.symm hadj)⟩
        rw [heq, Finset.card_fin]
        rcases hadj with h1 | h2
        · simp [hji, h1, show ¬ i.1 + 1 = j.1 by omega]
        · simp [hji, h2, show ¬ j.1 + 1 = i.1 by omega]
      · push Not at hadj
        have heq : (Finset.univ.filter fun v : Fin (n j) ↦
            (cliqueSeq n).Adj ⟨i, u⟩ ⟨j, v⟩) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, cliqueSeq_adj,
            Finset.notMem_empty, iff_false]
          rintro (⟨hij, _⟩ | h1 | h2)
          · exact hji hij.symm
          · exact hadj.2 h1
          · exact hadj.1 h2
        rw [heq, Finset.card_empty]
        simp [hji, hadj.1, hadj.2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s0 : (∑ j : Fin k, if j = i then n i - 1 else 0) = n i - 1 := by simp
  have s1 : (∑ j : Fin k, if j.1 + 1 = i.1 then n j else 0) =
      if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hpos
    · have huniq : ∀ j : Fin k, (j.1 + 1 = i.1) ↔ j = ⟨i.1 - 1, by omega⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
      simp_rw [huniq]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have s2 : (∑ j : Fin k, if i.1 + 1 = j.1 then n j else 0) =
      if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with hlt
    · have huniq : ∀ j : Fin k, (i.1 + 1 = j.1) ↔ j = ⟨i.1 + 1, hlt⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp_rw [huniq]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ j.2) hlt
  rw [s0, s1, s2]

/-- Adjacency in `(cliqueSeq n).graphPower 2` when all blocks are nonempty (`0 < n m`):
distinct vertices `x` and `y` are adjacent iff `|x.1.1 - y.1.1| ≤ 2`. -/
theorem cliqueSeq_graphPower_two_adj {k : ℕ} {n : Fin k → ℕ} (hn : ∀ m, 0 < n m)
    (x y : Σ i : Fin k, Fin (n i)) :
    ((cliqueSeq n).graphPower 2).Adj x y ↔
      x ≠ y ∧ x.1.1 ≤ y.1.1 + 2 ∧ y.1.1 ≤ x.1.1 + 2 := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  dsimp only
  rw [graphPower_two_adj_iff]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro (hadj | ⟨⟨m, w⟩, h1, h2⟩)
    · rw [cliqueSeq_adj] at hadj
      dsimp only at hadj
      rcases hadj with ⟨hij, _⟩ | h | h
      · have hij' : i.1 = j.1 := congrArg Fin.val hij
        omega
      · omega
      · omega
    · rw [cliqueSeq_adj] at h1 h2
      dsimp only at h1 h2
      have hdiff1 : i.1 ≤ m.1 + 1 ∧ m.1 ≤ i.1 + 1 := by
        rcases h1 with ⟨rfl, _⟩ | h | h <;> omega
      have hdiff2 : m.1 ≤ j.1 + 1 ∧ j.1 ≤ m.1 + 1 := by
        rcases h2 with ⟨rfl, _⟩ | h | h <;> omega
      omega
  · rintro ⟨hle1, hle2⟩
    by_cases hij : i = j
    · refine Or.inl ?_
      rw [cliqueSeq_adj]
      exact Or.inl ⟨hij, hne⟩
    · by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · exact Or.inl ((cliqueSeq_adj n _ _).mpr (Or.inr h1))
      · have hdist2 : i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        rcases hdist2 with hup | hdn
        · have hm : i.1 + 1 < k := by omega
          let m : Fin k := ⟨i.1 + 1, hm⟩
          let w : Fin (n m) := ⟨0, hn m⟩
          refine Or.inr ⟨⟨m, w⟩, ?_, ?_⟩
          · rw [cliqueSeq_adj]; exact Or.inr (Or.inl rfl)
          · rw [cliqueSeq_adj]; exact Or.inr (Or.inl (by simp [m]; omega))
        · have hm : j.1 + 1 < k := by omega
          let m : Fin k := ⟨j.1 + 1, hm⟩
          let w : Fin (n m) := ⟨0, hn m⟩
          refine Or.inr ⟨⟨m, w⟩, ?_, ?_⟩
          · rw [cliqueSeq_adj]; exact Or.inr (Or.inr (by simp [m]; omega))
          · rw [cliqueSeq_adj]; exact Or.inr (Or.inr rfl)

/-- Degree of vertex `⟨i, u⟩` in `(cliqueSeq n).graphPower 2` when every block is nonempty. -/
theorem cliqueSeq_graphPower_two_degree {k : ℕ} {n : Fin k → ℕ} (hn : ∀ m, 0 < n m)
    (i : Fin k) (u : Fin (n i)) :
    ((cliqueSeq n).graphPower 2).degree ⟨i, u⟩ =
      (n i - 1) +
        (if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : 1 < i.1 then n ⟨i.1 - 2, by omega⟩ else 0) +
        (if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0) +
        (if h : i.1 + 2 < k then n ⟨i.1 + 2, h⟩ else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (((cliqueSeq n).graphPower 2).neighborFinset ⟨i, u⟩).card =
      ∑ j : Fin k, (Finset.univ.filter fun v : Fin (n j) ↦
        ((cliqueSeq n).graphPower 2).Adj ⟨i, u⟩ ⟨j, v⟩).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨j, v⟩ hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hj⟩⟩
    · rintro ⟨j₁, v₁⟩ _ ⟨j₂, v₂⟩ _ h
      exact h
    · rintro ⟨j, v⟩ hj
      rw [Finset.mem_sigma, Finset.mem_filter] at hj
      exact ⟨⟨j, v⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hj.2.2, rfl⟩
  rw [hpart]
  have hterm : ∀ j : Fin k,
      (Finset.univ.filter fun v : Fin (n j) ↦
          ((cliqueSeq n).graphPower 2).Adj ⟨i, u⟩ ⟨j, v⟩).card =
        (if j = i then n i - 1 else 0) +
        (if j.1 + 1 = i.1 then n j else 0) +
        (if j.1 + 2 = i.1 then n j else 0) +
        (if i.1 + 1 = j.1 then n j else 0) +
        (if i.1 + 2 = j.1 then n j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have heq : (Finset.univ.filter fun v : Fin (n j) ↦
            ((cliqueSeq n).graphPower 2).Adj ⟨j, u⟩ ⟨j, v⟩) = Finset.univ.erase u := by
        ext v
        rw [Finset.mem_filter, Finset.mem_erase, cliqueSeq_graphPower_two_adj hn]
        constructor
        · rintro ⟨_, hne, _⟩
          exact ⟨fun h ↦ hne (congrArg (Sigma.mk j) h.symm), Finset.mem_univ v⟩
        · intro hne
          exact ⟨Finset.mem_univ v, fun h ↦ hne.1 (Fin.ext (by cases h; rfl)),
            by dsimp; omega, by dsimp; omega⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      simp
    · have hne_val : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      by_cases hadj : j.1 + 1 = i.1 ∨ j.1 + 2 = i.1 ∨ i.1 + 1 = j.1 ∨ i.1 + 2 = j.1
      · have heq : (Finset.univ.filter fun v : Fin (n j) ↦
            ((cliqueSeq n).graphPower 2).Adj ⟨i, u⟩ ⟨j, v⟩) = Finset.univ := by
          ext v
          rw [Finset.mem_filter, cliqueSeq_graphPower_two_adj hn]
          refine ⟨fun h ↦ h.1, fun _ ↦
            ⟨Finset.mem_univ v, fun h ↦ hji (congrArg Sigma.fst h).symm, ?_⟩⟩
          dsimp only
          rcases hadj with h | h | h | h <;> omega
        rw [heq, Finset.card_fin]
        rcases hadj with h | h | h | h
        · simp [hji, h, show ¬ j.1 + 2 = i.1 by omega, show ¬ i.1 + 1 = j.1 by omega,
            show ¬ i.1 + 2 = j.1 by omega]
        · simp [hji, h, show ¬ j.1 + 1 = i.1 by omega, show ¬ i.1 + 1 = j.1 by omega,
            show ¬ i.1 + 2 = j.1 by omega]
        · simp [hji, h, show ¬ j.1 + 1 = i.1 by omega, show ¬ j.1 + 2 = i.1 by omega,
            show ¬ i.1 + 2 = j.1 by omega]
        · simp [hji, h, show ¬ j.1 + 1 = i.1 by omega, show ¬ j.1 + 2 = i.1 by omega,
            show ¬ i.1 + 1 = j.1 by omega]
      · push Not at hadj
        have heq : (Finset.univ.filter fun v : Fin (n j) ↦
            ((cliqueSeq n).graphPower 2).Adj ⟨i, u⟩ ⟨j, v⟩) = ∅ := by
          ext v
          rw [Finset.mem_filter, cliqueSeq_graphPower_two_adj hn]
          simp only [Finset.notMem_empty, iff_false]
          rintro ⟨_, _, h1, h2⟩
          change i.1 ≤ j.1 + 2 at h1
          change j.1 ≤ i.1 + 2 at h2
          omega
        rw [heq, Finset.card_empty]
        simp [hji, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s0 : (∑ j : Fin k, if j = i then n i - 1 else 0) = n i - 1 := by simp
  have s1 : (∑ j : Fin k, if j.1 + 1 = i.1 then n j else 0) =
      if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hpos
    · have huniq : ∀ j : Fin k, (j.1 + 1 = i.1) ↔ j = ⟨i.1 - 1, by omega⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
      simp_rw [huniq]; simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have s2 : (∑ j : Fin k, if j.1 + 2 = i.1 then n j else 0) =
      if h : 1 < i.1 then n ⟨i.1 - 2, by omega⟩ else 0 := by
    split_ifs with hpos
    · have huniq : ∀ j : Fin k, (j.1 + 2 = i.1) ↔ j = ⟨i.1 - 2, by omega⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
      simp_rw [huniq]; simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have s3 : (∑ j : Fin k, if i.1 + 1 = j.1 then n j else 0) =
      if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with hlt
    · have huniq : ∀ j : Fin k, (i.1 + 1 = j.1) ↔ j = ⟨i.1 + 1, hlt⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp_rw [huniq]; simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ j.2) hlt
  have s4 : (∑ j : Fin k, if i.1 + 2 = j.1 then n j else 0) =
      if h : i.1 + 2 < k then n ⟨i.1 + 2, h⟩ else 0 := by
    split_ifs with hlt
    · have huniq : ∀ j : Fin k, (i.1 + 2 = j.1) ↔ j = ⟨i.1 + 2, hlt⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp_rw [huniq]; simp
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ j.2) hlt
  rw [s0, s1, s2, s3, s4]

/-- Edge-connectivity lower bound for `cliqueSeq n`: if every block degree is at least `d` and
every consecutive interface `n_i * n_{i+1}` is at least `d`, then `cliqueSeq n` is
`d`-edge-connected. -/
theorem cliqueSeq_isEdgeConnected {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (d : ℕ)
    (hd_deg : ∀ i : Fin k, d ≤ (n i - 1) +
      (if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0))
    (hd_cut : ∀ i : Fin (k - 1), d ≤ n ⟨i.1, by omega⟩ * n ⟨i.1 + 1, by omega⟩) :
    (cliqueSeq n).IsEdgeConnected d := by
  classical
  let G := cliqueSeq n
  change G.IsEdgeConnected ((d : ℕ) : ℕ∞)
  rw [SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro A hA hAc
  let blk : Fin k → Finset (Σ i : Fin k, Fin (n i)) := fun i ↦ Finset.univ.filter (·.1 = i)
  by_cases hsplit : ∃ i : Fin k, (A ∩ blk i).Nonempty ∧ (Aᶜ ∩ blk i).Nonempty
  · obtain ⟨i, hAi, hAci⟩ := hsplit
    obtain ⟨x₀, hx₀⟩ := hAi
    obtain ⟨y₀, hy₀⟩ := hAci
    have hx₀_mem : x₀ ∈ A ∧ x₀.1 = i := by
      simpa [blk] using hx₀
    have hy₀_mem : y₀ ∉ A ∧ y₀.1 = i := by
      simpa [blk] using hy₀
    have hlink : ∀ (j : Fin k), j ≠ i → (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) →
        ∃ S_j : Finset (Sym2 (Σ m, Fin (n m))),
          S_j ⊆ G.edgeBoundaryFinset A ∧ S_j.card = n j ∧
          ∀ e ∈ S_j, ∃ z ∈ e, z.1 = j ∧ ∀ z' ∈ e, z' = z ∨ z'.1 = i := by
      intro j hji hadj
      let mkEdge : Fin (n j) → Sym2 (Σ m, Fin (n m)) := fun w ↦
        if (⟨j, w⟩ : Σ m, Fin (n m)) ∈ A then s(⟨j, w⟩, y₀) else s(x₀, ⟨j, w⟩)
      refine ⟨Finset.univ.image mkEdge, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
        dsimp only [mkEdge]
        split_ifs with hzA
        · have hadj' : G.Adj ⟨j, w⟩ y₀ := (cliqueSeq_adj n _ _).mpr
            (Or.inr (by dsimp; rw [hy₀_mem.2]; exact hadj))
          exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj', Or.inl ⟨hzA, hy₀_mem.1⟩⟩
        · have hadj' : G.Adj x₀ ⟨j, w⟩ := (cliqueSeq_adj n _ _).mpr
            (Or.inr (by dsimp; rw [hx₀_mem.2]; exact hadj.symm))
          exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj', Or.inl ⟨hx₀_mem.1, hzA⟩⟩
      · rw [Finset.card_image_of_injective _ ?_, Finset.card_fin]
        intro w₁ w₂ h
        dsimp only [mkEdge] at h
        split_ifs at h with h1 h2 h2
        · rcases Sym2.eq_iff.mp h with ⟨hz, _⟩ | ⟨hz, _⟩
          · exact Fin.ext (by cases hz; rfl)
          · exact absurd ((congrArg Sigma.fst hz).trans hy₀_mem.2) hji
        · rcases Sym2.eq_iff.mp h with ⟨hz, _⟩ | ⟨_, hz⟩
          · exact absurd ((congrArg Sigma.fst hz).trans hx₀_mem.2) hji
          · exact absurd (hz ▸ hx₀_mem.1) hy₀_mem.1
        · rcases Sym2.eq_iff.mp h with ⟨hz, _⟩ | ⟨_, hz⟩
          · exact absurd (hx₀_mem.2.symm.trans (congrArg Sigma.fst hz)).symm hji
          · exact absurd (hz ▸ h2) h1
        · rcases Sym2.eq_iff.mp h with ⟨_, hz⟩ | ⟨hz, _⟩
          · exact Fin.ext (by cases hz; rfl)
          · exact absurd (hx₀_mem.2.symm.trans (congrArg Sigma.fst hz)).symm hji
      · intro e he
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
        dsimp only [mkEdge]
        split_ifs with hzA
        · refine ⟨⟨j, w⟩, Sym2.mem_mk_left _ _, rfl, fun z' hz' ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hy₀_mem.2
        · refine ⟨⟨j, w⟩, Sym2.mem_mk_right _ _, rfl, fun z' hz' ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz' with rfl | rfl
          · exact Or.inr hx₀_mem.2
          · exact Or.inl rfl
    let E_int : Finset (Sym2 (Σ m, Fin (n m))) :=
      ((A ∩ blk i) ×ˢ (Aᶜ ∩ blk i)).image fun p ↦ s(p.1, p.2)
    have hsub_int : E_int ⊆ G.edgeBoundaryFinset A := by
      intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      simp only [blk, Finset.mem_product, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_compl] at hxy
      have hne : x ≠ y := fun h ↦ hxy.2.1 (h ▸ hxy.1.1)
      have hadj : G.Adj x y :=
        (cliqueSeq_adj n x y).mpr (Or.inl ⟨hxy.1.2.trans hxy.2.2.symm, hne⟩)
      exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hxy.1.1, hxy.2.1⟩⟩
    have hcard_int : n i - 1 ≤ E_int.card := by
      have hinj : E_int.card = (A ∩ blk i).card * (Aᶜ ∩ blk i).card := by
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
          Finset.mem_compl] at hp₁ hp₂
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hp₁.1.1 hp₂.2.1
      have hblk : (blk i).card = n i := by
        refine Finset.card_eq_of_bijective (fun m hm ↦ ⟨i, ⟨m, hm⟩⟩) ?_ ?_ ?_
        · rintro ⟨m, hm⟩ hx
          simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          subst hx
          exact ⟨hm.1, hm.2, rfl⟩
        · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro a b _ _ h; cases h; rfl
      have hsum : (A ∩ blk i).card + (Aᶜ ∩ blk i).card = n i := by
        rw [Finset.inter_comm A (blk i), Finset.inter_comm Aᶜ (blk i),
          ← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff (blk i) A, hblk]
      have ha : 1 ≤ (A ∩ blk i).card := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
      have hb : 1 ≤ (Aᶜ ∩ blk i).card := Finset.Nonempty.card_pos ⟨y₀, hy₀⟩
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' ha
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hb
      rw [hinj, hp, hq, ← hsum, hp, hq]
      simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
      omega
    have he_block : ∀ e ∈ E_int, ∀ z ∈ e, z.1 = i := by
      intro e he z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      simp only [blk, Finset.mem_product, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and] at hxy
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hxy.1.2
      · exact hxy.2.2
    obtain ⟨E_prev, hsub_prev, hcard_prev, hprop_prev⟩ :
        ∃ E_prev : Finset (Sym2 (Σ m, Fin (n m))),
          E_prev ⊆ G.edgeBoundaryFinset A ∧
          E_prev.card = (if h : 0 < i.1 then n ⟨i.1 - 1, by omega⟩ else 0) ∧
          ∀ e ∈ E_prev, ∃ z ∈ e, z.1.1 + 1 = i.1 ∧ ∀ z' ∈ e, z' = z ∨ z'.1 = i := by
      split_ifs with hpos
      · obtain ⟨S_j, hsub, hcard, hprop⟩ :=
          hlink ⟨i.1 - 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (Or.inl (by dsimp; omega))
        refine ⟨S_j, hsub, hcard, fun e he ↦ ?_⟩
        obtain ⟨z, hze, hzj, hrest⟩ := hprop e he
        exact ⟨z, hze, by rw [hzj]; dsimp; omega, hrest⟩
      · exact ⟨∅, Finset.empty_subset _, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    obtain ⟨E_next, hsub_next, hcard_next, hprop_next⟩ :
        ∃ E_next : Finset (Sym2 (Σ m, Fin (n m))),
          E_next ⊆ G.edgeBoundaryFinset A ∧
          E_next.card = (if h : i.1 + 1 < k then n ⟨i.1 + 1, h⟩ else 0) ∧
          ∀ e ∈ E_next, ∃ z ∈ e, i.1 + 1 = z.1.1 ∧ ∀ z' ∈ e, z' = z ∨ z'.1 = i := by
      split_ifs with hlt
      · obtain ⟨S_j, hsub, hcard, hprop⟩ :=
          hlink ⟨i.1 + 1, hlt⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (Or.inr rfl)
        refine ⟨S_j, hsub, hcard, fun e he ↦ ?_⟩
        obtain ⟨z, hze, hzj, hrest⟩ := hprop e he
        exact ⟨z, hze, by rw [hzj], hrest⟩
      · exact ⟨∅, Finset.empty_subset _, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    have hd_ip : Disjoint E_int E_prev := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨z, hze, hzi, _⟩ := hprop_prev e he2
      have := congrArg Fin.val (he_block e he1 z hze)
      omega
    have hd_in : Disjoint E_int E_next := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨z, hze, hzi, _⟩ := hprop_next e he2
      have := congrArg Fin.val (he_block e he1 z hze)
      omega
    have hd_pn : Disjoint E_prev E_next := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨z₁, _, h1, hrest1⟩ := hprop_prev e he1
      obtain ⟨z₂, hz₂, h2, _⟩ := hprop_next e he2
      rcases hrest1 z₂ hz₂ with rfl | hz₂i
      · omega
      · have := congrArg Fin.val hz₂i; omega
    have hcard_union : E_int.card + E_prev.card + E_next.card ≤ (G.edgeBoundaryFinset A).card := by
      rw [← Finset.card_union_of_disjoint hd_ip, ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hd_in, hd_pn⟩)]
      exact Finset.card_le_card
        (Finset.union_subset (Finset.union_subset hsub_int hsub_prev) hsub_next)
    have hdi := hd_deg i
    omega
  · have hblk_sub : ∀ i : Fin k, blk i ⊆ A ∨ blk i ⊆ Aᶜ := by
      intro i
      by_contra hnot
      push Not at hnot
      obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp hnot.1
      obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hnot.2
      exact hsplit ⟨i, ⟨y, Finset.mem_inter.mpr ⟨by simpa using hy2, hy1⟩⟩,
        ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hx2, hx1⟩⟩⟩
    have hk0 : 0 < k := by omega
    have hex_diff : ∃ i : Fin (k - 1),
        (blk ⟨i.1, by omega⟩ ⊆ A ∧ blk ⟨i.1 + 1, by omega⟩ ⊆ Aᶜ) ∨
        (blk ⟨i.1, by omega⟩ ⊆ Aᶜ ∧ blk ⟨i.1 + 1, by omega⟩ ⊆ A) := by
      by_contra hnone
      push Not at hnone
      let i0 : Fin k := ⟨0, hk0⟩
      have hsame : ∀ m : ℕ, ∀ hm : m < k,
          (blk i0 ⊆ A → blk ⟨m, hm⟩ ⊆ A) ∧ (blk i0 ⊆ Aᶜ → blk ⟨m, hm⟩ ⊆ Aᶜ) := by
        intro m
        induction m with
        | zero => intro _; exact ⟨fun h ↦ h, fun h ↦ h⟩
        | succ m ih =>
          intro hm
          obtain ⟨ihA, ihAc⟩ := ih (Nat.lt_of_succ_lt hm)
          have hstep := hnone ⟨m, by omega⟩
          constructor
          · intro h0
            have hmA := ihA h0
            rcases hblk_sub ⟨m + 1, hm⟩ with h1 | h1
            · exact h1
            · exact absurd h1 (hstep.1 hmA)
          · intro h0
            have hmAc := ihAc h0
            rcases hblk_sub ⟨m + 1, hm⟩ with h1 | h1
            · exact absurd h1 (hstep.2 hmAc)
            · exact h1
      rcases hblk_sub i0 with h0 | h0
      · obtain ⟨w, hw⟩ := hAc
        have hw_sub := (hsame w.1.1 w.1.2).1 h0
        have hw_mem : w ∈ blk w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact absurd (hw_sub hw_mem) (Finset.mem_compl.mp hw)
      · obtain ⟨w, hw⟩ := hA
        have hw_sub := (hsame w.1.1 w.1.2).2 h0
        have hw_mem : w ∈ blk w.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact absurd hw (Finset.mem_compl.mp (hw_sub hw_mem))
    obtain ⟨i, hdiff⟩ := hex_diff
    let i0 : Fin k := ⟨i.1, by omega⟩
    let i1 : Fin k := ⟨i.1 + 1, by omega⟩
    have hinj : n i0 * n i1 ≤ (G.edgeBoundaryFinset A).card := by
      rw [← Finset.card_fin (n i0), ← Finset.card_fin (n i1), ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p ↦ s(⟨i0, p.1⟩, ⟨i1, p.2⟩)) ?_ ?_
      · rintro ⟨u, v⟩ _
        have hadj : G.Adj ⟨i0, u⟩ ⟨i1, v⟩ :=
          (cliqueSeq_adj n _ _).mpr (Or.inr (Or.inl rfl))
        have hu : ⟨i0, u⟩ ∈ blk i0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hv : ⟨i1, v⟩ ∈ blk i1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rcases hdiff with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨hadj, Or.inl ⟨hL hu, Finset.mem_compl.mp (hR hv)⟩⟩
        · exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
            ⟨hadj, Or.inr ⟨hR hv, Finset.mem_compl.mp (hL hu)⟩⟩
      · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Fin.ext (by cases h1; rfl)) (Fin.ext (by cases h2; rfl))
        · have : i0.1 = i1.1 := congrArg (fun z : Σ m, Fin (n m) ↦ z.1.1) h1
          dsimp only [i0, i1] at this
          omega
    exact (hd_cut i).trans hinj

/-- **Two-clique cut lemma**: if the vertices of a finite graph `G` partition into two nonempty
cliques `L` and `Lᶜ` whose cut size `|(G.edgeBoundaryFinset L)|` is at most `min (|L| - 1)
(|Lᶜ| - 1)`, then `G.edgeConnectivity = (G.edgeBoundaryFinset L).card`. -/
theorem twoCliqueCut_edgeConnectivity_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : Finset V} (hL : L.Nonempty) (hLc : Lᶜ.Nonempty)
    (hcliqueL : G.IsClique (L : Set V)) (hcliqueR : G.IsClique (Lᶜ : Set V))
    (hboundL : (G.edgeBoundaryFinset L).card ≤ L.card - 1)
    (hboundR : (G.edgeBoundaryFinset L).card ≤ Lᶜ.card - 1) :
    G.edgeConnectivity = (G.edgeBoundaryFinset L).card := by
  have hnt : Nontrivial V := ⟨⟨hL.choose, hLc.choose, fun h ↦
    Finset.mem_compl.mp hLc.choose_spec (h ▸ hL.choose_spec)⟩⟩
  have hle : G.edgeConnectivity ≤ (G.edgeBoundaryFinset L).card := by
    by_contra hgt
    rw [not_le] at hgt
    have hconn : G.IsEdgeConnected (((G.edgeBoundaryFinset L).card + 1 : ℕ) : ℕ∞) :=
      SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mpr
        (by push_cast; exact Order.add_one_le_of_lt hgt)
    have hbd := hconn.le_card_edgeBoundaryFinset hL hLc
    exact Nat.not_succ_le_self _ hbd
  have hge : ((G.edgeBoundaryFinset L).card : ℕ∞) ≤ G.edgeConnectivity := by
    rw [← SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity,
      SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
    intro A hA hAc
    by_cases hsplitL : (A ∩ L).Nonempty ∧ (Aᶜ ∩ L).Nonempty
    · have hcard_mul : L.card - 1 ≤ (A ∩ L).card * (Aᶜ ∩ L).card := by
        have ha : 1 ≤ (A ∩ L).card := hsplitL.1.card_pos
        have hb : 1 ≤ (Aᶜ ∩ L).card := hsplitL.2.card_pos
        have hsum : (A ∩ L).card + (Aᶜ ∩ L).card = L.card := by
          rw [Finset.inter_comm A L, Finset.inter_comm Aᶜ L, ← Finset.sdiff_eq_inter_compl]
          exact Finset.card_inter_add_card_sdiff L A
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
        rw [hk, hm, ← hsum, hk, hm]
        simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
        omega
      have hinj : (A ∩ L).card * (Aᶜ ∩ L).card ≤ (G.edgeBoundaryFinset A).card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
        · rintro ⟨x, y⟩ hp
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
            Finset.mem_compl] at hp
          have hne : x ≠ y := fun h ↦ hp.2.1 (h ▸ hp.1.1)
          have hadj : G.Adj x y := hcliqueL hp.1.2 hp.2.2 hne
          exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hp.1.1, hp.2.1⟩⟩
        · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
            Finset.mem_compl] at hp₁ hp₂
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd hp₁.1.1 hp₂.2.1
      omega
    · by_cases hsplitR : (A ∩ Lᶜ).Nonempty ∧ (Aᶜ ∩ Lᶜ).Nonempty
      · have hcard_mul : Lᶜ.card - 1 ≤ (A ∩ Lᶜ).card * (Aᶜ ∩ Lᶜ).card := by
          have ha : 1 ≤ (A ∩ Lᶜ).card := hsplitR.1.card_pos
          have hb : 1 ≤ (Aᶜ ∩ Lᶜ).card := hsplitR.2.card_pos
          have hsum : (A ∩ Lᶜ).card + (Aᶜ ∩ Lᶜ).card = Lᶜ.card := by
            rw [Finset.inter_comm A Lᶜ, Finset.inter_comm Aᶜ Lᶜ, ← Finset.sdiff_eq_inter_compl]
            exact Finset.card_inter_add_card_sdiff Lᶜ A
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hb
          rw [hk, hm, ← hsum, hk, hm]
          simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
          omega
        have hinj : (A ∩ Lᶜ).card * (Aᶜ ∩ Lᶜ).card ≤ (G.edgeBoundaryFinset A).card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
          · rintro ⟨x, y⟩ hp
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
              Finset.mem_compl] at hp
            have hne : x ≠ y := fun h ↦ hp.2.1 (h ▸ hp.1.1)
            have hadj : G.Adj x y :=
              hcliqueR (Set.mem_compl_iff _ _ |>.mpr hp.1.2)
                (Set.mem_compl_iff _ _ |>.mpr hp.2.2) hne
            exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hp.1.1, hp.2.1⟩⟩
          · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
              Finset.mem_compl] at hp₁ hp₂
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd hp₁.1.1 hp₂.2.1
        omega
      · have hLsub : L ⊆ A ∨ L ⊆ Aᶜ := by
          by_contra hnot
          push Not at hnot
          obtain ⟨x, hxL, hxA⟩ := Finset.not_subset.mp hnot.1
          obtain ⟨y, hyL, hyAc⟩ := Finset.not_subset.mp hnot.2
          exact hsplitL ⟨⟨y, Finset.mem_inter.mpr ⟨by simpa using hyAc, hyL⟩⟩,
            ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxA, hxL⟩⟩⟩
        have hRsub : Lᶜ ⊆ A ∨ Lᶜ ⊆ Aᶜ := by
          by_contra hnot
          push Not at hnot
          obtain ⟨x, hxR, hxA⟩ := Finset.not_subset.mp hnot.1
          obtain ⟨y, hyR, hyAc⟩ := Finset.not_subset.mp hnot.2
          exact hsplitR ⟨⟨y, Finset.mem_inter.mpr ⟨by simpa using hyAc, hyR⟩⟩,
            ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxA, hxR⟩⟩⟩
        rcases hLsub with hLA | hLAc <;> rcases hRsub with hRA | hRAc
        · obtain ⟨w, hw⟩ := hAc
          have : w ∈ L ∨ w ∈ Lᶜ := by
            by_cases h : w ∈ L <;> [exact Or.inl h; exact Or.inr (Finset.mem_compl.mpr h)]
          rcases this with h | h
          · exact absurd (hLA h) (Finset.mem_compl.mp hw)
          · exact absurd (hRA h) (Finset.mem_compl.mp hw)
        · have heq : A = L := Finset.Subset.antisymm (fun x hx ↦ by
            by_contra hxL
            exact absurd hx (Finset.mem_compl.mp (hRAc (Finset.mem_compl.mpr hxL)))) hLA
          rw [heq]
        · have heq : A = Lᶜ := Finset.Subset.antisymm (fun x hx ↦ by
            by_contra hxR
            exact absurd hx (Finset.mem_compl.mp (hLAc (by simpa using hxR)))) hRA
          rw [heq, SimpleGraph.edgeBoundaryFinset_compl]
        · obtain ⟨w, hw⟩ := hA
          have : w ∈ L ∨ w ∈ Lᶜ := by
            by_cases h : w ∈ L <;> [exact Or.inl h; exact Or.inr (Finset.mem_compl.mpr h)]
          rcases this with h | h
          · exact absurd hw (Finset.mem_compl.mp (hLAc h))
          · exact absurd hw (Finset.mem_compl.mp (hRAc h))
  exact le_antisymm hle hge

/-- Exact square edge-connectivity for a 6-block `cliqueSeq n` when the central cut `{0,1,2}`
vs `{3,4,5}` has size `n 1 * n 3 + n 2 * n 3 + n 2 * n 4 ≤ min (n 0 + n 1 + n 2 - 1)
(n 3 + n 4 + n 5 - 1)`. -/
theorem cliqueSeq_sixBlock_square_edgeConnectivity {n : Fin 6 → ℕ} (hn : ∀ i, 0 < n i)
    (hLbd : n 1 * n 3 + n 2 * n 3 + n 2 * n 4 ≤ n 0 + n 1 + n 2 - 1)
    (hRbd : n 1 * n 3 + n 2 * n 3 + n 2 * n 4 ≤ n 3 + n 4 + n 5 - 1) :
    ((cliqueSeq n).graphPower 2).edgeConnectivity =
      ((n 1 * n 3 + n 2 * n 3 + n 2 * n 4 : ℕ) : ℕ∞) := by
  classical
  let H := (cliqueSeq n).graphPower 2
  let L : Finset (Σ i : Fin 6, Fin (n i)) := Finset.univ.filter fun x ↦ x.1.1 < 3
  have hL : L.Nonempty := ⟨⟨0, ⟨0, hn 0⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hLc : Lᶜ.Nonempty := ⟨⟨3, ⟨0, hn 3⟩⟩,
    Finset.mem_compl.mpr (Finset.mem_filter.not.mpr fun h ↦ by simp at h)⟩
  have hcliqueL : H.IsClique (L : Set (Σ i : Fin 6, Fin (n i))) := by
    intro x hx y hy hxy
    simp only [L, Finset.mem_coe, Finset.mem_filter] at hx hy
    exact (cliqueSeq_graphPower_two_adj hn x y).mpr ⟨hxy, by omega, by omega⟩
  have hcliqueR : H.IsClique (Lᶜ : Set (Σ i : Fin 6, Fin (n i))) := by
    intro x hx y hy hxy
    simp only [L, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, not_lt] at hx hy
    exact (cliqueSeq_graphPower_two_adj hn x y).mpr ⟨hxy, by omega, by omega⟩
  have hcardL : L.card = n 0 + n 1 + n 2 := by
    let p : Fin 3 → Finset (Σ i : Fin 6, Fin (n i)) :=
      fun j ↦ Finset.univ.filter fun x ↦ x.1.1 = j.1
    have hL_eq : L = (Finset.univ : Finset (Fin 3)).biUnion p := by
      ext x
      simp only [L, p, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hx ↦ ⟨⟨x.1.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint p := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [p, Finset.mem_filter] at hx₁ hx₂
      exact hne (Fin.ext (hx₁.2.symm.trans hx₂.2))
    rw [hL_eq, Finset.card_biUnion hdisj, Fin.sum_univ_three]
    have hcard_blk : ∀ (j : Fin 3) (hj6 : j.1 < 6), (p j).card = n ⟨j.1, hj6⟩ := fun j hj6 ↦ by
      refine Finset.card_eq_of_bijective (fun m hm ↦ ⟨⟨j.1, hj6⟩, ⟨m, hm⟩⟩) ?_ ?_ ?_
      · rintro ⟨ik, u⟩ hx
        simp only [p, Finset.mem_filter] at hx
        have hij : ik = ⟨j.1, hj6⟩ := Fin.ext hx.2
        subst hij
        exact ⟨u.1, u.2, rfl⟩
      · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro a b _ _ h; cases h; rfl
    rw [hcard_blk 0 (by simp), hcard_blk 1 (by simp), hcard_blk 2 (by simp)]
    rfl
  have hcardR : Lᶜ.card = n 3 + n 4 + n 5 := by
    have hsum := Finset.card_add_card_compl L
    have htot : Fintype.card (Σ i : Fin 6, Fin (n i)) = ∑ i : Fin 6, n i := by
      simp [Fintype.card_sigma]
    rw [htot, Fin.sum_univ_six, hcardL] at hsum
    omega
  have hcut : (H.edgeBoundaryFinset L).card = n 1 * n 3 + n 2 * n 3 + n 2 * n 4 := by
    let e13 : Fin (n 1) × Fin (n 3) → Sym2 (Σ i, Fin (n i)) := fun p ↦ s(⟨1, p.1⟩, ⟨3, p.2⟩)
    let e23 : Fin (n 2) × Fin (n 3) → Sym2 (Σ i, Fin (n i)) := fun p ↦ s(⟨2, p.1⟩, ⟨3, p.2⟩)
    let e24 : Fin (n 2) × Fin (n 4) → Sym2 (Σ i, Fin (n i)) := fun p ↦ s(⟨2, p.1⟩, ⟨4, p.2⟩)
    let S13 := Finset.univ.image e13
    let S23 := Finset.univ.image e23
    let S24 := Finset.univ.image e24
    have hEq : H.edgeBoundaryFinset L = S13 ∪ S23 ∪ S24 := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff, cliqueSeq_graphPower_two_adj hn]
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_union,
          Finset.mem_image, S13, S23, S24, e13, e23, e24, Prod.exists]
        constructor
        · rintro ⟨⟨_, hxy, hyx⟩, ⟨hx3, hy3⟩ | ⟨hy3, hx3⟩⟩
          · rcases x with ⟨ix, ux⟩
            rcases y with ⟨iy, uy⟩
            dsimp only at hxy hyx hx3 hy3
            have hval : (ix.1 = 1 ∧ iy.1 = 3) ∨ (ix.1 = 2 ∧ iy.1 = 3) ∨
                (ix.1 = 2 ∧ iy.1 = 4) := by omega
            rcases hval with ⟨hx1, hy3'⟩ | ⟨hx2, hy3'⟩ | ⟨hx2, hy4⟩
            · have hix : ix = 1 := Fin.ext hx1
              have hiy : iy = 3 := Fin.ext hy3'
              subst hix hiy
              exact Or.inl (Or.inl ⟨ux, uy, rfl⟩)
            · have hix : ix = 2 := Fin.ext hx2
              have hiy : iy = 3 := Fin.ext hy3'
              subst hix hiy
              exact Or.inl (Or.inr ⟨ux, uy, rfl⟩)
            · have hix : ix = 2 := Fin.ext hx2
              have hiy : iy = 4 := Fin.ext hy4
              subst hix hiy
              exact Or.inr ⟨ux, uy, rfl⟩
          · rcases x with ⟨ix, ux⟩
            rcases y with ⟨iy, uy⟩
            dsimp only at hxy hyx hx3 hy3
            have hval : (iy.1 = 1 ∧ ix.1 = 3) ∨ (iy.1 = 2 ∧ ix.1 = 3) ∨
                (iy.1 = 2 ∧ ix.1 = 4) := by omega
            rcases hval with ⟨hy1, hx3'⟩ | ⟨hy2, hx3'⟩ | ⟨hy2, hx4⟩
            · have hiy : iy = 1 := Fin.ext hy1
              have hix : ix = 3 := Fin.ext hx3'
              subst hiy hix
              exact Or.inl (Or.inl ⟨uy, ux, Sym2.eq_swap⟩)
            · have hiy : iy = 2 := Fin.ext hy2
              have hix : ix = 3 := Fin.ext hx3'
              subst hiy hix
              exact Or.inl (Or.inr ⟨uy, ux, Sym2.eq_swap⟩)
            · have hiy : iy = 2 := Fin.ext hy2
              have hix : ix = 4 := Fin.ext hx4
              subst hiy hix
              exact Or.inr ⟨uy, ux, Sym2.eq_swap⟩
        · rintro ((⟨u, v, heq⟩ | ⟨u, v, heq⟩) | ⟨u, v, heq⟩)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inl ⟨by simp, by simp⟩⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inr ⟨by simp, by simp⟩⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inl ⟨by simp, by simp⟩⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inr ⟨by simp, by simp⟩⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inl ⟨by simp, by simp⟩⟩
            · exact ⟨⟨fun h ↦ by have := congrArg Sigma.fst h; simp at this, by simp, by simp⟩,
                Or.inr ⟨by simp, by simp⟩⟩
    have hinj13 : Function.Injective e13 := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Fin.ext (by cases h1; rfl)) (Fin.ext (by cases h2; rfl))
      · exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    have hinj23 : Function.Injective e23 := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Fin.ext (by cases h1; rfl)) (Fin.ext (by cases h2; rfl))
      · exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    have hinj24 : Function.Injective e24 := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Fin.ext (by cases h1; rfl)) (Fin.ext (by cases h2; rfl))
      · exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    have hd12 : Disjoint S13 S23 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨u₂, v₂⟩, _, h⟩ := Finset.mem_image.mp he2
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    have hd13 : Disjoint S13 S24 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨u₂, v₂⟩, _, h⟩ := Finset.mem_image.mp he2
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    have hd23 : Disjoint S23 S24 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨u₂, v₂⟩, _, h⟩ := Finset.mem_image.mp he2
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h2) (by simp)
      · exact absurd (congrArg (fun z : Σ i, Fin (n i) ↦ z.1.1) h1) (by simp)
    rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, Finset.card_image_of_injective _ hinj13,
      Finset.card_image_of_injective _ hinj23, Finset.card_image_of_injective _ hinj24]
    simp [Fintype.card_prod]
  rw [← hcut]
  exact twoCliqueCut_edgeConnectivity_eq hL hLc hcliqueL hcliqueR
    (by rw [hcut, hcardL]; exact hLbd) (by rw [hcut, hcardR]; exact hRbd)

end SequentialSum

end Papers.arxiv_2408_09020
