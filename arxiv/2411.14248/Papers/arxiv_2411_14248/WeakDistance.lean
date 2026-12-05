module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Javier-Nol, Christian Rubio-Montiel,
   Ingrid Torres-Ramos, "The dib-chromatic number of digraphs", arXiv:2411.14248,
   https://arxiv.org/abs/2411.14248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14248.Basic
public import Papers.arxiv_2411_14248.Bounds
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Weak Distance, Erratum #2 Gadget, and Greedy Acyclic Extension

This module prepares the foundational machinery for Section 4 (*On regular digraphs*) of Nahid
Javier-Nol, Christian Rubio-Montiel, and Ingrid Torres-Ramos, *"The dib-chromatic number of
digraphs"* (`arXiv:2411.14248v1`):

- **Weak distance `weakEdist`**: The extended distance `d(u, v) : ℕ∞` in the underlying
  simple graph `D.toSimpleGraphInclusive`, together with disjointness and non-adjacency of
  closed weak `1`-neighborhoods at distance `≥ 4` (`disjoint_closedWeakNeighborhood_of_four_le`,
  `not_adj_of_four_le_weakEdist`).
- **Source Note #2 (Theorem 14 proof step)**: In `Dib20260309.tex`
  (lines 256–260), the proof aligns `u_i = v_i ∈ B⁺ ∩ B⁻` and colors `N⁺(u_i)` and `N⁻(v_i)`
  with `{1, …, Δ + 1} \ {i}`. When symmetric digons are present, no acyclic `3`-coloring of the
  closed `1`-neighborhood `overlappingVertexGadget` makes `0` simultaneously a `b⁺`-vertex and a
  `b⁻`-vertex (`not_exists_acyclicColoring_bPlus_bMinus_zero`).
- **Greedy acyclic extension (`exists_acyclicColoring_extend_of_le_minMaxDegree`)**: Any partial
  `(Δ + 1)`-coloring defined on `S₀ : Finset V` whose color classes inside `S₀` are acyclic
  extends to a full acyclic `(Δ + 1)`-coloring of a finite loopless digraph `D` with
  `Δ = minMaxDegree D`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_14248

/-! ### Weak Distance and Closed Weak Neighborhoods -/

section WeakDistance

variable {V : Type*}

/-- The **weak distance** `d(u, v) : ℕ∞` between vertices `u` and `v` of a digraph `D`, defined as
the extended graph distance in the underlying undirected simple graph `D.toSimpleGraphInclusive`. -/
noncomputable def weakEdist (D : Digraph V) (u v : V) : ℕ∞ :=
  D.toSimpleGraphInclusive.edist u v

/-- Definitional unfolding of `weakEdist`. -/
lemma weakEdist_def (D : Digraph V) (u v : V) :
    weakEdist D u v = D.toSimpleGraphInclusive.edist u v := rfl

/-- `weakEdist D u u = 0`. -/
@[simp]
theorem weakEdist_self (D : Digraph V) (u : V) : weakEdist D u u = 0 :=
  SimpleGraph.edist_self

/-- `weakEdist` is symmetric. -/
theorem weakEdist_comm (D : Digraph V) (u v : V) : weakEdist D u v = weakEdist D v u :=
  SimpleGraph.edist_comm

/-- Triangle inequality for `weakEdist`. -/
theorem weakEdist_triangle (D : Digraph V) (u v w : V) :
    weakEdist D u w ≤ weakEdist D u v + weakEdist D v w :=
  SimpleGraph.edist_triangle

/-- Any arc `D.Adj u v` implies `weakEdist D u v ≤ 1`. -/
theorem weakEdist_le_one_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    weakEdist D u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr ⟨huv, Or.inl h⟩)

/-- Distinct vertices satisfy `1 ≤ weakEdist D u v`. -/
theorem one_le_weakEdist_of_ne {D : Digraph V} {u v : V} (hne : u ≠ v) :
    1 ≤ weakEdist D u v :=
  Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne)

/-- Vertices at weak distance at least `4` are distinct. -/
theorem ne_of_four_le_weakEdist {D : Digraph V} {x y : V} (h : 4 ≤ weakEdist D x y) : x ≠ y := by
  rintro rfl
  rw [weakEdist_self] at h
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 4) h

/-- The closed weak `1`-neighborhood `N_D[x] = {u | weakEdist D x u ≤ 1}`. -/
def closedWeakNeighborhood (D : Digraph V) (x : V) : Set V :=
  {u : V | weakEdist D x u ≤ 1}

/-- Every vertex belongs to its own closed weak `1`-neighborhood. -/
theorem mem_closedWeakNeighborhood_self (D : Digraph V) (x : V) :
    x ∈ closedWeakNeighborhood D x := by
  simp [closedWeakNeighborhood]

/-- Out-neighbors lie in `closedWeakNeighborhood D x`. -/
theorem outNeighbor_mem_closedWeakNeighborhood {D : Digraph V} {x u : V} (h : D.Adj x u) :
    u ∈ closedWeakNeighborhood D x :=
  weakEdist_le_one_of_adj h

/-- In-neighbors lie in `closedWeakNeighborhood D x`. -/
theorem inNeighbor_mem_closedWeakNeighborhood {D : Digraph V} {x u : V} (h : D.Adj u x) :
    u ∈ closedWeakNeighborhood D x := by
  rw [closedWeakNeighborhood, Set.mem_ofPred_eq, weakEdist_comm]
  exact weakEdist_le_one_of_adj h

/-- If `4 ≤ weakEdist D x y`, then `closedWeakNeighborhood D x` and `closedWeakNeighborhood D y`
are disjoint. -/
theorem disjoint_closedWeakNeighborhood_of_four_le {D : Digraph V} {x y : V}
    (h : 4 ≤ weakEdist D x y) :
    Disjoint (closedWeakNeighborhood D x) (closedWeakNeighborhood D y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [closedWeakNeighborhood, Set.mem_ofPred_eq] at hzx hzy
  rw [weakEdist_comm] at hzy
  have htri : weakEdist D x y ≤ weakEdist D x z + weakEdist D z y := weakEdist_triangle D x z y
  have hle2 : weakEdist D x z + weakEdist D z y ≤ 2 := by
    calc
      weakEdist D x z + weakEdist D z y ≤ 1 + 1 := add_le_add hzx hzy
      _ = 2 := by norm_num
  have h42 : (4 : ℕ∞) ≤ 2 := le_trans h (le_trans htri hle2)
  exact not_le_of_gt (by decide : (2 : ℕ∞) < 4) h42

/-- If `4 ≤ weakEdist D x y`, no directed arc joins `closedWeakNeighborhood D x` to
`closedWeakNeighborhood D y`. -/
theorem not_adj_of_four_le_weakEdist {D : Digraph V} {x y u v : V}
    (h : 4 ≤ weakEdist D x y) (hu : u ∈ closedWeakNeighborhood D x)
    (hv : v ∈ closedWeakNeighborhood D y) : ¬ D.Adj u v := by
  intro hadj
  rw [closedWeakNeighborhood, Set.mem_ofPred_eq] at hu hv
  rw [weakEdist_comm] at hv
  have huv : weakEdist D u v ≤ 1 := weakEdist_le_one_of_adj hadj
  have htri : weakEdist D x y ≤ weakEdist D x u + weakEdist D u v + weakEdist D v y := by
    calc
      weakEdist D x y ≤ weakEdist D x u + weakEdist D u y := weakEdist_triangle D x u y
      _ ≤ weakEdist D x u + (weakEdist D u v + weakEdist D v y) :=
        add_le_add_right (weakEdist_triangle D u v y) _
      _ = weakEdist D x u + weakEdist D u v + weakEdist D v y := (add_assoc _ _ _).symm
  have hle3 : weakEdist D x u + weakEdist D u v + weakEdist D v y ≤ 3 := by
    calc
      weakEdist D x u + weakEdist D u v + weakEdist D v y ≤ 1 + 1 + 1 :=
        add_le_add (add_le_add hu huv) hv
      _ = 3 := by norm_num
  have h43 : (4 : ℕ∞) ≤ 3 := le_trans h (le_trans htri hle3)
  exact not_le_of_gt (by decide : (3 : ℕ∞) < 4) h43

end WeakDistance

/-! ### Source Note #2: Overlapping Bases with Digons in Theorem 14 -/

section Theorem14Counterexample

/-- The `4`-vertex loopless digraph with arc set `{(0, 1), (1, 0), (0, 2), (3, 0), (2, 3), (3, 2)}`.
It has `Δ⁺ = Δ⁻ = 2` and `deg⁺(0) = deg⁻(0) = 2`, yet no acyclic `3`-coloring makes `0`
simultaneously a `b⁺`-vertex and a `b⁻`-vertex. -/
def overlappingVertexGadget : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- Decidable adjacency for `overlappingVertexGadget`. -/
local instance instDecidableRelOverlappingVertexGadget :
    DecidableRel overlappingVertexGadget.Adj := fun u v ↦ by
  dsimp [overlappingVertexGadget]
  infer_instance

/-- `overlappingVertexGadget` is loopless with `minMaxDegree = 2` and
`deg⁺(0) = deg⁻(0) = 2`. -/
theorem overlappingVertexGadget_props :
    overlappingVertexGadget.IsLoopless ∧
      minMaxDegree overlappingVertexGadget = 2 ∧
      overlappingVertexGadget.outDegree 0 = 2 ∧
      overlappingVertexGadget.inDegree 0 = 2 := by
  refine ⟨fun v ↦ by fin_cases v <;> decide, ?_, ?_, ?_⟩
  · rw [minMaxDegree_def, maxOutDegree_def, maxInDegree_def]
    have hout : overlappingVertexGadget.outDegree =
        fun v ↦ (Finset.univ.filter (fun w ↦ overlappingVertexGadget.Adj v w)).card :=
      funext fun v ↦ overlappingVertexGadget.outDegree_eq_card_filter v
    have hin : overlappingVertexGadget.inDegree =
        fun v ↦ (Finset.univ.filter (fun w ↦ overlappingVertexGadget.Adj w v)).card :=
      funext fun v ↦ overlappingVertexGadget.inDegree_eq_card_filter v
    rw [hout, hin]
    decide
  · rw [overlappingVertexGadget.outDegree_eq_card_filter]; decide
  · rw [overlappingVertexGadget.inDegree_eq_card_filter]; decide

/-- **Source Note #2 (Theorem 14 proof step)**: When `u_i = v_i ∈ B⁺ ∩ B⁻`
participates in symmetric digons (`overlappingVertexGadget`), there is no acyclic `3`-coloring of
its closed `1`-neighborhood under which `u_i` is simultaneously a `b⁺`-vertex and a `b⁻`-vertex. -/
theorem not_exists_acyclicColoring_bPlus_bMinus_zero :
    ¬ ∃ c : Fin 4 → Fin 3,
      overlappingVertexGadget.IsAcyclicColoring c ∧
      IsBPlusVertex overlappingVertexGadget c 0 ∧
      IsBMinusVertex overlappingVertexGadget c 0 := by
  rintro ⟨c, hacyc, h0p, h0m⟩
  have h01 : overlappingVertexGadget.Adj 0 1 := by decide
  have h10 : overlappingVertexGadget.Adj 1 0 := by decide
  have h23 : overlappingVertexGadget.Adj 2 3 := by decide
  have h32 : overlappingVertexGadget.Adj 3 2 := by decide
  have hc1_ne : c 1 ≠ c 0 := by
    intro heq
    have hadj01 : (overlappingVertexGadget.induce {z : Fin 4 | c z = c 0}).Adj ⟨0, rfl⟩ ⟨1, heq⟩ :=
      Digraph.induce_adj.mpr h01
    have hadj10 : (overlappingVertexGadget.induce {z : Fin 4 | c z = c 0}).Adj ⟨1, heq⟩ ⟨0, rfl⟩ :=
      Digraph.induce_adj.mpr h10
    exact hacyc (c 0) ⟨0, rfl⟩ (TransGen.tail (TransGen.single hadj01) hadj10)
  have hex_k : ∃ k : Fin 3, k ≠ c 0 ∧ k ≠ c 1 := by
    generalize hc0 : c 0 = a, hc1 : c 1 = b
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨k, hk0, hk1⟩ := hex_k
  obtain ⟨z₁, hz₁_col, hz₁_adj⟩ := h0p hk0
  obtain ⟨z₂, hz₂_col, hz₂_adj⟩ := h0m hk0
  have hz₁_2 : z₁ = 2 := by
    fin_cases z₁ <;> simp_all [overlappingVertexGadget]
  have hz₂_3 : z₂ = 3 := by
    fin_cases z₂ <;> simp_all [overlappingVertexGadget]
  have hc23 : c 2 = c 3 := (hz₁_2 ▸ hz₁_col).trans (hz₂_3 ▸ hz₂_col).symm
  have hadj23 : (overlappingVertexGadget.induce {z : Fin 4 | c z = c 2}).Adj
      ⟨2, rfl⟩ ⟨3, hc23.symm⟩ := Digraph.induce_adj.mpr h23
  have hadj32 : (overlappingVertexGadget.induce {z : Fin 4 | c z = c 2}).Adj
      ⟨3, hc23.symm⟩ ⟨2, rfl⟩ := Digraph.induce_adj.mpr h32
  exact hacyc (c 2) ⟨2, rfl⟩ (TransGen.tail (TransGen.single hadj23) hadj32)

end Theorem14Counterexample

/-! ### Greedy Acyclic Extension from Partial Colorings -/

section GreedyAcyclicExtension

variable {V : Type*}

private theorem isAcyclic_induce_subset {D : Digraph V} {S₁ S₂ : Set V}
    (hsub : S₁ ⊆ S₂) (h : (D.induce S₂).IsAcyclic) : (D.induce S₁).IsAcyclic := by
  intro x hx
  have hlift : ∀ {a b : S₁}, TransGen (D.induce S₁).Adj a b →
      TransGen (D.induce S₂).Adj ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
    intro a b hab
    induction hab with
    | single hadj =>
      rw [Digraph.induce_adj] at hadj
      exact .single (Digraph.induce_adj.mpr hadj)
    | tail _ hadj ih =>
      rw [Digraph.induce_adj] at hadj
      exact ih.tail (Digraph.induce_adj.mpr hadj)
  exact h ⟨x.1, hsub x.2⟩ (hlift hx)

/-- Greedy acyclic extension: in a finite loopless digraph `D` with `Δ = minMaxDegree D`, any
partial `(Δ + 1)`-coloring defined on `S₀ : Finset V` whose color classes inside `S₀` are
acyclic extends to a full acyclic `(Δ + 1)`-coloring of `D` agreeing with `c₀` on `S₀`. -/
theorem exists_acyclicColoring_extend_of_le_minMaxDegree [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (S₀ : Finset V) (c₀ : V → Fin (minMaxDegree D + 1))
    (hacyc₀ : ∀ j : Fin (minMaxDegree D + 1),
      (D.induce {v : V | v ∈ S₀ ∧ c₀ v = j}).IsAcyclic) :
    ∃ c : V → Fin (minMaxDegree D + 1), D.IsAcyclicColoring c ∧ ∀ v ∈ S₀, c v = c₀ v := by
  classical
  let Δ := minMaxDegree D
  have hrec : ∀ (rem : ℕ) (S : Finset V) (c : V → Fin (Δ + 1)),
      (Finset.univ \ S).card = rem →
      S₀ ⊆ S →
      (∀ j : Fin (Δ + 1), (D.induce {v : V | v ∈ S ∧ c v = j}).IsAcyclic) →
      (∀ v ∈ S₀, c v = c₀ v) →
      ∃ c' : V → Fin (Δ + 1), D.IsAcyclicColoring c' ∧ ∀ v ∈ S₀, c' v = c₀ v := by
    intro rem
    induction rem with
    | zero =>
      intro S c hrem _ hacycS hagree
      have hS_univ : S = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hrem
        exact Finset.Subset.antisymm (Finset.subset_univ S) hrem
      refine ⟨c, fun j ↦ ?_, hagree⟩
      refine isAcyclic_induce_subset (fun x hx ↦ ?_) (hacycS j)
      rw [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hS_univ ▸ Finset.mem_univ x, hx⟩
    | succ rem ih =>
      intro S c hrem hsub₀ hacycS hagree
      have hnonempty : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw_mem⟩ := hnonempty
      have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw_mem).2
      have hmin_cases : D.outDegree w ≤ Δ ∨ D.inDegree w ≤ Δ := by
        rcases min_cases (maxOutDegree D) (maxInDegree D) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · left; exact (outDegree_le_maxOutDegree D w).trans (le_of_eq hmin.symm)
        · right; exact (inDegree_le_maxInDegree D w).trans (le_of_eq hmin.symm)
      rcases hmin_cases with hout_le | hin_le
      · let outW : Finset V := Finset.univ.filter (fun u ↦ D.Adj w u)
        let used : Finset (Fin (Δ + 1)) := outW.image c
        have hused_lt : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have hle1 : used.card ≤ outW.card := Finset.card_image_le
          rw [← D.outDegree_eq_card_filter] at hle1
          omega
        obtain ⟨j₀, _, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        let c₁ : V → Fin (Δ + 1) := Function.update c w j₀
        refine ih (insert w S) c₁ ?_ (hsub₀.trans (Finset.subset_insert w S)) ?_ ?_
        · have hsdiff : Finset.univ \ insert w S = (Finset.univ \ S).erase w := by
            ext x; simp
          rw [hsdiff, Finset.card_erase_of_mem hw_mem, hrem, Nat.succ_sub_one]
        · intro j
          by_cases hj : j = j₀
          · subst hj
            have hset : {v : V | v ∈ insert w S ∧ c₁ v = j} =
                insert w {v : V | v ∈ S ∧ c v = j} := by
              ext v
              simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_insert_iff, c₁,
                Function.update_apply]
              by_cases hvw : v = w
              · subst hvw; simp
              · simp [hvw]
            rw [hset]
            refine (hacycS j).induce_insert_of_isSink (hD w) fun u hu hadj ↦ ?_
            rw [Set.mem_ofPred_eq] at hu
            apply hj₀_not
            rw [Finset.mem_image]
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩, hu.2⟩
          · refine isAcyclic_induce_subset (fun v hv ↦ ?_) (hacycS j)
            rw [Set.mem_ofPred_eq] at hv ⊢
            by_cases hvw : v = w
            · subst hvw
              exact absurd hv.2 (by simp [c₁, Ne.symm hj])
            · simp only [Finset.mem_insert, hvw, false_or, c₁, Function.update_of_ne hvw] at hv
              exact hv
        · intro v hv
          have hvw : v ≠ w := fun heq ↦ hw_notS (heq ▸ hsub₀ hv)
          simp only [c₁, Function.update_of_ne hvw]
          exact hagree v hv
      · let inW : Finset V := Finset.univ.filter (fun u ↦ D.Adj u w)
        let used : Finset (Fin (Δ + 1)) := inW.image c
        have hused_lt : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have hle1 : used.card ≤ inW.card := Finset.card_image_le
          rw [← D.inDegree_eq_card_filter] at hle1
          omega
        obtain ⟨j₀, _, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        let c₁ : V → Fin (Δ + 1) := Function.update c w j₀
        refine ih (insert w S) c₁ ?_ (hsub₀.trans (Finset.subset_insert w S)) ?_ ?_
        · have hsdiff : Finset.univ \ insert w S = (Finset.univ \ S).erase w := by
            ext x; simp
          rw [hsdiff, Finset.card_erase_of_mem hw_mem, hrem, Nat.succ_sub_one]
        · intro j
          by_cases hj : j = j₀
          · subst hj
            have hset : {v : V | v ∈ insert w S ∧ c₁ v = j} =
                insert w {v : V | v ∈ S ∧ c v = j} := by
              ext v
              simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_insert_iff, c₁,
                Function.update_apply]
              by_cases hvw : v = w
              · subst hvw; simp
              · simp [hvw]
            rw [hset]
            refine (hacycS j).induce_insert_of_isSource (hD w) fun u hu hadj ↦ ?_
            rw [Set.mem_ofPred_eq] at hu
            apply hj₀_not
            rw [Finset.mem_image]
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩, hu.2⟩
          · refine isAcyclic_induce_subset (fun v hv ↦ ?_) (hacycS j)
            rw [Set.mem_ofPred_eq] at hv ⊢
            by_cases hvw : v = w
            · subst hvw
              exact absurd hv.2 (by simp [c₁, Ne.symm hj])
            · simp only [Finset.mem_insert, hvw, false_or, c₁, Function.update_of_ne hvw] at hv
              exact hv
        · intro v hv
          have hvw : v ≠ w := fun heq ↦ hw_notS (heq ▸ hsub₀ hv)
          simp only [c₁, Function.update_of_ne hvw]
          exact hagree v hv
  exact hrec _ S₀ c₀ rfl Finset.Subset.rfl hacyc₀ (fun _ _ ↦ rfl)

end GreedyAcyclicExtension

end Papers.arxiv_2411_14248
