module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2401_07943.Barriers
public import Papers.arxiv_2401_07943.MexArray

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Tripod Nim, 3-Stack End-Nim Reduction, and P-Completion Arrays

This module formalizes Section 6 of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`):

1. **3-Stack End-Nim (`endNimWorld`)**:
   - `endNimWorld c hc` on `SimpleGraph.pathGraph 3` (`0 — 1 — 2`) with center stack `c > 0` and
     leaves `0, 2`, proved to be a `NimWorld.IsTreeWorld`.
   - Exterior 2-stack Nim evaluations (`isP_endNimWorld_zero_left_iff`,
     `isP_endNimWorld_zero_right_iff`) and the full interior P-position characterization
     `isP_endNimWorld_iff` (`IsP ↔ a = b ∧ a ≠ c`).
2. **Tripod Nim World & Exterior End-Nim Reduction (`tripodWorld`)**:
   - `tripodWorld c hc` on `SimpleGraph.starGraph (none : Option (Fin 3))` with central vertex
     `none` of stack size `c > 0` and leaves `some 0, some 1, some 2`.
   - Leaf-permutation symmetry (`tripodWorld_posOf_perm_isP_iff`) and exterior reduction to 3-stack
     End-Nim (`isP_tripodWorld_zero_third_iff`, `isP_tripodWorld_zero_second_iff`,
     `isP_tripodWorld_zero_first_iff`).
3. **P-Completion Function $C_c(a, b)$ and Mex-Array Equivalence**:
   - Definition 6.1 (`tripodRay`, `tripodCompletionPos`), Remark 6.1 symmetries
     (`tripodCompletionPos_comm`, `tripodCompletionPos_eq_iff_cycle`), Remark 6.2 boundary extension
     (`tripodCompletion`), equivalence `tripodCompletion_eq_tripodMexArray`, greedy value-by-value
     placement rule (`tripodMexArray_eq_iff_least_available`,
     `tripodCompletion_eq_iff_least_available`), interior P-position characterization
     `isP_tripodWorld_pos_iff`, and Example 6.1 (`isP_tripodWorld_six_one_seven_eight`).

## Main declarations

- `endNimWorld`, `endNimWorld_isTreeWorld`, `isP_endNimWorld_iff`
- `tripodWorld`, `tripodWorld_isTreeWorld`, `tripodWorld_posOf_perm_isP_iff`,
  `isP_tripodWorld_zero_third_iff`
- `tripodLatticeRay`, `tripodRay`, `tripodCompletionPos`, `tripodCompletion`,
  `tripodCompletionPos_comm`, `tripodCompletionPos_eq_iff_cycle`,
  `tripodCompletion_eq_tripodMexArray`, `tripodMexArray_eq_iff_least_available`,
  `tripodCompletion_eq_iff_least_available`, `isP_tripodWorld_pos_iff`,
  `isP_tripodWorld_six_one_seven_eight`

## Source correspondence

- Section 6 (`main.tex`, lines 672–798, `arXiv:2401.07943v1`): 3-stack End-Nim P-positions,
  3-dimensional Tripod Nim worlds, Definition 6.1 ($C_c(a, b)$), Remarks 6.1–6.2, Example 6.1,
  value-by-value unshadowed column placement, and recursive minimal-excluded-value (`mex`)
  characterization of $C_c(a, b)$.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Coordinate Membership Helpers and Two-Vertex Forest Nim Outcome Lemma -/

/-- A pair `![a, b]` has at most one zero whenever `0 < a` or `0 < b`. -/
theorem atMostOneZero_pair {a b : ℕ} (h : 0 < a ∨ 0 < b) : ![a, b] ∈ AtMostOneZero 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 0 < b := h.resolve_left (Nat.lt_irrefl 0)
    have hpos : ∀ i : Fin 2, 0 < (![1, b] : Fin 2 → ℕ) i := by
      intro i; fin_cases i <;> simp [hb]
    have heq : (![0, b] : Fin 2 → ℕ) = Function.update ![1, b] 0 0 := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact atMostOneZero_update hpos 0 0
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hpos : ∀ i : Fin 2, 0 < (![a, 1] : Fin 2 → ℕ) i := by
        intro i; fin_cases i <;> simp [ha]
      have heq : (![a, 0] : Fin 2 → ℕ) = Function.update ![a, 1] 1 0 := by
        ext i; fin_cases i <;> simp
      rw [heq]
      exact atMostOneZero_update hpos 1 0
    · exact atMostOneZero_of_pos fun i ↦ by fin_cases i <;> simp [ha, hb]

/-- A triple `![a, b, d]` has at most one zero whenever at least two of `a, b, d` are positive. -/
theorem atMostOneZero_triple {a b d : ℕ}
    (h : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < d) ∨ (0 < b ∧ 0 < d)) :
    ![a, b, d] ∈ AtMostOneZero 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hbd : 0 < b ∧ 0 < d := by
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | hbd
      · exact (Nat.lt_irrefl 0 h0).elim
      · exact (Nat.lt_irrefl 0 h0).elim
      · exact hbd
    have hpos : ∀ i : Fin 3, 0 < (![1, b, d] : Fin 3 → ℕ) i := by
      intro i; fin_cases i <;> simp [hbd.1, hbd.2]
    have heq : (![0, b, d] : Fin 3 → ℕ) = Function.update ![1, b, d] 0 0 := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact atMostOneZero_update hpos 0 0
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hd : 0 < d := by
        rcases h with ⟨_, h0⟩ | ⟨_, hd⟩ | ⟨h0, _⟩
        · exact (Nat.lt_irrefl 0 h0).elim
        · exact hd
        · exact (Nat.lt_irrefl 0 h0).elim
      have hpos : ∀ i : Fin 3, 0 < (![a, 1, d] : Fin 3 → ℕ) i := by
        intro i; fin_cases i <;> simp [ha, hd]
      have heq : (![a, 0, d] : Fin 3 → ℕ) = Function.update ![a, 1, d] 1 0 := by
        ext i; fin_cases i <;> simp
      rw [heq]
      exact atMostOneZero_update hpos 1 0
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hpos : ∀ i : Fin 3, 0 < (![a, b, 1] : Fin 3 → ℕ) i := by
          intro i; fin_cases i <;> simp [ha, hb]
        have heq : (![a, b, 0] : Fin 3 → ℕ) = Function.update ![a, b, 1] 2 0 := by
          ext i; fin_cases i <;> simp
        rw [heq]
        exact atMostOneZero_update hpos 2 0
      · exact atMostOneZero_of_pos fun i ↦ by fin_cases i <;> simp [ha, hb, hd]

/-- Permuting coordinates of `x ∈ AtMostOneZero d` preserves `AtMostOneZero d`. -/
theorem atMostOneZero_comp_perm {d : ℕ} {x : Fin d → ℕ} (hx : x ∈ AtMostOneZero d)
    (σ : Equiv.Perm (Fin d)) : x ∘ σ ∈ AtMostOneZero d := by
  rw [mem_atMostOneZero_iff] at hx ⊢
  intro i j hi hj
  exact σ.injective (hx (σ i) (σ j) hi hj)

private lemma isP_of_verts_subset_pair {V : Type*} {u w : V} (huw : u ≠ w) :
    ∀ s : ℕ, ∀ p : ForestNimPos V, p.size u + p.size w = s →
      (∀ v ∈ p.verts, v = u ∨ v = w) → (p.IsP ↔ p.size u = p.size w) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p hs hsupp
    have hsub_u : (p.graph.neighborSet u).Subsingleton := by
      intro a ha b hb
      have hau : a ≠ u := (p.graph.ne_of_adj ha).symm
      have hbu : b ≠ u := (p.graph.ne_of_adj hb).symm
      have hamem : a ∈ p.verts := ForestNimPos.verts_def p ▸ (p.adj_mem ha).2
      have hbmem : b ∈ p.verts := ForestNimPos.verts_def p ▸ (p.adj_mem hb).2
      exact ((hsupp a hamem).resolve_left hau).trans ((hsupp b hbmem).resolve_left hbu).symm
    have hsub_w : (p.graph.neighborSet w).Subsingleton := by
      intro a ha b hb
      have haw : a ≠ w := (p.graph.ne_of_adj ha).symm
      have hbw : b ≠ w := (p.graph.ne_of_adj hb).symm
      have hamem : a ∈ p.verts := ForestNimPos.verts_def p ▸ (p.adj_mem ha).2
      have hbmem : b ∈ p.verts := ForestNimPos.verts_def p ▸ (p.adj_mem hb).2
      exact ((hsupp a hamem).resolve_right haw).trans ((hsupp b hbmem).resolve_right hbw).symm
    have hmove_supp : ∀ {v : V} {m : ℕ}, (v = u ∨ v = w) →
        ∀ z ∈ (p.move v m).verts, z = u ∨ z = w := by
      classical
      intro v m hv z hz
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [ForestNimPos.move_verts_zero] at hz
        exact hsupp z (Finset.mem_of_mem_erase hz)
      · rw [ForestNimPos.move_verts_of_pos p v hm] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv
        · exact hsupp z hz'
    rw [ForestNimPos.isP_iff]
    constructor
    · intro hall
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hw_play : p.IsPlayable w :=
          ForestNimPos.isPlayable_iff.mpr ⟨ForestNimPos.mem_verts_iff.mpr (by omega), hsub_w⟩
        let q := p.move w (p.size u)
        have hadj : (forestNimDigraph V).Adj p q :=
          forestNimDigraph_adj.mpr ⟨w, hw_play, p.size u, hlt, rfl⟩
        have hqu : q.size u = p.size u := p.move_size_of_ne huw _
        have hqw : q.size w = p.size u := p.move_size_self w _
        have hqP : q.IsP :=
          (ih (q.size u + q.size w) (by omega) q rfl (hmove_supp (Or.inr rfl))).mpr
            (hqu.trans hqw.symm)
        exact hall q hadj hqP
      · have hu_play : p.IsPlayable u :=
          ForestNimPos.isPlayable_iff.mpr ⟨ForestNimPos.mem_verts_iff.mpr (by omega), hsub_u⟩
        let q := p.move u (p.size w)
        have hadj : (forestNimDigraph V).Adj p q :=
          forestNimDigraph_adj.mpr ⟨u, hu_play, p.size w, hgt, rfl⟩
        have hqu : q.size u = p.size w := p.move_size_self u _
        have hqw : q.size w = p.size w := p.move_size_of_ne huw.symm _
        have hqP : q.IsP :=
          (ih (q.size u + q.size w) (by omega) q rfl (hmove_supp (Or.inl rfl))).mpr
            (hqu.trans hqw.symm)
        exact hall q hadj hqP
    · intro heq q hadj
      obtain ⟨v, hv_play, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
      have hvw : v = u ∨ v = w := hsupp v (ForestNimPos.isPlayable_iff.mp hv_play).1
      rcases hvw with rfl | rfl
      · have hqu : (p.move v m).size v = m := p.move_size_self v m
        have hqw : (p.move v m).size w = p.size w := p.move_size_of_ne huw.symm m
        rw [ih ((p.move v m).size v + (p.move v m).size w) (by omega) (p.move v m) rfl
          (hmove_supp (Or.inl rfl))]
        omega
      · have hqu : (p.move v m).size u = p.size u := p.move_size_of_ne huw m
        have hqw : (p.move v m).size v = m := p.move_size_self v m
        rw [ih ((p.move v m).size u + (p.move v m).size v) (by omega) (p.move v m) rfl
          (hmove_supp (Or.inr rfl))]
        omega

/-! ### 2. 3-Stack End-Nim World and P-Position Characterization -/

private lemma pathGraph_three_eq_starGraph :
    SimpleGraph.pathGraph 3 = SimpleGraph.starGraph (1 : Fin 3) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]

private lemma subsingleton_neighborSet_pathGraph_three_iff (u : Fin 3) :
    ((SimpleGraph.pathGraph 3).neighborSet u).Subsingleton ↔ u = 0 ∨ u = 2 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by fin_cases u <;> simp) with rfl | rfl | rfl
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ a ha b hb ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj]
  · refine ⟨fun hsub ↦ False.elim ?_, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
    have h0 : (0 : Fin 3) ∈ (SimpleGraph.pathGraph 3).neighborSet 1 := by
      simp [SimpleGraph.pathGraph_adj]
    have h2 : (2 : Fin 3) ∈ (SimpleGraph.pathGraph 3).neighborSet 1 := by
      simp [SimpleGraph.pathGraph_adj]
    exact absurd (hsub h0 h2) (by decide)
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ a ha b hb ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj]

/-- The 2-dimensional **3-stack End-Nim world** on `SimpleGraph.pathGraph 3` (`0 — 1 — 2`) with
fixed central stack size `c > 0` at vertex `1` and variable leaf stacks at `0` and `2`. -/
def endNimWorld (c : ℕ) (hc : 0 < c) : NimWorld (Fin 3) 2 where
  graph := SimpleGraph.pathGraph 3
  acyclic := pathGraph_three_eq_starGraph ▸ SimpleGraph.isAcyclic_starGraph 1
  innerSize _ := c
  innerSize_pos _ _ := hc
  leafEquiv :=
    { toFun := fun i ↦ if i = 0 then
          ⟨0, (subsingleton_neighborSet_pathGraph_three_iff 0).mpr (Or.inl rfl)⟩
        else
          ⟨2, (subsingleton_neighborSet_pathGraph_three_iff 2).mpr (Or.inr rfl)⟩
      invFun := fun u ↦ if u.1 = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases (subsingleton_neighborSet_pathGraph_three_iff u).mp hu with rfl | rfl <;> rfl }

/-- `endNimWorld c hc` is a connected Tree Nim world. -/
theorem endNimWorld_isTreeWorld (c : ℕ) (hc : 0 < c) : (endNimWorld c hc).IsTreeWorld := by
  rw [NimWorld.isTreeWorld_iff]
  change (SimpleGraph.pathGraph 3).IsTree
  exact pathGraph_three_eq_starGraph ▸ SimpleGraph.isTree_starGraph 1

@[simp]
theorem endNimWorld_leaf_zero (c : ℕ) (hc : 0 < c) : (endNimWorld c hc).leaf 0 = 0 := by
  rw [NimWorld.leaf_def]; rfl

@[simp]
theorem endNimWorld_leaf_one (c : ℕ) (hc : 0 < c) : (endNimWorld c hc).leaf 1 = 2 := by
  rw [NimWorld.leaf_def]; rfl

@[simp]
theorem endNimWorld_sizeFn_zero (c : ℕ) (hc : 0 < c) (x : Fin 2 → ℕ) :
    (endNimWorld c hc).sizeFn x 0 = x 0 := by
  simpa using (endNimWorld c hc).sizeFn_leaf x 0

@[simp]
theorem endNimWorld_sizeFn_two (c : ℕ) (hc : 0 < c) (x : Fin 2 → ℕ) :
    (endNimWorld c hc).sizeFn x 2 = x 1 := by
  simpa using (endNimWorld c hc).sizeFn_leaf x 1

@[simp]
theorem endNimWorld_sizeFn_one (c : ℕ) (hc : 0 < c) (x : Fin 2 → ℕ) :
    (endNimWorld c hc).sizeFn x 1 = c := by
  have h1 : ¬ ((endNimWorld c hc).graph.neighborSet 1).Subsingleton := by
    change ¬ ((SimpleGraph.pathGraph 3).neighborSet 1).Subsingleton
    rw [subsingleton_neighborSet_pathGraph_three_iff]
    decide
  rw [NimWorld.sizeFn_of_not_subsingleton _ _ h1]
  rfl

theorem endNimWorld_posOf_size_zero (c : ℕ) (hc : 0 < c) (x : LatticeCoords 2) :
    ((endNimWorld c hc).posOf x).size 0 = x.1 0 := by
  simp

theorem endNimWorld_posOf_size_two (c : ℕ) (hc : 0 < c) (x : LatticeCoords 2) :
    ((endNimWorld c hc).posOf x).size 2 = x.1 1 := by
  simp

theorem endNimWorld_posOf_size_one (c : ℕ) (hc : 0 < c) (x : LatticeCoords 2) :
    ((endNimWorld c hc).posOf x).size 1 = c := by
  simp

/-- Exterior evaluation of `endNimWorld` when leaf `0` is exhausted (`0 < b`): the remaining
2-stack game `(c, b)` is a P-position iff `b = c`. -/
theorem isP_endNimWorld_zero_left_iff {c b : ℕ} (hc : 0 < c) (hb : 0 < b) :
    ((endNimWorld c hc).posOf ⟨![0, b], atMostOneZero_pair (Or.inr hb)⟩).IsP ↔ b = c := by
  set p := (endNimWorld c hc).posOf ⟨![0, b], atMostOneZero_pair (Or.inr hb)⟩ with hp
  have hsupp : ∀ v ∈ p.verts, v = (2 : Fin 3) ∨ v = 1 := by
    intro v hv
    rw [ForestNimPos.mem_verts_iff, hp] at hv
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
    · simp at hv
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [isP_of_verts_subset_pair (by decide : (2 : Fin 3) ≠ 1) _ p rfl hsupp, hp,
    endNimWorld_posOf_size_two, endNimWorld_posOf_size_one]
  rfl

/-- Exterior evaluation of `endNimWorld` when leaf `1` (vertex `2`) is exhausted (`0 < a`): the
remaining 2-stack game `(a, c)` is a P-position iff `a = c`. -/
theorem isP_endNimWorld_zero_right_iff {c a : ℕ} (hc : 0 < c) (ha : 0 < a) :
    ((endNimWorld c hc).posOf ⟨![a, 0], atMostOneZero_pair (Or.inl ha)⟩).IsP ↔ a = c := by
  set p := (endNimWorld c hc).posOf ⟨![a, 0], atMostOneZero_pair (Or.inl ha)⟩ with hp
  have hsupp : ∀ v ∈ p.verts, v = (0 : Fin 3) ∨ v = 1 := by
    intro v hv
    rw [ForestNimPos.mem_verts_iff, hp] at hv
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hv
  rw [isP_of_verts_subset_pair (by decide : (0 : Fin 3) ≠ 1) _ p rfl hsupp, hp,
    endNimWorld_posOf_size_zero, endNimWorld_posOf_size_one]
  rfl

/-- **3-Stack End-Nim P-Position Theorem** (`main.tex`, line 674): an interior 3-stack End-Nim
position `(a, c, b)` (`0 < a, b, c`) is a P-position if and only if `a = b ∧ a ≠ c`. -/
theorem isP_endNimWorld_iff {c a b : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ((endNimWorld c hc).posOf ⟨![a, b], atMostOneZero_pair (Or.inl ha)⟩).IsP ↔
      a = b ∧ a ≠ c := by
  suffices ∀ s a b : ℕ, a + b = s → (ha : 0 < a) → (hb : 0 < b) →
      (((endNimWorld c hc).posOf ⟨![a, b], atMostOneZero_pair (Or.inl ha)⟩).IsP ↔
        a = b ∧ a ≠ c) from this (a + b) a b rfl ha hb
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb
    let x : LatticeCoords 2 := ⟨![a, b], atMostOneZero_pair (Or.inl ha)⟩
    have hx_pos : ∀ i : Fin 2, 0 < x.1 i := fun i ↦ by fin_cases i <;> simp [x, ha, hb]
    have hupd0 : ∀ m : ℕ, (⟨Function.update x.1 0 m, atMostOneZero_update hx_pos 0 m⟩ :
        LatticeCoords 2) = ⟨![m, b], atMostOneZero_pair (Or.inr hb)⟩ := by
      intro m; ext j; fin_cases j <;> simp [x]
    have hupd1 : ∀ m : ℕ, (⟨Function.update x.1 1 m, atMostOneZero_update hx_pos 1 m⟩ :
        LatticeCoords 2) = ⟨![a, m], atMostOneZero_pair (Or.inl ha)⟩ := by
      intro m; ext j; fin_cases j <;> simp [x]
    rw [ForestNimPos.isP_iff]
    constructor
    · intro hall
      have hmove0 : ∀ m < a, ¬ ((endNimWorld c hc).posOf
          ⟨![m, b], atMostOneZero_pair (Or.inr hb)⟩).IsP := by
        intro m hm
        refine hall _ (((endNimWorld c hc).adj_posOf_iff_of_pos hx_pos).mpr
          ⟨0, m, by simpa [x] using hm, ?_⟩)
        rw [hupd0]
      have hmove1 : ∀ m < b, ¬ ((endNimWorld c hc).posOf
          ⟨![a, m], atMostOneZero_pair (Or.inl ha)⟩).IsP := by
        intro m hm
        refine hall _ (((endNimWorld c hc).adj_posOf_iff_of_pos hx_pos).mpr
          ⟨1, m, by simpa [x] using hm, ?_⟩)
        rw [hupd1]
      have hac : a ≠ c := fun h ↦ hmove1 0 hb ((isP_endNimWorld_zero_right_iff hc ha).mpr h)
      have hbc : b ≠ c := fun h ↦ hmove0 0 ha ((isP_endNimWorld_zero_left_iff hc hb).mpr h)
      refine ⟨?_, hac⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hmove1 a hlt ((ih (a + a) (by omega) a a rfl ha ha).mpr ⟨rfl, hac⟩))
      · rfl
      · have heq_pos : (⟨![b, b], atMostOneZero_pair (Or.inr hb)⟩ : LatticeCoords 2) =
            ⟨![b, b], atMostOneZero_pair (Or.inl hb)⟩ := rfl
        exact False.elim (hmove0 b hgt
          (heq_pos ▸ (ih (b + b) (by omega) b b rfl hb hb).mpr ⟨rfl, hbc⟩))
    · rintro ⟨rfl, hac⟩ q hadj
      obtain ⟨i, m, hm, rfl⟩ := ((endNimWorld c hc).adj_posOf_iff_of_pos hx_pos).mp hadj
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · rw [hupd0]
        have hm' : m < a := by simpa [x] using hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [isP_endNimWorld_zero_left_iff hc ha]; exact hac
        · have heq_pos : (⟨![m, a], atMostOneZero_pair (Or.inr ha)⟩ : LatticeCoords 2) =
              ⟨![m, a], atMostOneZero_pair (Or.inl hm0)⟩ := rfl
          rw [heq_pos, ih (m + a) (by omega) m a rfl hm0 ha]
          omega
      · rw [hupd1]
        have hm' : m < a := by simpa [x] using hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [isP_endNimWorld_zero_right_iff hc ha]; exact hac
        · rw [ih (a + m) (by omega) a m rfl ha hm0]
          omega

/-! ### 3. Tripod Nim World, Leaf-Permutation Symmetry, and Exterior Reduction -/

private lemma subsingleton_neighborSet_starGraph_option_iff (u : Option (Fin 3)) :
    ((SimpleGraph.starGraph (none : Option (Fin 3))).neighborSet u).Subsingleton ↔
      ∃ i : Fin 3, u = some i := by
  cases u with
  | none =>
    simp only [reduceCtorEq, exists_false, iff_false]
    intro hsub
    have h0 : (some 0 : Option (Fin 3)) ∈
        (SimpleGraph.starGraph (none : Option (Fin 3))).neighborSet none := by
      simp [SimpleGraph.starGraph_adj]
    have h1 : (some 1 : Option (Fin 3)) ∈
        (SimpleGraph.starGraph (none : Option (Fin 3))).neighborSet none := by
      simp [SimpleGraph.starGraph_adj]
    exact absurd (hsub h0 h1) (by decide)
  | some i =>
    refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ a ha b hb ↦ ?_⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at ha hb
    have han : a = none := ha.2.resolve_left (by simp)
    have hbn : b = none := hb.2.resolve_left (by simp)
    exact han.trans hbn.symm

/-- The 3-dimensional **Tripod Nim world** on `SimpleGraph.starGraph (none : Option (Fin 3))` with
central stack size `c > 0` at `none` and leaf stacks at `some 0`, `some 1`, `some 2`. -/
def tripodWorld (c : ℕ) (hc : 0 < c) : NimWorld (Option (Fin 3)) 3 where
  graph := SimpleGraph.starGraph none
  acyclic := SimpleGraph.isAcyclic_starGraph none
  innerSize _ := c
  innerSize_pos _ _ := hc
  leafEquiv :=
    { toFun := fun i ↦
        ⟨some i, (subsingleton_neighborSet_starGraph_option_iff (some i)).mpr ⟨i, rfl⟩⟩
      invFun := fun u ↦ match h : u.1 with
        | some i => i
        | none => False.elim (by
            obtain ⟨i, hi⟩ := (subsingleton_neighborSet_starGraph_option_iff u.1).mp u.2
            exact absurd (h.symm.trans hi) (by simp))
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        obtain ⟨i, rfl⟩ := (subsingleton_neighborSet_starGraph_option_iff u).mp hu
        rfl }

@[simp]
theorem tripodWorld_graph (c : ℕ) (hc : 0 < c) :
    (tripodWorld c hc).graph = SimpleGraph.starGraph none := by rfl

@[simp]
theorem tripodWorld_innerSize (c : ℕ) (hc : 0 < c) (u : Option (Fin 3)) :
    (tripodWorld c hc).innerSize u = c := by rfl

/-- `tripodWorld c hc` is a connected Tree Nim world. -/
theorem tripodWorld_isTreeWorld (c : ℕ) (hc : 0 < c) : (tripodWorld c hc).IsTreeWorld := by
  rw [NimWorld.isTreeWorld_iff, tripodWorld_graph]
  exact SimpleGraph.isTree_starGraph none

@[simp]
theorem tripodWorld_leaf (c : ℕ) (hc : 0 < c) (i : Fin 3) :
    (tripodWorld c hc).leaf i = some i := by
  rw [NimWorld.leaf_def]; rfl

@[simp]
theorem tripodWorld_sizeFn_some (c : ℕ) (hc : 0 < c) (x : Fin 3 → ℕ) (i : Fin 3) :
    (tripodWorld c hc).sizeFn x (some i) = x i := by
  simpa using (tripodWorld c hc).sizeFn_leaf x i

@[simp]
theorem tripodWorld_sizeFn_none (c : ℕ) (hc : 0 < c) (x : Fin 3 → ℕ) :
    (tripodWorld c hc).sizeFn x none = c := by
  have hnone : ¬ ((tripodWorld c hc).graph.neighborSet none).Subsingleton := by
    change ¬ ((SimpleGraph.starGraph (none : Option (Fin 3))).neighborSet none).Subsingleton
    rw [subsingleton_neighborSet_starGraph_option_iff]
    simp
  rw [NimWorld.sizeFn_of_not_subsingleton _ _ hnone]
  rfl

theorem tripodWorld_posOf_size_some (c : ℕ) (hc : 0 < c) (x : LatticeCoords 3) (i : Fin 3) :
    ((tripodWorld c hc).posOf x).size (some i) = x.1 i := by
  simp

theorem tripodWorld_posOf_size_none (c : ℕ) (hc : 0 < c) (x : LatticeCoords 3) :
    ((tripodWorld c hc).posOf x).size none = c := by
  simp

private def optionPermEmb (σ : Equiv.Perm (Fin 3)) : Option (Fin 3) ↪ Option (Fin 3) where
  toFun
    | none => none
    | some i => some (σ.symm i)
  inj' a b h := by
    cases a <;> cases b <;> simp_all

@[simp]
private lemma optionPermEmb_none (σ : Equiv.Perm (Fin 3)) :
    optionPermEmb σ none = none := rfl

@[simp]
private lemma optionPermEmb_some (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    optionPermEmb σ (some i) = some (σ.symm i) := rfl

/-- Permuting the three leaf coordinates of `tripodWorld c hc` by `σ : Equiv.Perm (Fin 3)`
preserves normal-play P-positions. -/
theorem tripodWorld_posOf_perm_isP_iff (c : ℕ) (hc : 0 < c) (x : LatticeCoords 3)
    (σ : Equiv.Perm (Fin 3)) :
    ((tripodWorld c hc).posOf ⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩).IsP ↔
      ((tripodWorld c hc).posOf x).IsP := by
  let e := optionPermEmb σ
  suffices hmap : ((tripodWorld c hc).posOf x).mapEmbedding e =
      (tripodWorld c hc).posOf ⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩ by
    rw [← hmap, ForestNimPos.isP_mapEmbedding_iff]
  ext u v
  · cases u with
    | none =>
      have h1 : (((tripodWorld c hc).posOf x).mapEmbedding e).size none =
          ((tripodWorld c hc).posOf x).size none :=
        ForestNimPos.mapEmbedding_size_apply e _ none
      rw [h1, tripodWorld_posOf_size_none, tripodWorld_posOf_size_none]
    | some i =>
      have he : e (some (σ i)) = some i := by simp [e]
      have h1 : (((tripodWorld c hc).posOf x).mapEmbedding e).size (some i) =
          ((tripodWorld c hc).posOf x).size (some (σ i)) := by
        rw [← he]; exact ForestNimPos.mapEmbedding_size_apply e _ (some (σ i))
      rw [h1, tripodWorld_posOf_size_some, tripodWorld_posOf_size_some]; rfl
  · rw [ForestNimPos.mapEmbedding_graph]
    by_cases hx_pos : ∀ i : Fin 3, 0 < x.1 i
    · have hxσ_pos : ∀ i : Fin 3, 0 < (x.1 ∘ σ) i := fun i ↦ hx_pos (σ i)
      rw [(tripodWorld c hc).posOf_graph_of_pos hx_pos,
        (tripodWorld c hc).posOf_graph_of_pos hxσ_pos]
      change ((SimpleGraph.starGraph none).map e).Adj u v ↔
        (SimpleGraph.starGraph none).Adj u v
      constructor
      · rintro ⟨_, a, b, hab, rfl, rfl⟩
        rw [SimpleGraph.starGraph_adj] at hab ⊢
        refine ⟨e.injective.ne hab.1, ?_⟩
        rcases hab.2 with rfl | rfl <;> simp [e]
      · intro huv
        let inv : Option (Fin 3) → Option (Fin 3) := fun z ↦ z.map σ
        have hinv : ∀ z, e (inv z) = z := fun z ↦ by cases z <;> simp [e, inv]
        have hne_inv : inv u ≠ inv v := fun h ↦
          ((SimpleGraph.starGraph none).ne_of_adj huv) (by rw [← hinv u, ← hinv v, h])
        refine ⟨(SimpleGraph.starGraph none).ne_of_adj huv, inv u, inv v, ?_, hinv u, hinv v⟩
        rw [SimpleGraph.starGraph_adj] at huv ⊢
        refine ⟨hne_inv, ?_⟩
        rcases huv.2 with rfl | rfl <;> simp [inv]
    · push Not at hx_pos
      obtain ⟨i₀, hi₀⟩ := hx_pos
      have hxi₀ : x.1 i₀ = 0 := Nat.eq_zero_of_le_zero hi₀
      have hxσ : (x.1 ∘ σ) (σ.symm i₀) = 0 := by simp [hxi₀]
      have hg1 := (tripodWorld c hc).posOf_graph_of_eq_zero (x := x) hxi₀
      have hg2 := (tripodWorld c hc).posOf_graph_of_eq_zero
        (x := ⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩) hxσ
      rw [hg1, hg2, tripodWorld_leaf, tripodWorld_leaf]
      change (((SimpleGraph.starGraph none).deleteIncidenceSet (some i₀)).map e).Adj u v ↔
        ((SimpleGraph.starGraph none).deleteIncidenceSet (some (σ.symm i₀))).Adj u v
      constructor
      · rintro ⟨_, a, b, hab, rfl, rfl⟩
        rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj] at hab ⊢
        refine ⟨⟨e.injective.ne hab.1.1, ?_⟩, ?_, ?_⟩
        · rcases hab.1.2 with rfl | rfl <;> simp [e]
        · intro h; apply hab.2.1; cases a <;> simp_all [e]
        · intro h; apply hab.2.2; cases b <;> simp_all [e]
      · intro huv
        rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj] at huv
        let inv : Option (Fin 3) → Option (Fin 3) := fun z ↦ z.map σ
        have hinv : ∀ z, e (inv z) = z := fun z ↦ by cases z <;> simp [e, inv]
        have hne_inv : inv u ≠ inv v := fun h ↦ huv.1.1 (by rw [← hinv u, ← hinv v, h])
        refine ⟨huv.1.1, inv u, inv v, ?_, hinv u, hinv v⟩
        rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj]
        refine ⟨⟨hne_inv, ?_⟩, ?_, ?_⟩
        · rcases huv.1.2 with rfl | rfl <;> simp [inv]
        · intro h
          cases u with
          | none => simp [inv] at h
          | some k =>
            have hk : σ k = i₀ := Option.some.inj h
            exact huv.2.1 (congrArg some (by rw [← hk, Equiv.symm_apply_apply]))
        · intro h
          cases v with
          | none => simp [inv] at h
          | some k =>
            have hk : σ k = i₀ := Option.some.inj h
            exact huv.2.2 (congrArg some (by rw [← hk, Equiv.symm_apply_apply]))

private def endToTripodFn : Fin 3 → Option (Fin 3)
  | 0 => some 0
  | 1 => none
  | 2 => some 1

private def endToTripodEmb : Fin 3 ↪ Option (Fin 3) where
  toFun := endToTripodFn
  inj' u v huv := by fin_cases u <;> fin_cases v <;> simp_all [endToTripodFn]

@[simp] private lemma endToTripodEmb_zero : endToTripodEmb 0 = some 0 := rfl
@[simp] private lemma endToTripodEmb_one : endToTripodEmb 1 = none := rfl
@[simp] private lemma endToTripodEmb_two : endToTripodEmb 2 = some 1 := rfl

/-- Exterior P-position characterization of `tripodWorld c hc` when the third leaf is `0`
(`0 < a, b`), proved by exact embedding reduction to `endNimWorld c hc`. -/
theorem isP_tripodWorld_zero_third_iff {c a b : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ((tripodWorld c hc).posOf ⟨![a, b, 0], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩).IsP ↔
      a = b ∧ a ≠ c := by
  let xEnd : LatticeCoords 2 := ⟨![a, b], atMostOneZero_pair (Or.inl ha)⟩
  let xTri : LatticeCoords 3 := ⟨![a, b, 0], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
  suffices hmap : ((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb =
      (tripodWorld c hc).posOf xTri by
    rw [← hmap, ForestNimPos.isP_mapEmbedding_iff, isP_endNimWorld_iff hc ha hb]
  ext u v
  · cases u with
    | none =>
      have h1 : (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size none =
          ((endNimWorld c hc).posOf xEnd).size 1 :=
        ForestNimPos.mapEmbedding_size_apply endToTripodEmb _ 1
      rw [h1, endNimWorld_posOf_size_one, tripodWorld_posOf_size_none]
    | some i =>
      fin_cases i
      · change (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size (some 0) =
          ((tripodWorld c hc).posOf xTri).size (some 0)
        have h1 : (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size (some 0) =
            ((endNimWorld c hc).posOf xEnd).size 0 :=
          ForestNimPos.mapEmbedding_size_apply endToTripodEmb _ 0
        rw [h1, endNimWorld_posOf_size_zero, tripodWorld_posOf_size_some]
        rfl
      · change (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size (some 1) =
          ((tripodWorld c hc).posOf xTri).size (some 1)
        have h1 : (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size (some 1) =
            ((endNimWorld c hc).posOf xEnd).size 2 :=
          ForestNimPos.mapEmbedding_size_apply endToTripodEmb _ 2
        rw [h1, endNimWorld_posOf_size_two, tripodWorld_posOf_size_some]
        rfl
      · change (((endNimWorld c hc).posOf xEnd).mapEmbedding endToTripodEmb).size (some 2) =
          ((tripodWorld c hc).posOf xTri).size (some 2)
        have hnot : (some 2 : Option (Fin 3)) ∉ Set.range endToTripodEmb := by
          rintro ⟨j, hj⟩
          fin_cases j <;> exact absurd hj (by decide)
        rw [ForestNimPos.mapEmbedding_size, Finsupp.embDomain_of_notMem_range _ _ _ hnot,
          tripodWorld_posOf_size_some]
        rfl
  · rw [ForestNimPos.mapEmbedding_graph,
      (endNimWorld c hc).posOf_graph_of_pos (fun i ↦ by fin_cases i <;> simp [xEnd, ha, hb]),
      (tripodWorld c hc).posOf_graph_of_eq_zero (x := xTri) (i := 2) rfl, tripodWorld_leaf]
    change ((SimpleGraph.pathGraph 3).map endToTripodEmb).Adj u v ↔
      ((SimpleGraph.starGraph none).deleteIncidenceSet (some 2)).Adj u v
    constructor
    · rintro ⟨_, i, j, hij, rfl, rfl⟩
      rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
        simp_all [SimpleGraph.pathGraph_adj]
    · intro huv
      rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj] at huv
      cases u with
      | none =>
        cases v with
        | none => exact (huv.1.1 rfl).elim
        | some j =>
          fin_cases j
          · exact ⟨by decide, 1, 0, by decide, rfl, rfl⟩
          · exact ⟨by decide, 1, 2, by decide, rfl, rfl⟩
          · exact (huv.2.2 rfl).elim
      | some i =>
        cases v with
        | none =>
          fin_cases i
          · exact ⟨by decide, 0, 1, by decide, rfl, rfl⟩
          · exact ⟨by decide, 2, 1, by decide, rfl, rfl⟩
          · exact (huv.2.1 rfl).elim
        | some j =>
          rcases huv.1.2 with h | h <;> simp at h

/-- Exterior P-position characterization of `tripodWorld c hc` when the second leaf is `0`
(`0 < a, b`). -/
theorem isP_tripodWorld_zero_second_iff {c a b : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ((tripodWorld c hc).posOf ⟨![a, 0, b], atMostOneZero_triple (Or.inr (Or.inl ⟨ha, hb⟩))⟩).IsP ↔
      a = b ∧ a ≠ c := by
  let x : LatticeCoords 3 := ⟨![a, b, 0], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have heq : (⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩ : LatticeCoords 3) =
      ⟨![a, 0, b], atMostOneZero_triple (Or.inr (Or.inl ⟨ha, hb⟩))⟩ := by
    ext i; fin_cases i <;> rfl
  rw [← heq, tripodWorld_posOf_perm_isP_iff, isP_tripodWorld_zero_third_iff hc ha hb]

/-- Exterior P-position characterization of `tripodWorld c hc` when the first leaf is `0`
(`0 < a, b`). -/
theorem isP_tripodWorld_zero_first_iff {c a b : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ((tripodWorld c hc).posOf ⟨![0, a, b], atMostOneZero_triple (Or.inr (Or.inr ⟨ha, hb⟩))⟩).IsP ↔
      a = b ∧ a ≠ c := by
  let x : LatticeCoords 3 := ⟨![a, b, 0], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  have heq : (⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩ : LatticeCoords 3) =
      ⟨![0, a, b], atMostOneZero_triple (Or.inr (Or.inr ⟨ha, hb⟩))⟩ := by
    ext i; fin_cases i <;> rfl
  rw [← heq, tripodWorld_posOf_perm_isP_iff, isP_tripodWorld_zero_third_iff hc ha hb]

/-! ### 4. Definition 6.1, Remarks 6.1–6.2, and Equivalence with `tripodMexArray` -/

/-- Lattice ray along axis `2` with fixed positive leaf sizes `a > 0` and `b > 0` at `0` and `1`. -/
def tripodLatticeRay {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : LatticeRay 3 where
  axis := 2
  coords := ![a, b, 0]
  coords_axis := rfl
  coords_pos j hj := by fin_cases j <;> simp_all

@[simp]
theorem tripodLatticeRay_axis {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (tripodLatticeRay ha hb).axis = 2 := by rfl

@[simp]
theorem tripodLatticeRay_point {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    (tripodLatticeRay ha hb).point d =
      ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩ := by
  ext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
  · rw [(tripodLatticeRay ha hb).point_apply_of_ne (by simp)]; rfl
  · rw [(tripodLatticeRay ha hb).point_apply_of_ne (by simp)]; rfl
  · exact (tripodLatticeRay ha hb).point_apply_axis d

/-- **Definition 6.1 (ray)**: the ray of Tripod Nim positions with center `c > 0` and fixed
positive leaf sizes `a > 0`, `b > 0`, together with the 3-stack End-Nim base `(a, c, b)`. -/
noncomputable def tripodRay (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ForestRay (Option (Fin 3)) :=
  (tripodWorld c hc).rayOf (tripodLatticeRay ha hb)

@[simp]
theorem tripodRay_seq (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    (tripodRay c hc ha hb).seq d =
      (tripodWorld c hc).posOf ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩ := by
  rw [tripodRay, NimWorld.rayOf_seq, tripodLatticeRay_point]

/-- **Definition 6.1 ($C_c(a, b)$)**: P-completion of `tripodRay c hc ha hb` for positive `a, b`. -/
noncomputable def tripodCompletionPos (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ℕ :=
  (tripodRay c hc ha hb).pCompletion

theorem tripodCompletionPos_def (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodCompletionPos c hc ha hb = (tripodRay c hc ha hb).pCompletion := by rfl

/-- `tripodCompletionPos c hc ha hb = d` iff `(c, (a, b, d))` (or End-Nim `(a, c, b)` at `d = 0`)
is a normal-play P-position. -/
theorem tripodCompletionPos_eq_iff_isP (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (d : ℕ) :
    tripodCompletionPos c hc ha hb = d ↔
      ((tripodWorld c hc).posOf ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩).IsP := by
  rw [tripodCompletionPos_def, eq_comm, ← ForestRay.isP_seq_iff_eq_pCompletion, tripodRay_seq]

/-- **Remark 6.1 (symmetry)**: `C_c(a, b) = C_c(b, a)` for positive `a, b`, proved directly from
leaf-permutation symmetry of `tripodWorld`. -/
theorem tripodCompletionPos_comm (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodCompletionPos c hc ha hb = tripodCompletionPos c hc hb ha := by
  symm
  rw [tripodCompletionPos_eq_iff_isP]
  set d := tripodCompletionPos c hc ha hb
  have hd : ((tripodWorld c hc).posOf ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩).IsP :=
    (tripodCompletionPos_eq_iff_isP c hc ha hb d).mp rfl
  let x : LatticeCoords 3 := ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have heq : (⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩ : LatticeCoords 3) =
      ⟨![b, a, d], atMostOneZero_triple (Or.inl ⟨hb, ha⟩)⟩ := by
    ext i; fin_cases i <;> rfl
  rwa [← heq, tripodWorld_posOf_perm_isP_iff]

/-- **Remark 6.1 (3-cycle locator property)**: for positive `a, b, d`,
`C_c(a, b) = d ↔ C_c(b, d) = a`, proved directly from leaf-permutation symmetry of `tripodWorld`. -/
theorem tripodCompletionPos_eq_iff_cycle (c : ℕ) (hc : 0 < c) {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    tripodCompletionPos c hc ha hb = d ↔ tripodCompletionPos c hc hb hd = a := by
  rw [tripodCompletionPos_eq_iff_isP, tripodCompletionPos_eq_iff_isP]
  let x : LatticeCoords 3 := ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 1 2)
  have heq : (⟨x.1 ∘ σ, atMostOneZero_comp_perm x.2 σ⟩ : LatticeCoords 3) =
      ⟨![b, d, a], atMostOneZero_triple (Or.inl ⟨hb, hd⟩)⟩ := by
    ext i; fin_cases i <;> rfl
  rw [← heq, tripodWorld_posOf_perm_isP_iff]

/-- **Remark 6.2**: totalized extension of $C_c(a, b)$ to all `(a, b) : ℕ × ℕ`, extending
`tripodCompletionPos` by `C_c(0, 0) = c` and `C_c(0, n) = C_c(n, 0) = 0` if `n = c` else `n` for
`n > 0`. -/
noncomputable def tripodCompletion (c : ℕ) (hc : 0 < c) (a b : ℕ) : ℕ :=
  if ha : 0 < a then
    if hb : 0 < b then tripodCompletionPos c hc ha hb
    else if a = c then 0 else a
  else if 0 < b then
    if b = c then 0 else b
  else c

@[simp]
theorem tripodCompletion_zero_zero (c : ℕ) (hc : 0 < c) :
    tripodCompletion c hc 0 0 = c := by
  simp [tripodCompletion]

@[simp]
theorem tripodCompletion_zero_left (c : ℕ) (hc : 0 < c) {b : ℕ} (hb : 0 < b) :
    tripodCompletion c hc 0 b = if b = c then 0 else b := by
  simp [tripodCompletion, hb]

@[simp]
theorem tripodCompletion_zero_right (c : ℕ) (hc : 0 < c) {a : ℕ} (ha : 0 < a) :
    tripodCompletion c hc a 0 = if a = c then 0 else a := by
  simp [tripodCompletion, ha]

@[simp]
theorem tripodCompletion_of_pos (c : ℕ) (hc : 0 < c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tripodCompletion c hc a b = tripodCompletionPos c hc ha hb := by
  simp [tripodCompletion, ha, hb]

/-- **Section 6 Main Theorem**: the Tripod Nim P-completion function `tripodCompletion c hc`
coincides everywhere on `ℕ × ℕ` with the recursive two-dimensional minimal-excluded-value array
`tripodMexArray c`. -/
theorem tripodCompletion_eq_tripodMexArray (c : ℕ) (hc : 0 < c) (a b : ℕ) :
    tripodCompletion c hc a b = tripodMexArray c a b := by
  suffices ∀ s a b : ℕ, a + b = s → tripodCompletion c hc a b = tripodMexArray c a b from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · simp [hb]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [ha]
      · rw [tripodCompletion_of_pos c hc ha hb]
        generalize hd_def : tripodCompletionPos c hc ha hb = d
        have hd_isP : ((tripodWorld c hc).posOf
            ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩).IsP :=
          (tripodCompletionPos_eq_iff_isP c hc ha hb d).mp hd_def
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · obtain ⟨rfl, hac⟩ := (isP_tripodWorld_zero_third_iff hc ha hb).mp hd_isP
          exact ((tripodMexArray_diag_eq_zero_iff hc ha).mpr hac).symm
        · symm
          rw [tripodMexArray_eq_iff c ha hb]
          let x : LatticeCoords 3 := ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
          have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by fin_cases i <;> simp [x, ha, hb, hd]
          refine ⟨fun a' ha' hmex ↦ ?_, fun b' hb' hmex ↦ ?_, fun d' hd' ↦ ?_⟩
          · rw [← ih (a' + b) (by omega) a' b rfl] at hmex
            have hadj : (forestNimDigraph (Option (Fin 3))).Adj ((tripodWorld c hc).posOf x)
                ((tripodWorld c hc).posOf
                  ⟨![a', b, d], atMostOneZero_triple (Or.inr (Or.inr ⟨hb, hd⟩))⟩) := by
              rw [(tripodWorld c hc).adj_posOf_iff_of_pos hx_pos]
              refine ⟨0, a', by simpa [x] using ha', congrArg (tripodWorld c hc).posOf ?_⟩
              ext j; fin_cases j <;> simp [x]
            have hnotP := ForestNimPos.isP_iff.mp hd_isP _ hadj
            rcases Nat.eq_zero_or_pos a' with rfl | ha'0
            · rw [tripodCompletion_zero_left c hc hb] at hmex
              rw [isP_tripodWorld_zero_first_iff hc hb hd] at hnotP
              split_ifs at hmex with hbc
              · omega
              · exact hnotP ⟨hmex, hbc⟩
            · rw [tripodCompletion_of_pos c hc ha'0 hb, tripodCompletionPos_eq_iff_isP] at hmex
              exact hnotP hmex
          · rw [← ih (a + b') (by omega) a b' rfl] at hmex
            have hadj : (forestNimDigraph (Option (Fin 3))).Adj ((tripodWorld c hc).posOf x)
                ((tripodWorld c hc).posOf
                  ⟨![a, b', d], atMostOneZero_triple (Or.inr (Or.inl ⟨ha, hd⟩))⟩) := by
              rw [(tripodWorld c hc).adj_posOf_iff_of_pos hx_pos]
              refine ⟨1, b', by simpa [x] using hb', congrArg (tripodWorld c hc).posOf ?_⟩
              ext j; fin_cases j <;> simp [x]
            have hnotP := ForestNimPos.isP_iff.mp hd_isP _ hadj
            rcases Nat.eq_zero_or_pos b' with rfl | hb'0
            · rw [tripodCompletion_zero_right c hc ha] at hmex
              rw [isP_tripodWorld_zero_second_iff hc ha hd] at hnotP
              split_ifs at hmex with hac
              · omega
              · exact hnotP ⟨hmex, hac⟩
            · rw [tripodCompletion_of_pos c hc ha hb'0, tripodCompletionPos_eq_iff_isP] at hmex
              exact hnotP hmex
          · rcases Nat.eq_zero_or_pos d' with rfl | hd'0
            · have hnot0 : ¬ ((tripodWorld c hc).posOf
                  ⟨![a, b, 0], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩).IsP := by
                rw [← tripodCompletionPos_eq_iff_isP c hc ha hb 0, hd_def]; omega
              rw [isP_tripodWorld_zero_third_iff hc ha hb] at hnot0
              by_cases hac : a = c
              · subst hac; exact Or.inr ⟨0, hb, by simp [ha]⟩
              · by_cases hbc : b = c
                · subst hbc; exact Or.inl ⟨0, ha, by simp [hb]⟩
                · rcases lt_trichotomy a b with hlt | heq | hgt
                  · exact Or.inr ⟨a, hlt, (tripodMexArray_diag_eq_zero_iff hc ha).mpr hac⟩
                  · exact (hnot0 ⟨heq, hac⟩).elim
                  · exact Or.inl ⟨b, hgt, (tripodMexArray_diag_eq_zero_iff hc hb).mpr hbc⟩
            · let y : LatticeCoords 3 := ⟨![a, b, d'], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩
              have hy_pos : ∀ i : Fin 3, 0 < y.1 i := fun i ↦ by
                fin_cases i <;> simp [y, ha, hb, hd'0]
              have hy_notP : ¬ ((tripodWorld c hc).posOf y).IsP := by
                rw [← tripodCompletionPos_eq_iff_isP c hc ha hb d', hd_def]; omega
              obtain ⟨q, hadj, hqP⟩ :=
                ForestNimPos.isN_iff.mp (ForestNimPos.isN_iff_not_isP.mpr hy_notP)
              obtain ⟨i, m, hm, rfl⟩ :=
                ((tripodWorld c hc).adj_posOf_iff_of_pos hy_pos).mp hadj
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
              · have hm' : m < a := by simpa [y] using hm
                have hq_eq : (⟨Function.update y.1 0 m, atMostOneZero_update hy_pos 0 m⟩ :
                    LatticeCoords 3) =
                    ⟨![m, b, d'], atMostOneZero_triple (Or.inr (Or.inr ⟨hb, hd'0⟩))⟩ := by
                  ext j; fin_cases j <;> simp [y]
                rw [hq_eq] at hqP
                refine Or.inl ⟨m, hm', ?_⟩
                rw [← ih (m + b) (by omega) m b rfl]
                rcases Nat.eq_zero_or_pos m with rfl | hm0
                · obtain ⟨rfl, hbc⟩ := (isP_tripodWorld_zero_first_iff hc hb hd'0).mp hqP
                  simp [hb, hbc]
                · rw [tripodCompletion_of_pos c hc hm0 hb, tripodCompletionPos_eq_iff_isP]
                  exact hqP
              · have hm' : m < b := by simpa [y] using hm
                have hq_eq : (⟨Function.update y.1 1 m, atMostOneZero_update hy_pos 1 m⟩ :
                    LatticeCoords 3) =
                    ⟨![a, m, d'], atMostOneZero_triple (Or.inr (Or.inl ⟨ha, hd'0⟩))⟩ := by
                  ext j; fin_cases j <;> simp [y]
                rw [hq_eq] at hqP
                refine Or.inr ⟨m, hm', ?_⟩
                rw [← ih (a + m) (by omega) a m rfl]
                rcases Nat.eq_zero_or_pos m with rfl | hm0
                · obtain ⟨rfl, hac⟩ := (isP_tripodWorld_zero_second_iff hc ha hd'0).mp hqP
                  simp [ha, hac]
                · rw [tripodCompletion_of_pos c hc ha hm0, tripodCompletionPos_eq_iff_isP]
                  exact hqP
              · have hm' : m < d' := by simpa [y] using hm
                have hq_eq : (⟨Function.update y.1 2 m, atMostOneZero_update hy_pos 2 m⟩ :
                    LatticeCoords 3) =
                    ⟨![a, b, m], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩ := by
                  ext j; fin_cases j <;> simp [y]
                rw [hq_eq, ← tripodCompletionPos_eq_iff_isP c hc ha hb m, hd_def] at hqP
                omega

/-- Value-by-value greedy column-unshadowed placement rule for `tripodMexArray`: for `0 < c`,
row `0 < a`, column `0 < b`, and value `d` not already appearing at `(a, 0)`, `C_c(a, b) = d` if
and only if `b` is the least positive column not occupied by any `d' < d` in row `a` and not
containing `d` strictly above row `a`. -/
theorem tripodMexArray_eq_iff_least_available {c a b d : ℕ} (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (ha0 : tripodMexArray c a 0 ≠ d) :
    tripodMexArray c a b = d ↔
      (∀ d' < d, tripodMexArray c a b ≠ d') ∧
      (∀ a' < a, tripodMexArray c a' b ≠ d) ∧
      ∀ b', 0 < b' → b' < b →
        ¬ ((∀ d' < d, tripodMexArray c a b' ≠ d') ∧
          (∀ a' < a, tripodMexArray c a' b' ≠ d)) := by
  have fwd : ∀ b₀ : ℕ, 0 < b₀ → tripodMexArray c a b₀ = d →
      (∀ d' < d, tripodMexArray c a b₀ ≠ d') ∧
      (∀ a' < a, tripodMexArray c a' b₀ ≠ d) ∧
      ∀ b', 0 < b' → b' < b₀ →
        ¬ ((∀ d' < d, tripodMexArray c a b' ≠ d') ∧
          (∀ a' < a, tripodMexArray c a' b' ≠ d)) := by
    intro b₀ hb₀ heq
    refine ⟨fun d' hd' h ↦ by omega,
      fun a' ha' h ↦ tripodMexArray_ne_of_lt_left hc ha' (h.trans heq.symm),
      fun b' hb'pos hb'lt ⟨hge, hcol⟩ ↦ ?_⟩
    set w := tripodMexArray c a b' with hw
    have hwd : d < w := by
      have hne : w ≠ d := heq ▸ tripodMexArray_ne_of_lt_right hc hb'lt
      have hle : d ≤ w := by
        by_contra hlt
        exact hge w (by omega) hw.symm
      omega
    rcases ((tripodMexArray_eq_iff c ha hb'pos).mp hw.symm).2.2 d hwd with
      ⟨a', ha', ha'd⟩ | ⟨b'', hb'', hb''d⟩
    · exact hcol a' ha' ha'd
    · exact tripodMexArray_ne_of_lt_right hc (lt_trans hb'' hb'lt) (hb''d.trans heq.symm)
  refine ⟨fwd b hb, fun h ↦ ?_⟩
  obtain ⟨b₀, hb₀_eq⟩ := (bijective_tripodMexArray_row hc a).2 d
  have hb₀_pos : 0 < b₀ := Nat.pos_of_ne_zero fun h0 ↦ ha0 (h0 ▸ hb₀_eq)
  have h₀ := fwd b₀ hb₀_pos hb₀_eq
  rcases lt_trichotomy b b₀ with hlt | rfl | hgt
  · exact (h₀.2.2 b hb hlt ⟨h.1, h.2.1⟩).elim
  · exact hb₀_eq
  · exact (h.2.2 b₀ hb₀_pos hgt ⟨h₀.1, h₀.2.1⟩).elim

/-- Value-by-value greedy column-unshadowed placement rule for `tripodCompletion`: for `0 < c`,
row `0 < a`, column `0 < b`, and value `d` not already appearing at `(a, 0)`,
`tripodCompletion c hc a b = d` if and only if `b` is the least positive column not occupied by
any `d' < d` in row `a` and not containing `d` strictly above row `a`. -/
theorem tripodCompletion_eq_iff_least_available {c a b d : ℕ} (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (ha0 : tripodCompletion c hc a 0 ≠ d) :
    tripodCompletion c hc a b = d ↔
      (∀ d' < d, tripodCompletion c hc a b ≠ d') ∧
      (∀ a' < a, tripodCompletion c hc a' b ≠ d) ∧
      ∀ b', 0 < b' → b' < b →
        ¬ ((∀ d' < d, tripodCompletion c hc a b' ≠ d') ∧
          (∀ a' < a, tripodCompletion c hc a' b' ≠ d)) := by
  simp_rw [tripodCompletion_eq_tripodMexArray] at ha0 ⊢
  exact tripodMexArray_eq_iff_least_available hc ha hb ha0

/-- Interior P-position characterization of Tripod Nim via `tripodMexArray`: for `c, a, b, d > 0`,
the Tripod Nim position `(c, (a, b, d))` is a P-position iff `tripodMexArray c a b = d`. -/
theorem isP_tripodWorld_pos_iff {c a b d : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ((tripodWorld c hc).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [ha, hb, hd])⟩).IsP ↔
      tripodMexArray c a b = d := by
  have heq : (⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [ha, hb, hd])⟩ :
      LatticeCoords 3) = ⟨![a, b, d], atMostOneZero_triple (Or.inl ⟨ha, hb⟩)⟩ := rfl
  rw [heq, ← tripodCompletion_eq_tripodMexArray c hc a b, tripodCompletion_of_pos c hc ha hb,
    tripodCompletionPos_eq_iff_isP]

/-- Symmetry on extended `tripodCompletion`:
`tripodCompletion c hc a b = tripodCompletion c hc b a`. -/
theorem tripodCompletion_comm (c : ℕ) (hc : 0 < c) (a b : ℕ) :
    tripodCompletion c hc a b = tripodCompletion c hc b a := by
  rw [tripodCompletion_eq_tripodMexArray, tripodCompletion_eq_tripodMexArray, tripodMexArray_comm]

/-- 3-cycle locator property on extended `tripodCompletion`:
`tripodCompletion c hc a b = d ↔ tripodCompletion c hc b d = a`. -/
theorem tripodCompletion_eq_iff_cycle (c : ℕ) (hc : 0 < c) (a b d : ℕ) :
    tripodCompletion c hc a b = d ↔ tripodCompletion c hc b d = a := by
  rw [tripodCompletion_eq_tripodMexArray, tripodCompletion_eq_tripodMexArray,
    tripodMexArray_eq_iff_cycle hc]

private lemma tripodMexArray_six_one_six : tripodMexArray 6 1 6 = 6 := by
  rw [tripodMexArray_eq_iff 6 (by decide) (by decide)]
  refine ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_, fun d' hd' ↦ ?_⟩
  · have ha'0 : a' = 0 := by omega
    subst ha'0; simp
  · rw [tripodMexArray_eq_xor_of_lt (by decide) hb' (Or.inl (by decide))]
    revert hb'; decide +revert
  · rcases eq_or_lt_of_le (show 0 ≤ d' by omega) with rfl | hd'0
    · exact Or.inl ⟨0, by decide, by simp⟩
    · have hx6 : 1 ^^^ d' < 6 := by revert hd' hd'0; decide +revert
      refine Or.inr ⟨1 ^^^ d', hx6, ?_⟩
      rw [tripodMexArray_eq_xor_of_lt (by decide) hx6 (Or.inl (by decide)),
        Nat.xor_xor_cancel_left]

private lemma tripodMexArray_six_one_seven : tripodMexArray 6 1 7 = 8 := by
  rw [tripodMexArray_eq_iff 6 (by decide) (by decide)]
  refine ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_, fun d' hd' ↦ ?_⟩
  · have ha'0 : a' = 0 := by omega
    subst ha'0; simp
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb') with hb6 | rfl
    · rw [tripodMexArray_eq_xor_of_lt (by decide) hb6 (Or.inl (by decide))]
      revert hb6; decide +revert
    · rw [tripodMexArray_six_one_six]; decide
  · by_cases hd6 : d' < 6
    · have hx6 : 1 ^^^ d' < 6 := by revert hd6; decide +revert
      refine Or.inr ⟨1 ^^^ d', by omega, ?_⟩
      rw [tripodMexArray_eq_xor_of_lt (by decide) hx6 (Or.inl (by decide)),
        Nat.xor_xor_cancel_left]
    · rcases (show d' = 6 ∨ d' = 7 by omega) with rfl | rfl
      · exact Or.inr ⟨6, by decide, tripodMexArray_six_one_six⟩
      · exact Or.inl ⟨0, by decide, by simp⟩

/-- **Example 6.1** (`main.tex`, lines 723–725): the Tripod Nim position `(6, (1, 7, 8))` with
center `6` and leaf stacks `1, 7, 8` is a normal-play P-position. -/
theorem isP_tripodWorld_six_one_seven_eight :
    ((tripodWorld 6 (by decide)).posOf
      ⟨![1, 7, 8], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> decide)⟩).IsP := by
  rw [isP_tripodWorld_pos_iff (by decide) (by decide) (by decide) (by decide)]
  exact tripodMexArray_six_one_seven

end Papers.arxiv_2401_07943
