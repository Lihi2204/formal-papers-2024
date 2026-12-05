module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Papers.arxiv_2405_13363.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2405_13363.MinimalDigraphs
import Papers.arxiv_2405_13363.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Components and Interval `(2, 2)`-CCE Graphs (`arXiv:2405.13363v1`, Sections 1 and 4)

Concrete acyclic `(2, 2)`-digraph realizations `layeredCycleDigraph`, `d5Digraph`, and
`d6Digraph`, non-realizability of `cycleGraph 3` despite satisfying `ValidTwoTwoCCECondition`,
minimal-component/order cycle-family bounds (`thm:cycle_component`), and the sharp seven-component
interval threshold (`thm:interval`) from Choi, Chu, and Kim, *"Competition-common enemy graphs of
degree-bounded digraphs"* (`arXiv:2405.13363v1`), inside `namespace Papers.arxiv_2405_13363`,
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph PaperLib.Combinatorics.IntervalGraph

section WitnessesAndCycleRealizers

/-- Three-layer `3 * ℓ`-vertex acyclic `(2, 2)`-digraph whose CCE graph is `C_ℓ ∪ 2ℓ P_1`. -/
def layeredCycleDigraph (ℓ : ℕ) : Digraph (Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ) where
  Adj a b := match a, b with
    | .inl i, .inr (.inl j) => j.val = i.val ∨ j.val = (i.val + 1) % ℓ
    | .inr (.inl i), .inr (.inr j) => (j.val + 1) % ℓ = i.val ∨ j.val = i.val
    | _, _ => False

lemma layeredCycleDigraph_def (ℓ : ℕ) :
    layeredCycleDigraph ℓ = ⟨fun a b ↦ match a, b with
      | .inl i, .inr (.inl j) => j.val = i.val ∨ j.val = (i.val + 1) % ℓ
      | .inr (.inl i), .inr (.inr j) => (j.val + 1) % ℓ = i.val ∨ j.val = i.val
      | _, _ => False⟩ := by
  rw [layeredCycleDigraph]
  apply congrArg Digraph.mk
  funext a b
  rcases a with i | (i | i) <;> rcases b with j | (j | j) <;> rfl

@[simp, grind =] theorem layeredCycleDigraph_adj (ℓ : ℕ) (a b : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ) :
    (layeredCycleDigraph ℓ).Adj a b ↔ match a, b with
      | .inl i, .inr (.inl j) => j.val = i.val ∨ j.val = (i.val + 1) % ℓ
      | .inr (.inl i), .inr (.inr j) => (j.val + 1) % ℓ = i.val ∨ j.val = i.val
      | _, _ => False := by
  rw [layeredCycleDigraph]
  rcases a with i | (i | i) <;> rcases b with j | (j | j) <;> rfl

private lemma layeredCycleDigraph_adj_inl_inr_inl {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (i j : Fin ℓ) :
    (layeredCycleDigraph ℓ).Adj (.inl i) (.inr (.inl j)) ↔ j = i ∨ j = i + 1 := by
  rw [layeredCycleDigraph_adj]
  have h1 : (1 : ℕ) < ℓ := by omega
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt h1]

private lemma layeredCycleDigraph_adj_inr_inl_inr {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (i j : Fin ℓ) :
    (layeredCycleDigraph ℓ).Adj (.inr (.inl i)) (.inr (.inr j)) ↔ j + 1 = i ∨ j = i := by
  rw [layeredCycleDigraph_adj]
  have h1 : (1 : ℕ) < ℓ := by omega
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt h1]

private def layeredRank {ℓ : ℕ} : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private lemma layeredRank_lt_of_adj {ℓ : ℕ} {a b : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ}
    (h : (layeredCycleDigraph ℓ).Adj a b) : layeredRank a < layeredRank b := by
  rw [layeredCycleDigraph_adj] at h
  cases a with
  | inl _ => cases b with | inl _ => exact h.elim | inr b => cases b <;> simp [layeredRank]
  | inr a => cases a with
    | inl _ => cases b with | inl _ => exact h.elim | inr b => cases b with
      | inl _ => exact h.elim
      | inr _ => simp [layeredRank]
    | inr _ => exact h.elim

/-- `layeredCycleDigraph ℓ` is acyclic and `(2, 2)`-degree-bounded for every `ℓ ≥ 3`. -/
theorem layeredCycleDigraph_isAcyclicDegreeBounded {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (layeredCycleDigraph ℓ).IsAcyclicDegreeBounded 2 2 := by
  have : NeZero ℓ := ⟨by omega⟩
  have hacyc : (layeredCycleDigraph ℓ).IsAcyclic := by
    intro v hv
    have hlt : ∀ {a b}, Relation.TransGen (layeredCycleDigraph ℓ).Adj a b →
        layeredRank a < layeredRank b := by
      intro a b hab
      induction hab with
      | single h => exact layeredRank_lt_of_adj h
      | tail _ h ih => exact ih.trans (layeredRank_lt_of_adj h)
    exact lt_irrefl _ (hlt hv)
  refine Digraph.isAcyclicDegreeBounded_iff.mpr
    ⟨hacyc, Digraph.isDegreeBounded_iff.mpr
      ⟨hacyc.isLoopless, fun v ↦ ⟨Set.toFinite _, ?_, Set.toFinite _, ?_⟩⟩⟩
  · rcases v with i | (j | j)
    · have heq : (layeredCycleDigraph ℓ).inNeighborSet (.inl i) = ∅ := by
        ext x; rcases x with _ | (_ | _) <;> simp
      rw [heq, Set.ncard_empty]; omega
    · have heq : (layeredCycleDigraph ℓ).inNeighborSet (.inr (.inl j)) =
          {.inl j, .inl (j - 1)} := by
        ext x; rcases x with i | (_ | _)
        · rw [Digraph.mem_inNeighborSet_iff, layeredCycleDigraph_adj_inl_inr_inl (by omega)]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
          exact or_congr eq_comm (by rw [eq_sub_iff_add_eq, eq_comm])
        all_goals simp
      rw [heq]; exact (Set.ncard_insert_le _ _).trans (by simp)
    · have heq : (layeredCycleDigraph ℓ).inNeighborSet (.inr (.inr j)) =
          {.inr (.inl (j + 1)), .inr (.inl j)} := by
        ext x; rcases x with _ | (i | _)
        · simp
        · rw [Digraph.mem_inNeighborSet_iff, layeredCycleDigraph_adj_inr_inl_inr (by omega)]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, Sum.inl.injEq]
          exact or_congr eq_comm eq_comm
        · simp
      rw [heq]; exact (Set.ncard_insert_le _ _).trans (by simp)
  · rcases v with i | (i | i)
    · have heq : (layeredCycleDigraph ℓ).outNeighborSet (.inl i) =
          {.inr (.inl i), .inr (.inl (i + 1))} := by
        ext x; rcases x with _ | (j | _)
        · simp
        · rw [Digraph.mem_outNeighborSet_iff, layeredCycleDigraph_adj_inl_inr_inl (by omega)]; simp
        · simp
      rw [heq]; exact (Set.ncard_insert_le _ _).trans (by simp)
    · have heq : (layeredCycleDigraph ℓ).outNeighborSet (.inr (.inl i)) =
          {.inr (.inr (i - 1)), .inr (.inr i)} := by
        ext x; rcases x with _ | (_ | j)
        · simp
        · simp
        · rw [Digraph.mem_outNeighborSet_iff, layeredCycleDigraph_adj_inr_inl_inr (by omega)]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
          exact or_congr eq_sub_iff_add_eq.symm .rfl
      rw [heq]; exact (Set.ncard_insert_le _ _).trans (by simp)
    · have heq : (layeredCycleDigraph ℓ).outNeighborSet (.inr (.inr i)) = ∅ := by
        ext x; rcases x with _ | (_ | _) <;> simp
      rw [heq, Set.ncard_empty]; omega

private def layeredVertexEquiv (ℓ : ℕ) : Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ ≃ Fin ℓ ⊕ Fin (2 * ℓ) where
  toFun
    | .inr (.inl i) => .inl i
    | .inl i => .inr ⟨i.val, by omega⟩
    | .inr (.inr i) => .inr ⟨ℓ + i.val, by omega⟩
  invFun
    | .inl i => .inr (.inl i)
    | .inr k => if h : k.val < ℓ then .inl ⟨k.val, h⟩
      else .inr (.inr ⟨k.val - ℓ, by omega⟩)
  left_inv x := by rcases x with i | (i | i) <;> simp
  right_inv x := by
    rcases x with i | k
    · rfl
    · by_cases h : k.val < ℓ <;> simp [h, Fin.ext_iff]; omega

/-- The CCE graph of `layeredCycleDigraph ℓ` (`ℓ ≥ 3`) is isomorphic to
`cycleGraph ℓ ⊕g (⊥ : SimpleGraph (Fin (2 * ℓ)))`. -/
theorem layeredCycleDigraph_cceGraph_iso {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Nonempty ((layeredCycleDigraph ℓ).cceGraph ≃g
      cycleGraph ℓ ⊕g (⊥ : SimpleGraph (Fin (2 * ℓ)))) := by
  have : NeZero ℓ := ⟨by omega⟩
  have h10 : (1 : Fin ℓ) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at hv
  have hsrc : ∀ i : Fin ℓ, (layeredCycleDigraph ℓ).IsSource (.inl i) := fun i x hx ↦ by
    rw [layeredCycleDigraph_adj] at hx
    rcases x with _ | (_ | _) <;> exact hx.elim
  have hsnk : ∀ i : Fin ℓ, (layeredCycleDigraph ℓ).IsSink (.inr (.inr i)) := fun i x hx ↦ by
    rw [layeredCycleDigraph_adj] at hx
    rcases x with _ | (_ | _) <;> exact hx.elim
  refine ⟨⟨layeredVertexEquiv ℓ, fun {a b} ↦ ?_⟩⟩
  rcases a with i | (i | i) <;> rcases b with j | (j | j) <;>
    simp only [layeredVertexEquiv, Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.bot_adj]
  · exact ⟨False.elim, fun h ↦ (hsrc i).not_adj_cceGraph _ h⟩
  · exact ⟨False.elim, fun h ↦ (hsrc i).not_adj_cceGraph _ h⟩
  · exact ⟨False.elim, fun h ↦ (hsrc i).not_adj_cceGraph _ h⟩
  · exact ⟨False.elim, fun h ↦ (hsrc j).not_adj_cceGraph _ h.symm⟩
  · constructor
    · intro hadj
      refine (Digraph.cceGraph_adj _ _ _).mpr ?_
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · refine ⟨fun h ↦ h10 (by simpa using (Sum.inl.inj (Sum.inr.inj h)).symm),
          ⟨.inr (.inr i),
            (layeredCycleDigraph_adj_inr_inl_inr (by omega) i i).mpr (.inr rfl),
            (layeredCycleDigraph_adj_inr_inl_inr (by omega) (i + 1) i).mpr (.inl rfl)⟩,
          ⟨.inl i,
            (layeredCycleDigraph_adj_inl_inr_inl (by omega) i i).mpr (.inl rfl),
            (layeredCycleDigraph_adj_inl_inr_inl (by omega) i (i + 1)).mpr (.inr rfl)⟩⟩
      · refine ⟨fun h ↦ h10 (by simpa using Sum.inl.inj (Sum.inr.inj h)),
          ⟨.inr (.inr j),
            (layeredCycleDigraph_adj_inr_inl_inr (by omega) (j + 1) j).mpr (.inl rfl),
            (layeredCycleDigraph_adj_inr_inl_inr (by omega) j j).mpr (.inr rfl)⟩,
          ⟨.inl j,
            (layeredCycleDigraph_adj_inl_inr_inl (by omega) j (j + 1)).mpr (.inr rfl),
            (layeredCycleDigraph_adj_inl_inr_inl (by omega) j j).mpr (.inl rfl)⟩⟩
    · intro hadj
      obtain ⟨hne, _, x, hxi, hxj⟩ := (Digraph.cceGraph_adj _ _ _).mp hadj
      have hne' : i ≠ j := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h)
      cases x with
      | inl k =>
        rw [layeredCycleDigraph_adj_inl_inr_inl (by omega)] at hxi hxj
        rcases hxi with rfl | rfl <;> rcases hxj with rfl | rfl
        · exact absurd rfl hne'
        · exact TauCeti.cycleGraph_adj_add_one hℓ _
        · exact (TauCeti.cycleGraph_adj_add_one hℓ _).symm
        · exact absurd rfl hne'
      | inr x =>
        rw [layeredCycleDigraph_adj] at hxi
        cases x <;> exact hxi.elim
  · exact ⟨False.elim, fun h ↦ (hsnk j).not_adj_cceGraph _ h.symm⟩
  · exact ⟨False.elim, fun h ↦ (hsnk i).not_adj_cceGraph _ h⟩
  · exact ⟨False.elim, fun h ↦ (hsnk i).not_adj_cceGraph _ h⟩
  · exact ⟨False.elim, fun h ↦ (hsnk i).not_adj_cceGraph _ h⟩

/-- The `9`-vertex acyclic `(2, 2)`-digraph `D_5` from Section 4 (`fig:interval`), with
`0..2 = x_1..x_3`, `3..5 = v_1..v_3`, and `6..8 = u_1..u_3`. -/
def d5Digraph : Digraph (Fin 9) where
  Adj u v := (match u.val, v.val with
    | 0, 3 | 0, 4 | 1, 4 | 1, 5 | 2, 5 | 2, 3 => true
    | 3, 8 | 3, 6 | 4, 6 | 4, 7 | 5, 7 | 5, 8 => true
    | _, _ => false) = true

lemma d5Digraph_def : d5Digraph = ⟨fun u v ↦ (match u.val, v.val with
    | 0, 3 | 0, 4 | 1, 4 | 1, 5 | 2, 5 | 2, 3 => true
    | 3, 8 | 3, 6 | 4, 6 | 4, 7 | 5, 7 | 5, 8 => true
    | _, _ => false) = true⟩ := by
  rw [d5Digraph]
  apply congrArg Digraph.mk
  funext u v
  fin_cases u <;> fin_cases v <;> rfl

@[simp, grind =] theorem d5Digraph_adj (u v : Fin 9) :
    d5Digraph.Adj u v ↔ (match u.val, v.val with
      | 0, 3 | 0, 4 | 1, 4 | 1, 5 | 2, 5 | 2, 3 => true
      | 3, 8 | 3, 6 | 4, 6 | 4, 7 | 5, 7 | 5, 8 => true
      | _, _ => false) = true := by
  rw [d5Digraph]
  fin_cases u <;> fin_cases v <;> rfl

instance instDecidableRelD5DigraphAdj : DecidableRel d5Digraph.Adj := fun u v ↦
  decidable_of_iff _ (d5Digraph_adj u v).symm

private def fin9LayerEquiv : Fin 9 ≃ Fin 3 ⊕ Fin 3 ⊕ Fin 3 where
  toFun i := if h3 : i.val < 3 then .inl ⟨i.val, h3⟩
    else if h6 : i.val < 6 then .inr (.inl ⟨i.val - 3, by omega⟩)
    else .inr (.inr ⟨i.val - 6, by omega⟩)
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr (.inl i) => ⟨i.val + 3, by omega⟩
    | .inr (.inr i) => ⟨i.val + 6, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | (i | i)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private def d5Digraph_iso_layered : d5Digraph.Iso (layeredCycleDigraph 3) where
  toEquiv := fin9LayerEquiv
  map_rel_iff' {u v} := by
    rw [d5Digraph_adj, layeredCycleDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [fin9LayerEquiv]

/-- `d5Digraph` is acyclic and `(2, 2)`-degree-bounded. -/
theorem d5Digraph_isAcyclicDegreeBounded : d5Digraph.IsAcyclicDegreeBounded 2 2 :=
  (d5Digraph_iso_layered.isAcyclicDegreeBounded_iff).mpr
    (layeredCycleDigraph_isAcyclicDegreeBounded le_rfl)

/-- The CCE graph of `d5Digraph` is isomorphic to `cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))`. -/
theorem d5Digraph_cceGraph_iso :
    Nonempty (d5Digraph.cceGraph ≃g cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))) :=
  let ⟨φ⟩ := layeredCycleDigraph_cceGraph_iso le_rfl
  ⟨d5Digraph_iso_layered.cceGraph.trans φ⟩

/-- The `11`-vertex acyclic `(2, 2)`-digraph `D_6` from Section 4 (`fig:interval`), with
`0..2 = x_1..x_3`, `3..6 = v_1..v_4`, `7 = w`, and `8..10 = u_1..u_3`. -/
def d6Digraph : Digraph (Fin 11) where
  Adj u v := (match u.val, v.val with
    | 0, 3 | 0, 4 | 1, 3 | 1, 6 | 2, 5 | 2, 6 => true
    | 3, 7 | 3, 8 | 6, 7 | 6, 10 => true
    | 7, 4 | 7, 5 => true
    | 4, 8 | 4, 9 | 5, 9 | 5, 10 => true
    | _, _ => false) = true

lemma d6Digraph_def : d6Digraph = ⟨fun u v ↦ (match u.val, v.val with
    | 0, 3 | 0, 4 | 1, 3 | 1, 6 | 2, 5 | 2, 6 => true
    | 3, 7 | 3, 8 | 6, 7 | 6, 10 => true
    | 7, 4 | 7, 5 => true
    | 4, 8 | 4, 9 | 5, 9 | 5, 10 => true
    | _, _ => false) = true⟩ := by
  rw [d6Digraph]
  apply congrArg Digraph.mk
  funext u v
  fin_cases u <;> fin_cases v <;> rfl

@[simp, grind =] theorem d6Digraph_adj (u v : Fin 11) :
    d6Digraph.Adj u v ↔ (match u.val, v.val with
      | 0, 3 | 0, 4 | 1, 3 | 1, 6 | 2, 5 | 2, 6 => true
      | 3, 7 | 3, 8 | 6, 7 | 6, 10 => true
      | 7, 4 | 7, 5 => true
      | 4, 8 | 4, 9 | 5, 9 | 5, 10 => true
      | _, _ => false) = true := by
  rw [d6Digraph]
  fin_cases u <;> fin_cases v <;> rfl

instance instDecidableRelD6DigraphAdj : DecidableRel d6Digraph.Adj := fun u v ↦
  decidable_of_iff _ (d6Digraph_adj u v).symm

private def d6Rank (u : Fin 11) : ℕ :=
  match u.val with
  | 0 | 1 | 2 => 0
  | 3 | 6 => 1
  | 7 => 2
  | 4 | 5 => 3
  | _ => 4

/-- `d6Digraph` is acyclic and `(2, 2)`-degree-bounded. -/
theorem d6Digraph_isAcyclicDegreeBounded : d6Digraph.IsAcyclicDegreeBounded 2 2 := by
  have hrank : ∀ u v : Fin 11, d6Digraph.Adj u v → d6Rank u < d6Rank v := by
    intro u v h
    rw [d6Digraph_adj] at h
    revert u v h
    decide
  have hacyc : d6Digraph.IsAcyclic := by
    intro v hv
    have hlt : ∀ {a b : Fin 11}, Relation.TransGen d6Digraph.Adj a b →
        d6Rank a < d6Rank b := by
      intro a b hab
      induction hab with
      | single h => exact hrank _ _ h
      | tail _ h ih => exact ih.trans (hrank _ _ h)
    exact lt_irrefl _ (hlt hv)
  refine Digraph.isAcyclicDegreeBounded_iff.mpr
    ⟨hacyc, Digraph.isDegreeBounded_iff_degree.mpr ⟨hacyc.isLoopless, fun v ↦ ?_⟩⟩
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  simp only [d6Digraph_adj]
  revert v
  decide

private def d6VertexEquiv : Fin 11 ≃ Fin 4 ⊕ Fin 7 where
  toFun x := match x.val with
    | 3 => .inl 0 | 4 => .inl 1 | 5 => .inl 2 | 6 => .inl 3
    | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 7 => .inr 3
    | 8 => .inr 4 | 9 => .inr 5 | _ => .inr 6
  invFun
    | .inl i => match i.val with | 0 => 3 | 1 => 4 | 2 => 5 | _ => 6
    | .inr j => match j.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 7 | 4 => 8 | 5 => 9 | _ => 10
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private def c4BotAdjBool (x y : Fin 4 ⊕ Fin 7) : Bool :=
  match x, y with
  | .inl i, .inl j => decide (i - j = 1 ∨ j - i = 1)
  | _, _ => false

private lemma c4Bot_adj_iff (x y : Fin 4 ⊕ Fin 7) :
    (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 7))).Adj x y ↔ c4BotAdjBool x y = true := by
  cases x with
  | inl i => cases y with
    | inl j => simp [c4BotAdjBool, SimpleGraph.sum_adj, SimpleGraph.cycleGraph_adj (n := 2)]
    | inr j => simp [c4BotAdjBool, SimpleGraph.sum_adj]
  | inr i => cases y with
    | inl j => simp [c4BotAdjBool, SimpleGraph.sum_adj]
    | inr j => simp [c4BotAdjBool, SimpleGraph.sum_adj]

/-- The CCE graph of `d6Digraph` is isomorphic to `cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 7))`. -/
theorem d6Digraph_cceGraph_iso :
    Nonempty (d6Digraph.cceGraph ≃g cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 7))) := by
  refine ⟨⟨d6VertexEquiv, fun {u v} ↦ ?_⟩⟩
  rw [Digraph.cceGraph_adj, c4Bot_adj_iff]
  simp only [d6Digraph_adj]
  revert u v
  decide

private lemma componentCount_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    componentCount (cycleGraph n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [componentCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(cycleGraph n).connectedComponentMk 0⟩⟩
  obtain ⟨u, rfl⟩ := c₁.exists_rep
  obtain ⟨v, rfl⟩ := c₂.exists_rep
  exact ConnectedComponent.sound (preconnected_cycleGraph u v)

/-- `d6Digraph.cceGraph` has exactly `8` connected components. -/
theorem d6Digraph_cceGraph_componentCount : componentCount d6Digraph.cceGraph = 8 := by
  obtain ⟨e⟩ := d6Digraph_cceGraph_iso
  rw [Iso.componentCount_eq e, componentCount_sum, componentCount_cycleGraph (by omega),
    componentCount_bot, Nat.card_fin]

/-- `d6Digraph.cceGraph` is not an interval graph (it contains an induced `C_4`). -/
theorem d6Digraph_cceGraph_not_isIntervalGraph : ¬ IsIntervalGraph d6Digraph.cceGraph := by
  obtain ⟨e⟩ := d6Digraph_cceGraph_iso
  rw [PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e, isIntervalGraph_sum_iff]
  exact fun ⟨hc4, _⟩ ↦ not_isIntervalGraph_cycleGraph le_rfl hc4

/-- `cycleGraph 3` satisfies `ValidTwoTwoCCECondition` yet is not an acyclic `(2, 2)`-CCE graph
(Section 1 remark before `thm:interval`). -/
theorem validTwoTwoCCECondition_cycleGraph_three_and_not_isAcyclicCCEGraph :
    ValidTwoTwoCCECondition (cycleGraph 3) ∧ ¬ (cycleGraph 3).IsAcyclicCCEGraph 2 2 := by
  refine ⟨validTwoTwoCCECondition_iff.mpr ⟨pathOrCycleComponents_cycleGraph le_rfl, ?_⟩, ?_⟩
  · intro _ c hc
    exact False.elim (isPathComp_not_isCycleComp c ⟨hc, isCycleComp_cycleGraph le_rfl c⟩)
  · rw [isAcyclicCCEGraph_iff]
    rintro ⟨D, hD, hcce⟩
    obtain ⟨s, hs⟩ := hD.isAcyclic.exists_isSink
    have hadj : D.cceGraph.Adj s (s + 1) := hcce ▸ TauCeti.cycleGraph_adj_add_one le_rfl s
    exact hs.not_adj_cceGraph (s + 1) hadj

end WitnessesAndCycleRealizers

section CycleComponentFamily

variable {V : Type*}

private lemma comp_iso_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    (c : G.ConnectedComponent) : Nonempty (c.toSimpleGraph ≃g G) := by
  obtain ⟨w, rfl⟩ := c.exists_rep
  have hm : ∀ v, v ∈ G.connectedComponentMk w := fun v ↦ ConnectedComponent.eq.mpr (hG v w)
  exact ⟨⟨⟨Subtype.val, fun v ↦ ⟨v, hm v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ .rfl⟩⟩

/-- `G` contains a connected component isomorphic to `cycleGraph ℓ`. -/
def HasCycleCompOfLength (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g cycleGraph ℓ)

lemma hasCycleCompOfLength_def (G : SimpleGraph V) (ℓ : ℕ) :
    HasCycleCompOfLength G ℓ =
      ∃ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g cycleGraph ℓ) := by
  rw [HasCycleCompOfLength]

theorem hasCycleCompOfLength_iff {G : SimpleGraph V} {ℓ : ℕ} :
    HasCycleCompOfLength G ℓ ↔
      ∃ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g cycleGraph ℓ) := by
  rw [HasCycleCompOfLength]

theorem Iso.hasCycleCompOfLength_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (ℓ : ℕ) : HasCycleCompOfLength G ℓ ↔ HasCycleCompOfLength H ℓ := by
  refine ⟨fun ⟨c, ⟨e⟩⟩ ↦ ⟨φ.connectedComponentEquiv c,
      ⟨(Iso.connectedComponentToSimpleGraphIso φ c).symm.trans e⟩⟩,
    fun ⟨c', ⟨e⟩⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := φ.connectedComponentEquiv.surjective c'
  exact ⟨c, ⟨(Iso.connectedComponentToSimpleGraphIso φ c).trans e⟩⟩

/-- Membership in `𝒢_ℓ`, the family of finite `(2, 2)`-CCE graphs containing a `cycleGraph ℓ`
component with the minimum number of connected components (`thm:cycle_component`). -/
def IsInMinCompCycleFamily (ℓ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V ∧ G.IsAcyclicCCEGraph 2 2 ∧ HasCycleCompOfLength G ℓ ∧
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      H.IsAcyclicCCEGraph 2 2 → HasCycleCompOfLength H ℓ →
      componentCount G ≤ componentCount H

lemma isInMinCompCycleFamily_def (ℓ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsInMinCompCycleFamily ℓ G =
      (Finite V ∧ G.IsAcyclicCCEGraph 2 2 ∧ HasCycleCompOfLength G ℓ ∧
        ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
          H.IsAcyclicCCEGraph 2 2 → HasCycleCompOfLength H ℓ →
          componentCount G ≤ componentCount H) := by
  rw [IsInMinCompCycleFamily]

theorem isInMinCompCycleFamily_iff {ℓ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsInMinCompCycleFamily ℓ G ↔
      Finite V ∧ G.IsAcyclicCCEGraph 2 2 ∧ HasCycleCompOfLength G ℓ ∧
        ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
          H.IsAcyclicCCEGraph 2 2 → HasCycleCompOfLength H ℓ →
          componentCount G ≤ componentCount H := by
  rw [IsInMinCompCycleFamily]

theorem IsInMinCompCycleFamily.finite {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsInMinCompCycleFamily ℓ G) : Finite V :=
  (isInMinCompCycleFamily_iff.mp h).1

theorem IsInMinCompCycleFamily.isAcyclicCCEGraph {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsInMinCompCycleFamily ℓ G) : G.IsAcyclicCCEGraph 2 2 :=
  (isInMinCompCycleFamily_iff.mp h).2.1

theorem IsInMinCompCycleFamily.hasCycleCompOfLength {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsInMinCompCycleFamily ℓ G) : HasCycleCompOfLength G ℓ :=
  (isInMinCompCycleFamily_iff.mp h).2.2.1

private noncomputable def isoToFin {W : Type*} [Finite W] (H : SimpleGraph W) :
    Σ m : ℕ, {H' : SimpleGraph (Fin m) // Nonempty (H ≃g H')} :=
  let e := Finite.equivFin W
  ⟨_, H.map e.toEmbedding, ⟨SimpleGraph.Iso.map e H⟩⟩

theorem IsInMinCompCycleFamily.le_componentCount {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsInMinCompCycleFamily ℓ G) {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsAcyclicCCEGraph 2 2) (hc : HasCycleCompOfLength H ℓ) :
    componentCount G ≤ componentCount H := by
  obtain ⟨m, H', ⟨φ⟩⟩ := isoToFin H
  rw [Iso.componentCount_eq φ]
  exact (isInMinCompCycleFamily_iff.mp h).2.2.2 m H' ((φ.isAcyclicCCEGraph_iff).mp hH)
    ((Iso.hasCycleCompOfLength_iff φ ℓ).mp hc)

/-- Minimal-order member `G_ℓ` of `𝒢_ℓ` (`thm:cycle_component`). -/
def IsMinOrderInCycleFamily (ℓ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  IsInMinCompCycleFamily ℓ G ∧
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)), IsInMinCompCycleFamily ℓ H → Nat.card V ≤ m

lemma isMinOrderInCycleFamily_def (ℓ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsMinOrderInCycleFamily ℓ G =
      (IsInMinCompCycleFamily ℓ G ∧
        ∀ (m : ℕ) (H : SimpleGraph (Fin m)), IsInMinCompCycleFamily ℓ H → Nat.card V ≤ m) := by
  rw [IsMinOrderInCycleFamily]

theorem isMinOrderInCycleFamily_iff {ℓ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsMinOrderInCycleFamily ℓ G ↔
      IsInMinCompCycleFamily ℓ G ∧
        ∀ (m : ℕ) (H : SimpleGraph (Fin m)), IsInMinCompCycleFamily ℓ H → Nat.card V ≤ m := by
  rw [IsMinOrderInCycleFamily]

theorem IsMinOrderInCycleFamily.isInMinCompCycleFamily {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsMinOrderInCycleFamily ℓ G) : IsInMinCompCycleFamily ℓ G :=
  (isMinOrderInCycleFamily_iff.mp h).1

theorem IsMinOrderInCycleFamily.card_le {ℓ : ℕ} {G : SimpleGraph V}
    (h : IsMinOrderInCycleFamily ℓ G) {W : Type*} {H : SimpleGraph W}
    (hH : IsInMinCompCycleFamily ℓ H) : Nat.card V ≤ Nat.card W := by
  have : Finite W := hH.finite
  obtain ⟨m, H', ⟨φ⟩⟩ := isoToFin H
  have hcard : Nat.card W = m := by simpa using Nat.card_congr φ.toEquiv
  rw [hcard]
  have hH' : IsInMinCompCycleFamily ℓ H' := by
    refine isInMinCompCycleFamily_iff.mpr
      ⟨inferInstance, (φ.isAcyclicCCEGraph_iff).mp hH.isAcyclicCCEGraph,
        (Iso.hasCycleCompOfLength_iff φ ℓ).mp hH.hasCycleCompOfLength, fun k K hK hcK ↦ ?_⟩
    rw [← Iso.componentCount_eq φ]
    exact (isInMinCompCycleFamily_iff.mp hH).2.2.2 k K hK hcK
  exact (isMinOrderInCycleFamily_iff.mp h).2 m H' hH'

/-- Existence of a minimum-order graph `G_ℓ ∈ 𝒢_ℓ` for every `ℓ ≥ 3`. -/
theorem exists_isMinOrderInCycleFamily {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), IsMinOrderInCycleFamily ℓ G := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨φ₀⟩ := layeredCycleDigraph_cceGraph_iso hℓ
  let H₀ := (layeredCycleDigraph ℓ).cceGraph
  have hH₀_cce : H₀.IsAcyclicCCEGraph 2 2 :=
    isAcyclicCCEGraph_iff.mpr ⟨_, layeredCycleDigraph_isAcyclicDegreeBounded hℓ, rfl⟩
  have hH₀_cyc : HasCycleCompOfLength H₀ ℓ := by
    refine (Iso.hasCycleCompOfLength_iff φ₀ ℓ).mpr ?_
    refine hasCycleCompOfLength_iff.mpr
      ⟨(cycleGraph ℓ ⊕g (⊥ : SimpleGraph (Fin (2 * ℓ)))).connectedComponentMk (.inl 0), ?_⟩
    have hcomp := comp_iso_of_preconnected (preconnected_cycleGraph (n := ℓ))
      ((cycleGraph ℓ).connectedComponentMk 0)
    have hsum := sumConnectedComponentToSimpleGraphIsoLeft (cycleGraph ℓ)
      (⊥ : SimpleGraph (Fin (2 * ℓ))) ((cycleGraph ℓ).connectedComponentMk 0)
    let c₀ := (cycleGraph ℓ).connectedComponentMk (0 : Fin ℓ)
    have hmap : c₀.map (Embedding.sumInl (G := cycleGraph ℓ)
        (H := (⊥ : SimpleGraph (Fin (2 * ℓ))))).toHom =
        (cycleGraph ℓ ⊕g (⊥ : SimpleGraph (Fin (2 * ℓ)))).connectedComponentMk (.inl 0) := by
      simp [c₀]
    rw [← hmap]
    obtain ⟨ec⟩ := hcomp
    exact ⟨hsum.symm.trans ec⟩
  obtain ⟨m₀, K₀, ⟨ψ⟩⟩ := isoToFin H₀
  have hex_k : ∃ k : ℕ, ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      H.IsAcyclicCCEGraph 2 2 ∧ HasCycleCompOfLength H ℓ ∧ componentCount H = k :=
    ⟨componentCount K₀, m₀, K₀, (ψ.isAcyclicCCEGraph_iff).mp hH₀_cce,
      (Iso.hasCycleCompOfLength_iff ψ ℓ).mp hH₀_cyc, rfl⟩
  have hex_m : ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), IsInMinCompCycleFamily ℓ H := by
    obtain ⟨m₁, H₁, h1, h2, h3⟩ := Nat.find_spec hex_k
    refine ⟨m₁, H₁, isInMinCompCycleFamily_iff.mpr ⟨inferInstance, h1, h2, fun m H hH hc ↦ ?_⟩⟩
    rw [h3]
    exact Nat.find_min' hex_k ⟨m, H, hH, hc, rfl⟩
  let mmin := Nat.find hex_m
  obtain ⟨G, hG⟩ := Nat.find_spec hex_m
  refine ⟨mmin, G, isMinOrderInCycleFamily_iff.mpr ⟨hG, fun m H hH ↦ ?_⟩⟩
  rw [Nat.card_fin]
  exact Nat.find_min' hex_m (m := m) ⟨H, hH⟩

/-- Every finite `(2, 2)`-CCE graph containing a cycle of length `ℓ ≥ 3` has at least `2 * ℓ + 3`
vertices (`thm:cycle_component` vertex lower bound via `prop:(2,2)` and `lem:cycle-char`). -/
theorem two_mul_add_three_le_card_of_hasCycleCompOfLength [Finite V] {H : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hH : H.IsAcyclicCCEGraph 2 2) (hc : HasCycleCompOfLength H ℓ) :
    2 * ℓ + 3 ≤ Nat.card V := by
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨D, hD, rfl⟩ := isAcyclicCCEGraph_iff.mp hH
  obtain ⟨c, ⟨e⟩⟩ := hasCycleCompOfLength_iff.mp hc
  let v : Copy (cycleGraph ℓ) D.cceGraph :=
    ⟨⟨fun i ↦ (e.symm i).1, fun {i j} hadj ↦ e.symm.map_rel_iff.mpr hadj⟩,
      fun i j h ↦ e.symm.injective (Subtype.ext h)⟩
  have hdisj : Disjoint (Set.range v) (outBoundary D (Set.range v) ∪ inBoundary D (Set.range v)) :=
    (disjoint_outBoundary D _).union_right (disjoint_inBoundary D _)
  have hcard_v : (Set.range v).ncard = ℓ := by
    have hvinj : Function.Injective (v : Fin ℓ → V) := v.injective
    have hrange : Set.range (v : Fin ℓ → V) = (v : Fin ℓ → V) '' Set.univ := Set.image_univ.symm
    change (Set.range (v : Fin ℓ → V)).ncard = ℓ
    rw [hrange, Set.ncard_image_of_injective Set.univ hvinj, Set.ncard_univ, Nat.card_fin]
  have hcard_b : ℓ + 3 ≤ (outBoundary D (Set.range v) ∪ inBoundary D (Set.range v)).ncard :=
    ncard_outBoundary_union_inBoundary_ge_of_cycleGraph hD hℓ v
  have hfin_v : (Set.range v).Finite := Set.finite_range v
  have hfin_b : (outBoundary D (Set.range v) ∪ inBoundary D (Set.range v)).Finite :=
    Set.toFinite _
  have hunion := Set.ncard_union_eq hdisj hfin_v hfin_b
  have hle : (Set.range v ∪ (outBoundary D (Set.range v) ∪ inBoundary D (Set.range v))).ncard ≤
      Nat.card V := by
    rw [← Set.ncard_univ (α := V)]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

private noncomputable def isoSumUnitOfIsIsolated (G : SimpleGraph V) {x : V}
    (hx : G.IsIsolated x) : G ≃g G.induce {y : V | y ≠ x} ⊕g (⊥ : SimpleGraph Unit) where
  toEquiv :=
    { toFun := fun y ↦ by classical exact if h : y = x then .inr () else .inl ⟨y, h⟩
      invFun := Sum.elim Subtype.val (fun _ ↦ x)
      left_inv := fun y ↦ by dsimp; split_ifs with h <;> simp [h]
      right_inv := by
        rintro (⟨y, hy⟩ | ⟨⟩) <;> dsimp <;> split_ifs with h
        · exact absurd h hy
        · rfl
        · rfl
        · exact absurd rfl h }
  map_rel_iff' {u v} := by
    by_cases hu : u = x <;> by_cases hv : v = x <;>
      simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, SimpleGraph.sum_adj, SimpleGraph.bot_adj,
        SimpleGraph.induce_adj]
    · exact ⟨False.elim, fun h ↦ G.loopless.irrefl x h⟩
    · exact ⟨False.elim, fun h ↦ hx v h⟩
    · exact ⟨False.elim, fun h ↦ hx u h.symm⟩

private lemma componentCount_induce_ne_of_isIsolated [Finite V] (G : SimpleGraph V) {x : V}
    (hx : G.IsIsolated x) :
    componentCount (G.induce {y : V | y ≠ x}) + 1 = componentCount G := by
  have h := Iso.componentCount_eq (isoSumUnitOfIsIsolated G hx)
  rw [componentCount_sum, componentCount_bot, Nat.card_unique] at h
  omega

private lemma hasCycleCompOfLength_induce_ne_of_isIsolated (G : SimpleGraph V) {x : V}
    (hx : G.IsIsolated x) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hc : HasCycleCompOfLength G ℓ) :
    HasCycleCompOfLength (G.induce {y : V | y ≠ x}) ℓ := by
  have h := (Iso.hasCycleCompOfLength_iff (isoSumUnitOfIsIsolated G hx) ℓ).mp hc
  obtain ⟨c, ⟨e⟩⟩ := hasCycleCompOfLength_iff.mp h
  obtain ⟨y, rfl⟩ := (sumConnectedComponentEquiv (G.induce {y : V | y ≠ x})
    (⊥ : SimpleGraph Unit)).symm.surjective c
  cases y with
  | inl c₁ =>
    rw [sumConnectedComponentEquiv_symm_inl] at e
    exact hasCycleCompOfLength_iff.mpr
      ⟨c₁, ⟨(sumConnectedComponentToSimpleGraphIsoLeft _ _ c₁).trans e⟩⟩
  | inr c₂ =>
    exfalso
    rw [sumConnectedComponentEquiv_symm_inr] at e
    have hec := (sumConnectedComponentToSimpleGraphIsoRight _ _ c₂).trans e
    have hcard : Nat.card c₂ = ℓ := by simpa using Nat.card_congr hec.toEquiv
    have htriv : IsTrivialComp c₂ := isTrivialComp_bot c₂
    rw [isTrivialComp_iff_natCard_eq_one] at htriv
    omega

private lemma reachable_deleteEdge_of_ne_comp {G : SimpleGraph V} {w₁ w₂ u v : V}
    (hne : G.connectedComponentMk u ≠ G.connectedComponentMk w₁) (p : G.Walk u v) :
    (G.deleteEdges {s(w₁, w₂)}).Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    have ha : a ≠ w₁ := fun h ↦ hne (ConnectedComponent.eq.mpr (by rw [← h]))
    have hb : G.connectedComponentMk b ≠ G.connectedComponentMk w₁ := by
      rw [← ConnectedComponent.eq.mpr hab.reachable]; exact hne
    have hadj : (G.deleteEdges {s(w₁, w₂)}).Adj a b := by
      rw [deleteEdges_adj]; refine ⟨hab, ?_⟩
      intro hmem
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ha rfl
      · exact hb rfl
    exact hadj.reachable.trans (ih hb)

private lemma deleteEdge_pathComp_structure [Finite V] {G : SimpleGraph V} {w₁ w₂ : V}
    (hadj : G.Adj w₁ w₂) (hpath : IsPathComp (G.connectedComponentMk w₁)) :
    let H₀ := G.deleteEdges {s(w₁, w₂)}
    componentCount H₀ = componentCount G + 1 ∧
      ∀ {ℓ : ℕ}, 3 ≤ ℓ → HasCycleCompOfLength G ℓ → HasCycleCompOfLength H₀ ℓ := by
  classical
  intro H₀
  let cw := G.connectedComponentMk w₁
  obtain ⟨k, hk1, ⟨φ⟩⟩ := isPathComp_iff.mp hpath
  have hw1 : w₁ ∈ cw.supp := ConnectedComponent.connectedComponentMk_mem
  have hw2 : w₂ ∈ cw.supp := cw.mem_supp_of_adj_mem_supp hw1 hadj
  let a₀ := φ ⟨w₁, hw1⟩
  let a₁ := φ ⟨w₂, hw2⟩
  have ha_adj : (pathGraph k).Adj a₀ a₁ := φ.map_rel_iff.mpr hadj
  have ha_step : a₀.val + 1 = a₁.val ∨ a₁.val + 1 = a₀.val := pathGraph_adj.mp ha_adj
  let j : ℕ := min a₀.val a₁.val
  have hj_lt : j + 1 < k := by have := a₀.isLt; have := a₁.isLt; omega
  have hpair_eq : ∀ u v : cw.supp,
      ((u.1 = w₁ ∧ v.1 = w₂) ∨ (u.1 = w₂ ∧ v.1 = w₁)) ↔
        ((φ u).val = j ∧ (φ v).val = j + 1) ∨ ((φ u).val = j + 1 ∧ (φ v).val = j) := by
    intro u v
    have hsub : ∀ {x y : cw.supp}, x.1 = y.1 ↔ (φ x).val = (φ y).val :=
      ⟨fun h ↦ congrArg (Fin.val ∘ φ) (Subtype.ext h),
        fun h ↦ congrArg Subtype.val (φ.injective (Fin.ext h))⟩
    rw [hsub (x := u) (y := ⟨w₁, hw1⟩), hsub (x := v) (y := ⟨w₂, hw2⟩),
      hsub (x := u) (y := ⟨w₂, hw2⟩), hsub (x := v) (y := ⟨w₁, hw1⟩)]
    change ((φ u).val = a₀.val ∧ (φ v).val = a₁.val) ∨
        ((φ u).val = a₁.val ∧ (φ v).val = a₀.val) ↔ _
    rcases ha_step with h01 | h10
    · rw [show a₀.val = j from by omega, show a₁.val = j + 1 from by omega]
    · rw [show a₁.val = j from by omega, show a₀.val = j + 1 from by omega]; tauto
  let splitBool : Fin k → Bool := fun i ↦ decide (i.val ≤ j)
  have hsplit_adj : ∀ {u v : V} (hu : u ∈ cw.supp) (hv : v ∈ cw.supp),
      H₀.Adj u v → splitBool (φ ⟨u, hu⟩) = splitBool (φ ⟨v, hv⟩) := by
    intro u v hu hv huv
    rw [deleteEdges_adj] at huv
    have hstep := pathGraph_adj.mp ((φ.map_rel_iff (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)).mpr huv.1)
    have hnot : ¬ ((φ ⟨u, hu⟩).val = j ∧ (φ ⟨v, hv⟩).val = j + 1) ∧
        ¬ ((φ ⟨u, hu⟩).val = j + 1 ∧ (φ ⟨v, hv⟩).val = j) := by
      have hne := huv.2
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hne
      rw [hpair_eq ⟨u, hu⟩ ⟨v, hv⟩] at hne
      exact not_or.mp hne
    dsimp [splitBool]
    by_cases h1' : (φ ⟨u, hu⟩).val ≤ j <;> by_cases h2' : (φ ⟨v, hv⟩).val ≤ j <;>
      simp only [h1', h2', decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true]
    all_goals rcases hstep with h1 | h2 <;> omega
  have hsplit_reach : ∀ {u v : V} (hu : u ∈ cw.supp) (hv : v ∈ cw.supp),
      H₀.Reachable u v ↔ splitBool (φ ⟨u, hu⟩) = splitBool (φ ⟨v, hv⟩) := by
    intro u v hu hv
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | @cons a b c hab _ ih =>
        have hb : b ∈ cw.supp := cw.mem_supp_of_adj_mem_supp hu (deleteEdges_le _ hab)
        exact (hsplit_adj hu hb hab).trans (ih hb hv)
    · intro hbool
      have hstep_path : ∀ {r : ℕ} (hr1 : r + 1 < k) (hrj : r ≠ j),
          H₀.Adj (φ.symm ⟨r, by omega⟩).1 (φ.symm ⟨r + 1, hr1⟩).1 := by
        intro r hr1 hrj
        rw [deleteEdges_adj]
        refine ⟨φ.symm.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl)), fun hmem ↦ ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rw [hpair_eq (φ.symm ⟨r, by omega⟩) (φ.symm ⟨r + 1, hr1⟩)] at hmem
        simp only [RelIso.apply_symm_apply] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hreach_le : ∀ r ≤ j, ∀ (hr : r < k),
          H₀.Reachable (φ.symm ⟨0, by omega⟩).1 (φ.symm ⟨r, hr⟩).1 := by
        intro r hrj hr
        induction r with
        | zero => exact Reachable.refl _
        | succ m ih => exact (ih (by omega) (by omega)).trans (hstep_path hr (by omega)).reachable
      have hreach_gt : ∀ d : ℕ, ∀ (hd : j + 1 + d < k),
          H₀.Reachable (φ.symm ⟨j + 1, hj_lt⟩).1 (φ.symm ⟨j + 1 + d, hd⟩).1 := by
        intro d hd
        induction d with
        | zero => exact Reachable.refl _
        | succ m ih =>
          have h1 : H₀.Adj (φ.symm ⟨j + 1 + m, by omega⟩).1
              (φ.symm ⟨j + 1 + m + 1, by omega⟩).1 := hstep_path (by omega) (by omega)
          rw [show (⟨j + 1 + m + 1, by omega⟩ : Fin k) = ⟨j + 1 + (m + 1), hd⟩ from rfl] at h1
          exact (ih (by omega)).trans h1.reachable
      by_cases hbu : splitBool (φ ⟨u, hu⟩) = true
      · have hbv : splitBool (φ ⟨v, hv⟩) = true := hbool.symm.trans hbu
        have hru := hreach_le _ (of_decide_eq_true hbu) (φ ⟨u, hu⟩).isLt
        have hrv := hreach_le _ (of_decide_eq_true hbv) (φ ⟨v, hv⟩).isLt
        simp only [Fin.eta, RelIso.symm_apply_apply] at hru hrv
        exact hru.symm.trans hrv
      · have hbu' : splitBool (φ ⟨u, hu⟩) = false := Bool.eq_false_iff.mpr hbu
        have hbv' : splitBool (φ ⟨v, hv⟩) = false := hbool.symm.trans hbu'
        have hlu : j + 1 ≤ (φ ⟨u, hu⟩).val := by have := of_decide_eq_false hbu'; omega
        have hlv : j + 1 ≤ (φ ⟨v, hv⟩).val := by have := of_decide_eq_false hbv'; omega
        have hru := hreach_gt ((φ ⟨u, hu⟩).val - (j + 1)) (by omega)
        have hrv := hreach_gt ((φ ⟨v, hv⟩).val - (j + 1)) (by omega)
        rw [show (⟨j + 1 + ((φ ⟨u, hu⟩).val - (j + 1)), by omega⟩ : Fin k) = φ ⟨u, hu⟩ from
          Fin.ext (by dsimp; omega)] at hru
        rw [show (⟨j + 1 + ((φ ⟨v, hv⟩).val - (j + 1)), by omega⟩ : Fin k) = φ ⟨v, hv⟩ from
          Fin.ext (by dsimp; omega)] at hrv
        simp only [RelIso.symm_apply_apply] at hru hrv
        exact hru.symm.trans hrv
  let eComp : H₀.ConnectedComponent ≃ {c : G.ConnectedComponent // c ≠ cw} ⊕ Bool :=
    { toFun := fun c' ↦
        let u := Quot.out c'
        let c := G.connectedComponentMk u
        if h : c = cw then .inr (splitBool (φ ⟨u, (cw.mem_supp_iff u).mpr h⟩))
        else .inl ⟨c, h⟩
      invFun := Sum.elim (fun c ↦ H₀.connectedComponentMk (Quot.out c.1))
        (fun b ↦ if b then H₀.connectedComponentMk (φ.symm ⟨0, by omega⟩).1
          else H₀.connectedComponentMk (φ.symm ⟨j + 1, hj_lt⟩).1)
      left_inv := fun c' ↦ by
        dsimp; set u := Quot.out c'; set c := G.connectedComponentMk u
        have hc' : c' = H₀.connectedComponentMk u := (Quot.out_eq c').symm
        by_cases h : c = cw
        · rw [dite_eq_left h]; dsimp
          split_ifs with hb
          · rw [hc']; apply ConnectedComponent.sound
            exact (hsplit_reach (φ.symm ⟨0, by omega⟩).2 ((cw.mem_supp_iff u).mpr h)).mpr
              (by rw [φ.apply_symm_apply, hb]; simp [splitBool])
          · rw [hc']; apply ConnectedComponent.sound
            have hbf := Bool.eq_false_iff.mpr hb
            exact (hsplit_reach (φ.symm ⟨j + 1, hj_lt⟩).2 ((cw.mem_supp_iff u).mpr h)).mpr
              (by rw [φ.apply_symm_apply, hbf]; simp [splitBool])
        · rw [dite_eq_right h, hc']; dsimp
          apply ConnectedComponent.sound
          have hreach_g : G.Reachable (Quot.out c) u := ConnectedComponent.exact (Quot.out_eq c)
          exact (reachable_deleteEdge_of_ne_comp (w₁ := w₁) (w₂ := w₂)
            h hreach_g.some.reverse).symm
      right_inv := by
        rintro (⟨c, hc⟩ | b)
        · dsimp; set u := Quot.out (H₀.connectedComponentMk (Quot.out c))
          have hreach_h0 : H₀.Reachable u (Quot.out c) :=
            ConnectedComponent.exact (Quot.out_eq (H₀.connectedComponentMk (Quot.out c)))
          have hceq : G.connectedComponentMk u = c :=
            (ConnectedComponent.eq.mpr (hreach_h0.mono (deleteEdges_le _))).trans (Quot.out_eq c)
          rw [dite_eq_right (by rw [hceq]; exact hc)]
          exact congrArg Sum.inl (Subtype.ext hceq)
        · let r : Fin k := if b then ⟨0, by omega⟩ else ⟨j + 1, hj_lt⟩
          have hbe : (if b = true then H₀.connectedComponentMk (φ.symm ⟨0, by omega⟩).1
              else H₀.connectedComponentMk (φ.symm ⟨j + 1, hj_lt⟩).1) =
              H₀.connectedComponentMk (φ.symm r).1 := by cases b <;> rfl
          dsimp; rw [hbe]
          set u := Quot.out (H₀.connectedComponentMk (φ.symm r).1)
          have hreach_h0 : H₀.Reachable (φ.symm r).1 u :=
            (ConnectedComponent.exact (Quot.out_eq (H₀.connectedComponentMk (φ.symm r).1))).symm
          have hceq : G.connectedComponentMk u = cw :=
            (ConnectedComponent.eq.mpr (hreach_h0.symm.mono (deleteEdges_le _))).trans
              ((cw.mem_supp_iff _).mp (φ.symm r).2)
          have hsb := (hsplit_reach (φ.symm r).2 ((cw.mem_supp_iff u).mpr hceq)).mp hreach_h0
          rw [dite_eq_left hceq]
          apply congrArg Sum.inr
          rw [← hsb]; dsimp [splitBool]; rw [φ.apply_symm_apply]
          cases b <;> simp [r] }
  have eG : G.ConnectedComponent ≃ {c : G.ConnectedComponent // c ≠ cw} ⊕ Unit :=
    { toFun := fun c ↦ if h : c = cw then .inr () else .inl ⟨c, h⟩
      invFun := Sum.elim Subtype.val (fun _ ↦ cw)
      left_inv := fun c ↦ by by_cases h : c = cw <;> simp [h]
      right_inv := by rintro (⟨c, hc⟩ | ⟨⟩) <;> [simp [hc]; simp] }
  have hcomp_eq : componentCount H₀ = componentCount G + 1 := by
    rw [componentCount_def, componentCount_def, Nat.card_congr eComp, Nat.card_congr eG,
      Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_unique (α := Unit)]
  refine ⟨hcomp_eq, fun {ℓ} hℓ hcyc ↦ ?_⟩
  obtain ⟨c₀, ⟨ec⟩⟩ := hasCycleCompOfLength_iff.mp hcyc
  have hne_cw : c₀ ≠ cw := fun heq ↦
    isPathComp_not_isCycleComp cw ⟨hpath, isCycleComp_iff.mpr ⟨ℓ, hℓ, ⟨heq ▸ ec⟩⟩⟩
  let u₀ := Quot.out c₀
  let c₀' := H₀.connectedComponentMk u₀
  have hsupp_eq : c₀'.supp = c₀.supp := by
    ext z
    simp only [ConnectedComponent.mem_supp_iff, c₀']
    refine ⟨fun hr ↦ (ConnectedComponent.eq.mpr
        ((ConnectedComponent.exact hr).mono (deleteEdges_le _))).trans (Quot.out_eq c₀),
      fun hz ↦ ?_⟩
    have hrg : G.Reachable z u₀ := ConnectedComponent.exact (hz.trans (Quot.out_eq c₀).symm)
    have hz_ne : G.connectedComponentMk z ≠ G.connectedComponentMk w₁ := by rw [hz]; exact hne_cw
    exact ConnectedComponent.sound
      (reachable_deleteEdge_of_ne_comp (w₁ := w₁) (w₂ := w₂) hz_ne hrg.some)
  have hadj_eq : ∀ u v : c₀'.supp, H₀.Adj u.1 v.1 ↔ G.Adj u.1 v.1 := by
    intro u v
    rw [deleteEdges_adj]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hmem ↦ ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    have huc : G.connectedComponentMk u.1 = c₀ := (c₀.mem_supp_iff u.1).mp (hsupp_eq ▸ u.2)
    rcases hmem with ⟨huw, _⟩ | ⟨huw, _⟩
    · exact hne_cw (huc.symm.trans (by rw [huw]))
    · exact hne_cw (huc.symm.trans
        (by rw [huw]; exact ConnectedComponent.eq.mpr hadj.symm.reachable))
  let eiso : c₀'.toSimpleGraph ≃g c₀.toSimpleGraph :=
    { toEquiv := Equiv.subtypeEquivRight fun z ↦ by
        change z ∈ c₀'.supp ↔ z ∈ c₀.supp; rw [hsupp_eq]
      map_rel_iff' := fun {u v} ↦ (hadj_eq u v).symm }
  exact hasCycleCompOfLength_iff.mpr ⟨c₀', ⟨eiso.trans ec⟩⟩

private lemma degree_eq_two_of_isCycleComp [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V} (hw : IsCycleComp (G.connectedComponentMk w)) :
    G.degree w = 2 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isCycleComp_iff.mp hw
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let w' : G.connectedComponentMk w := ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
  have : Fintype (G.connectedComponentMk w) := Fintype.ofFinite _
  let : DecidableRel (G.connectedComponentMk w).toSimpleGraph.Adj := Classical.decRel _
  have hdeg_comp : (G.connectedComponentMk w).toSimpleGraph.degree w' = G.degree w := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, (G.connectedComponentMk w).mem_supp_of_adj_mem_supp w'.2 z.2⟩,
          z.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← hdeg_comp, ← e.degree_eq w']
  exact SimpleGraph.cycleGraph_degree_three_le

private lemma sink_on_cycle_and_inDegree_two [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hG : IsMinOrderInCycleFamily ℓ G)
    {x : V} (hx : D.IsSink x) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ D.inNeighborSet x = {w₁, w₂} ∧ G.Adj w₁ w₂ ∧
      IsCycleComp (G.connectedComponentMk w₁) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  have hx_iso : G.IsIsolated x := fun w hadj ↦ hx.not_adj_cceGraph w (hD.cceGraph_eq ▸ hadj)
  have hx_deg0 : G.degree x = 0 := by
    rw [← G.card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ hx_iso w hw⟩
  have hle2 : D.inDegree x ≤ 2 := hD.isAcyclicDegreeBounded.isDegreeBounded.inDegree_le x
  have hne1 : D.inDegree x ≠ 1 := fun h1 ↦ by
    have := (minimal_inDegree_eq_one hD h1).1; omega
  have hne0 : D.inDegree x ≠ 0 := fun h0 ↦ by
    have hx_src : D.IsSource x := Digraph.isSource_iff_inDegree_eq_zero.mpr h0
    let D' := D.induce {y : V | y ≠ x}
    have hD'_cce : D'.cceGraph.IsAcyclicCCEGraph 2 2 :=
      isAcyclicCCEGraph_iff.mpr ⟨D', hD.isAcyclicDegreeBounded.induce _, rfl⟩
    have hcce_eq : D'.cceGraph = G.induce {y : V | y ≠ x} := by
      rw [← hD.cceGraph_eq]
      apply le_antisymm (Digraph.cceGraph_induce_le D _)
      intro u v huv
      obtain ⟨hne, ⟨p, hup, hvp⟩, ⟨q, hqu, hqv⟩⟩ := (Digraph.cceGraph_adj D u.1 v.1).mp huv
      have hp : p ≠ x := fun h ↦ hx_src u.1 (h ▸ hup)
      have hq : q ≠ x := fun h ↦ hx v.1 (h ▸ hqv)
      exact (Digraph.cceGraph_adj D' u v).mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h),
          ⟨⟨p, hp⟩, Digraph.induce_adj.mpr hup, Digraph.induce_adj.mpr hvp⟩,
          ⟨⟨q, hq⟩, Digraph.induce_adj.mpr hqu, Digraph.induce_adj.mpr hqv⟩⟩
    have hlt_comp : componentCount D'.cceGraph < componentCount G := by
      rw [hcce_eq, ← componentCount_induce_ne_of_isIsolated G hx_iso]; omega
    have hcyc' : HasCycleCompOfLength D'.cceGraph ℓ := by
      rw [hcce_eq]
      exact hasCycleCompOfLength_induce_ne_of_isIsolated G hx_iso hℓ
        hG.isInMinCompCycleFamily.hasCycleCompOfLength
    have hle := hG.isInMinCompCycleFamily.le_componentCount hD'_cce hcyc'
    omega
  have hdeg2 : D.inDegree x = 2 := by omega
  rw [Digraph.inDegree_eq_ncard] at hdeg2
  have hfin := hD.isAcyclicDegreeBounded.isDegreeBounded.inNeighborSet_finite x
  have hpos : 0 < (D.inNeighborSet x).ncard := by omega
  obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos hfin).mp hpos
  have hdiff : (D.inNeighborSet x \ {w₁}).ncard + 1 = (D.inNeighborSet x).ncard :=
    Set.ncard_sdiff_singleton_add_one hw₁ hfin
  have hpos2 : 0 < (D.inNeighborSet x \ {w₁}).ncard := by omega
  obtain ⟨w₂, hw₂⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos2
  have hne : w₁ ≠ w₂ := fun h ↦ hw₂.2 h.symm
  have hw₁_adj : D.Adj w₁ x := (Digraph.mem_inNeighborSet_iff).mp hw₁
  have hw₂_adj : D.Adj w₂ x := (Digraph.mem_inNeighborSet_iff).mp hw₂.1
  have hin_eq : D.inNeighborSet x = {w₁, w₂} :=
    inNeighborSet_eq_pair_of_adj hD.isAcyclicDegreeBounded.isDegreeBounded hw₁_adj hw₂_adj hne
  have hadj_w : G.Adj w₁ w₂ := by
    rcases minimal_inDegree_eq_two hD hw₁_adj hw₂_adj hne with h2 | h
    · omega
    · exact h
  have hnot_path : ¬ IsPathComp (G.connectedComponentMk w₁) := by
    intro hpath
    let D' := D.induce {y : V | y ≠ x}
    let H₀ := G.deleteEdges {s(w₁, w₂)}
    have hx_iso' : H₀.IsIsolated x := fun w hw ↦ hx_iso w (deleteEdges_le _ hw)
    have hcce_eq : D'.cceGraph = H₀.induce {y : V | y ≠ x} := by
      ext u v
      rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
      constructor
      · intro huv
        have huvG : G.Adj u.1 v.1 := hD.cceGraph_eq ▸ Digraph.cceGraph_induce_le D _ huv
        refine ⟨huvG, fun hmem ↦ ?_⟩
        obtain ⟨_, ⟨p, hup, hvp⟩, _⟩ := (Digraph.cceGraph_adj D' u v).mp huv
        have hup' : D.Adj u.1 p.1 := Digraph.induce_adj.mp hup
        have hvp' : D.Adj v.1 p.1 := Digraph.induce_adj.mp hvp
        have hp_ne : p.1 ≠ x := p.2
        have htwo_preys : ∀ a b : V, a ≠ b → D.Adj a x → D.Adj b x → D.Adj a p.1 →
            D.Adj b p.1 → False := by
          intro a b hab hax hbx hap hbp
          have hfin_cp : (commonPreys D a b).Finite :=
            (hD.isAcyclicDegreeBounded.isDegreeBounded.outNeighborSet_finite a).subset
              fun _ hz ↦ (mem_commonPreys_iff.mp hz).1
          have hpair : {x, p.1} ⊆ commonPreys D a b := by
            rintro z (rfl | rfl)
            · exact mem_commonPreys_iff.mpr ⟨hax, hbx⟩
            · exact mem_commonPreys_iff.mpr ⟨hap, hbp⟩
          have h2 : 2 ≤ (commonPreys D a b).ncard := by
            rw [← Set.ncard_pair hp_ne.symm]
            exact Set.ncard_le_ncard hpair hfin_cp
          have := minimal_ncard_commonPreys_le_one hD hab
          omega
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htwo_preys u.1 v.1 hne hw₁_adj hw₂_adj hup' hvp'
        · exact htwo_preys v.1 u.1 hne hw₁_adj hw₂_adj hvp' hup'
      · rintro ⟨huvG, hne_edge⟩
        obtain ⟨hne_uv, ⟨p, hup, hvp⟩, ⟨q, hqu, hqv⟩⟩ :=
          (Digraph.cceGraph_adj D u.1 v.1).mp (hD.cceGraph_eq.symm ▸ huvG)
        have hq : q ≠ x := fun h ↦ hx u.1 (h ▸ hqu)
        have hp : p ≠ x := by
          intro hpx
          rw [hpx] at hup hvp
          have hu_in : u.1 ∈ D.inNeighborSet x := (Digraph.mem_inNeighborSet_iff).mpr hup
          have hv_in : v.1 ∈ D.inNeighborSet x := (Digraph.mem_inNeighborSet_iff).mpr hvp
          rw [hin_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in hv_in
          rcases hu_in with hu1 | hu2 <;> rcases hv_in with hv1 | hv2
          · exact hne_uv (hu1.trans hv1.symm)
          · exact hne_edge (by rw [hu1, hv2]; exact rfl)
          · exact hne_edge (by rw [hu2, hv1, Sym2.eq_swap]; exact rfl)
          · exact hne_uv (hu2.trans hv2.symm)
        exact (Digraph.cceGraph_adj D' u v).mpr
          ⟨fun h ↦ hne_uv (congrArg Subtype.val h),
            ⟨⟨p, hp⟩, Digraph.induce_adj.mpr hup, Digraph.induce_adj.mpr hvp⟩,
            ⟨⟨q, hq⟩, Digraph.induce_adj.mpr hqu, Digraph.induce_adj.mpr hqv⟩⟩
    obtain ⟨hcomp_h0, hcyc_h0⟩ := deleteEdge_pathComp_structure hadj_w hpath
    have hcomp_eq : componentCount D'.cceGraph = componentCount G := by
      have h1 := componentCount_induce_ne_of_isIsolated H₀ hx_iso'
      have h2 : componentCount H₀ = componentCount G + 1 := hcomp_h0
      rw [hcce_eq]
      omega
    have hcyc' : HasCycleCompOfLength D'.cceGraph ℓ := by
      rw [hcce_eq]
      exact hasCycleCompOfLength_induce_ne_of_isIsolated H₀ hx_iso' hℓ
        (hcyc_h0 hℓ hG.isInMinCompCycleFamily.hasCycleCompOfLength)
    have hD'_cce : D'.cceGraph.IsAcyclicCCEGraph 2 2 :=
      isAcyclicCCEGraph_iff.mpr ⟨D', hD.isAcyclicDegreeBounded.induce _, rfl⟩
    have hmin_d' : IsInMinCompCycleFamily ℓ D'.cceGraph := by
      refine isInMinCompCycleFamily_iff.mpr ⟨inferInstance, hD'_cce, hcyc', fun m H hH hcH ↦ ?_⟩
      rw [hcomp_eq]
      exact (isInMinCompCycleFamily_iff.mp hG.isInMinCompCycleFamily).2.2.2 m H hH hcH
    have hcard_le := hG.card_le hmin_d'
    have hcard_lt : Nat.card ({y : V | y ≠ x} : Set V) + 1 = Nat.card V := by
      let e : V ≃ ({y : V | y ≠ x} : Set V) ⊕ Unit :=
        { toFun := fun y ↦ if h : y = x then .inr () else .inl ⟨y, h⟩
          invFun := Sum.elim Subtype.val (fun _ ↦ x)
          left_inv := fun y ↦ by dsimp; split_ifs with h <;> simp [h]
          right_inv := by
            rintro (⟨y, hy⟩ | ⟨⟩) <;> dsimp <;> split_ifs with h
            · exact absurd h hy
            · rfl
            · rfl
            · exact absurd rfl h }
      rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique (α := Unit)]
    omega
  have hpc := pathOrCycleComponents_of_isBoundedCCEGraph
    hG.isInMinCompCycleFamily.isAcyclicCCEGraph.isBoundedCCEGraph
  exact ⟨w₁, w₂, hne, hin_eq, hadj_w,
    (pathOrCycleComponents_iff.mp hpc (G.connectedComponentMk w₁)).resolve_left hnot_path⟩

private lemma three_le_sinkCount_of_minimal [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hD : IsMinimalBoundedCCE G D) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hG : IsMinOrderInCycleFamily ℓ G) :
    3 ≤ Nat.card {v : V // D.IsSink v} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdegD := hD.isAcyclicDegreeBounded.isDegreeBounded
  have hpred_out2 : ∀ x y : V, D.IsSink x → D.Adj y x →
      D.outDegree y = 2 ∧ G.degree y = 2 ∧ IsCycleComp (G.connectedComponentMk y) := by
    intro x y hx hyx
    obtain ⟨w₁, w₂, _, hin, hadj_w, hcyc⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hx
    have hy_mem : y ∈ D.inNeighborSet x := (Digraph.mem_inNeighborSet_iff).mpr hyx
    rw [hin, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    have hy_cyc : IsCycleComp (G.connectedComponentMk y) := by
      rcases hy_mem with hy1 | hy2
      · rwa [hy1]
      · have heq : G.connectedComponentMk w₁ = G.connectedComponentMk w₂ :=
          ConnectedComponent.eq.mpr hadj_w.reachable
        rwa [hy2, ← heq]
    have hy_deg : G.degree y = 2 := degree_eq_two_of_isCycleComp hy_cyc
    have hout2 : D.outDegree y = 2 :=
      outDegree_eq_two_of_cceGraph_degree_eq_two hdegD (hD.cceGraph_eq.symm ▸ hy_deg)
    exact ⟨hout2, hy_deg, hy_cyc⟩
  have hne_empty : Nonempty V := by
    obtain ⟨c, ⟨e⟩⟩ := hasCycleCompOfLength_iff.mp hG.isInMinCompCycleFamily.hasCycleCompOfLength
    have : NeZero ℓ := ⟨by omega⟩
    exact ⟨(e.symm 0).1⟩
  obtain ⟨x₁, hx₁⟩ := hD.isAcyclicDegreeBounded.isAcyclic.exists_isSink
  have hex_two : ∃ x₂ : V, D.IsSink x₂ ∧ x₂ ≠ x₁ := by
    by_contra hnone
    push Not at hnone
    obtain ⟨w₁, w₂, _, hin, _, _⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hx₁
    have hw1_ne : w₁ ≠ x₁ := hD.isAcyclicDegreeBounded.isLoopless.ne_of_adj
      (by have : w₁ ∈ ({w₁, w₂} : Set V) := .inl rfl; rwa [← hin] at this)
    let S := {y : V | y ≠ x₁}
    have : Nonempty S := ⟨⟨w₁, hw1_ne⟩⟩
    obtain ⟨u, hu_sink⟩ := (hD.isAcyclicDegreeBounded.isAcyclic.induce S).exists_isSink
    have hu_not : ¬ D.IsSink u.1 := fun h ↦ u.2 (hnone u.1 h)
    simp only [Digraph.isSink_iff, not_forall, not_not] at hu_not
    obtain ⟨z, huz⟩ := hu_not
    have hzx : z = x₁ := by
      by_contra hne
      exact hu_sink ⟨z, hne⟩ (Digraph.induce_adj.mpr huz)
    rw [hzx] at huz
    have hout2 := (hpred_out2 x₁ u.1 hx₁ huz).1
    rw [Digraph.outDegree_eq_ncard] at hout2
    have hfin := hdegD.outNeighborSet_finite u.1
    have hmem : x₁ ∈ D.outNeighborSet u.1 := (Digraph.mem_outNeighborSet_iff).mpr huz
    have hdiff := Set.ncard_sdiff_singleton_add_one hmem hfin
    have hpos : 0 < (D.outNeighborSet u.1 \ {x₁}).ncard := by omega
    obtain ⟨z', hz'⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
    exact hu_sink ⟨z', hz'.2⟩ (Digraph.induce_adj.mpr ((Digraph.mem_outNeighborSet_iff).mp hz'.1))
  obtain ⟨x₂, hx₂, hx21⟩ := hex_two
  by_contra hlt3
  have hle2 : ∀ s : V, D.IsSink s → s = x₁ ∨ s = x₂ := by
    intro s hs
    by_contra hnot
    push Not at hnot
    have h3 : 3 ≤ Fintype.card {v : V // D.IsSink v} := by
      let f : Fin 3 → {v : V // D.IsSink v}
        | 0 => ⟨x₁, hx₁⟩
        | 1 => ⟨x₂, hx₂⟩
        | 2 => ⟨s, hs⟩
      have hinj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, hx21.symm, hnot.1.symm, hnot.2.symm]
      simpa using Fintype.card_le_of_injective f hinj
    rw [Nat.card_eq_fintype_card] at hlt3
    omega
  have hcommon : ∃ y : V, D.Adj y x₁ ∧ D.Adj y x₂ := by
    by_contra hnoc
    push Not at hnoc
    obtain ⟨w₁, w₂, _, hin, _, _⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hx₁
    have hw1_x1 : D.Adj w₁ x₁ := (Digraph.mem_inNeighborSet_iff).mp (hin ▸ Set.mem_insert _ _)
    have hw1_ne1 : w₁ ≠ x₁ := hD.isAcyclicDegreeBounded.isLoopless.ne_of_adj hw1_x1
    have hw1_ne2 : w₁ ≠ x₂ := fun h ↦ hx₂ x₁ (h ▸ hw1_x1)
    let S := {y : V | y ≠ x₁ ∧ y ≠ x₂}
    have : Nonempty S := ⟨⟨w₁, hw1_ne1, hw1_ne2⟩⟩
    obtain ⟨u, hu_sink⟩ := (hD.isAcyclicDegreeBounded.isAcyclic.induce S).exists_isSink
    have hu_not : ¬ D.IsSink u.1 := fun h ↦ by
      rcases hle2 u.1 h with h1 | h2 <;> [exact u.2.1 h1; exact u.2.2 h2]
    simp only [Digraph.isSink_iff, not_forall, not_not] at hu_not
    obtain ⟨z, huz⟩ := hu_not
    have hz12 : z = x₁ ∨ z = x₂ := by
      by_contra hnot
      push Not at hnot
      exact hu_sink ⟨z, hnot.1, hnot.2⟩ (Digraph.induce_adj.mpr huz)
    have hout2 : D.outDegree u.1 = 2 := by
      rcases hz12 with hz1 | hz2
      · exact (hpred_out2 x₁ u.1 hx₁ (hz1 ▸ huz)).1
      · exact (hpred_out2 x₂ u.1 hx₂ (hz2 ▸ huz)).1
    rw [Digraph.outDegree_eq_ncard] at hout2
    have hfin := hdegD.outNeighborSet_finite u.1
    have hmem : z ∈ D.outNeighborSet u.1 := (Digraph.mem_outNeighborSet_iff).mpr huz
    have hdiff := Set.ncard_sdiff_singleton_add_one hmem hfin
    have hpos : 0 < (D.outNeighborSet u.1 \ {z}).ncard := by omega
    obtain ⟨z', hz'⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
    have hz'1 : z' ≠ x₁ := by
      rcases hz12 with hz1 | hz2
      · exact hz1 ▸ hz'.2
      · intro h; rw [h] at hz'
        exact hnoc u.1 ((Digraph.mem_outNeighborSet_iff).mp hz'.1) (hz2 ▸ huz)
    have hz'2 : z' ≠ x₂ := by
      rcases hz12 with hz1 | hz2
      · intro h; rw [h] at hz'
        exact hnoc u.1 (hz1 ▸ huz) ((Digraph.mem_outNeighborSet_iff).mp hz'.1)
      · exact hz2 ▸ hz'.2
    exact hu_sink ⟨z', hz'1, hz'2⟩
      (Digraph.induce_adj.mpr ((Digraph.mem_outNeighborSet_iff).mp hz'.1))
  obtain ⟨y, hyx1, hyx2⟩ := hcommon
  obtain ⟨w₁, w₂, hne12, hin1, hadj1, hcyc1⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hx₁
  obtain ⟨u₁, u₂, hne_u12, hin2, hadj2, hcyc2⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hx₂
  have hy_in1 : y ∈ ({w₁, w₂} : Set V) := hin1 ▸ (Digraph.mem_inNeighborSet_iff).mpr hyx1
  have hy_in2 : y ∈ ({u₁, u₂} : Set V) := hin2 ▸ (Digraph.mem_inNeighborSet_iff).mpr hyx2
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_in1 hy_in2
  have hex_y1 : ∃ y' : V, y' ≠ y ∧ G.Adj y y' ∧ D.inNeighborSet x₁ = {y, y'} := by
    rcases hy_in1 with hy1 | hy2
    · exact ⟨w₂, hy1 ▸ hne12.symm, hy1 ▸ hadj1, hy1 ▸ hin1⟩
    · exact ⟨w₁, hy2 ▸ hne12, hy2 ▸ hadj1.symm, by rw [hy2, hin1, Set.pair_comm]⟩
  have hex_y2 : ∃ y'' : V, y'' ≠ y ∧ G.Adj y y'' ∧ D.inNeighborSet x₂ = {y, y''} := by
    rcases hy_in2 with hy1 | hy2
    · exact ⟨u₂, hy1 ▸ hne_u12.symm, hy1 ▸ hadj2, hy1 ▸ hin2⟩
    · exact ⟨u₁, hy2 ▸ hne_u12, hy2 ▸ hadj2.symm, by rw [hy2, hin2, Set.pair_comm]⟩
  obtain ⟨y', hy'y, hyy', hin1'⟩ := hex_y1
  obtain ⟨y'', hy''y, hyy'', hin2'⟩ := hex_y2
  have hy'x1 : D.Adj y' x₁ :=
    (Digraph.mem_inNeighborSet_iff).mp (hin1' ▸ Set.mem_insert_of_mem _ rfl)
  have hy''x2 : D.Adj y'' x₂ :=
    (Digraph.mem_inNeighborSet_iff).mp (hin2' ▸ Set.mem_insert_of_mem _ rfl)
  have hy'_ne_y'' : y' ≠ y'' := by
    intro heq
    rw [← heq] at hy''x2
    have hfin_cp : (commonPreys D y y').Finite :=
      (hdegD.outNeighborSet_finite y).subset fun _ hz ↦ (mem_commonPreys_iff.mp hz).1
    have hpair : {x₁, x₂} ⊆ commonPreys D y y' := by
      rintro z (rfl | rfl)
      · exact mem_commonPreys_iff.mpr ⟨hyx1, hy'x1⟩
      · exact mem_commonPreys_iff.mpr ⟨hyx2, hy''x2⟩
    have h2 : 2 ≤ (commonPreys D y y').ncard := by
      rw [← Set.ncard_pair hx21.symm]
      exact Set.ncard_le_ncard hpair hfin_cp
    have := minimal_ncard_commonPreys_le_one hD hy'y.symm
    omega
  obtain ⟨hy_out2, hy_deg2, hy_cyc⟩ := hpred_out2 x₁ y hx₁ hyx1
  have hy_in2_deg : D.inDegree y = 2 :=
    inDegree_eq_two_of_cceGraph_degree_eq_two hdegD (hD.cceGraph_eq.symm ▸ hy_deg2)
  obtain ⟨hne_z, hin_y⟩ := inNeighborSet_eq_pair_uniqueCommonPred_of_adj hdegD
    (hD.cceGraph_eq.symm ▸ hyy') (hD.cceGraph_eq.symm ▸ hyy'') hy'_ne_y''
  have hz1_adj := adj_uniqueCommonPred_of_cceGraph_adj (hD.cceGraph_eq.symm ▸ hyy')
  have hz2_adj := adj_uniqueCommonPred_of_cceGraph_adj (hD.cceGraph_eq.symm ▸ hyy'')
  have hy'_ne_x1 : y' ≠ x₁ := hD.isAcyclicDegreeBounded.isLoopless.ne_of_adj hy'x1
  have hy'_ne_x2 : y' ≠ x₂ := fun h ↦ hx₂ x₁ (h ▸ hy'x1)
  let S := {v : V | v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ y}
  have : Nonempty S := ⟨⟨y', hy'_ne_x1, hy'_ne_x2, hy'y⟩⟩
  obtain ⟨u, hu_sink⟩ := (hD.isAcyclicDegreeBounded.isAcyclic.induce S).exists_isSink
  have hu_not : ¬ D.IsSink u.1 := fun h ↦ by
    rcases hle2 u.1 h with h1 | h2 <;> [exact u.2.1 h1; exact u.2.2.1 h2]
  simp only [Digraph.isSink_iff, not_forall, not_not] at hu_not
  obtain ⟨z, huz⟩ := hu_not
  have hz_mem : z = x₁ ∨ z = x₂ ∨ z = y := by
    by_contra hnot
    push Not at hnot
    exact hu_sink ⟨z, hnot.1, hnot.2.1, hnot.2.2⟩ (Digraph.induce_adj.mpr huz)
  obtain ⟨k, hk, ⟨ec⟩⟩ := isCycleComp_iff.mp hy_cyc
  have : NeZero k := ⟨by omega⟩
  let vc : Copy (cycleGraph k) D.cceGraph :=
    ⟨⟨fun i ↦ (ec.symm i).1, fun hadj ↦ hD.cceGraph_eq.symm ▸ ec.symm.map_rel_iff.mpr hadj⟩,
      fun _ _ h ↦ ec.symm.injective (Subtype.ext h)⟩
  have hnot_adj_cyc : ∀ a b : V, a ∈ (G.connectedComponentMk y).supp →
      b ∈ (G.connectedComponentMk y).supp → ¬ D.Adj a b := by
    intro a b ha hb hadj
    let ia := ec ⟨a, ha⟩
    let ib := ec ⟨b, hb⟩
    have ha_eq : vc ia = a := by change (ec.symm (ec ⟨a, ha⟩)).1 = a; simp
    have hb_eq : vc ib = b := by change (ec.symm (ec ⟨b, hb⟩)).1 = b; simp
    exact not_adj_of_cycleGraph_copy hD.isAcyclicDegreeBounded hk vc ia ib
      (by rw [ha_eq, hb_eq]; exact hadj)
  have hother_branch : ∀ {a b c d : V}, D.Adj u.1 a →
      D.inNeighborSet a = {y, c} → D.inNeighborSet b = {y, d} →
      c ≠ y → c ≠ d → G.Adj y c → D.Adj c a →
      (∀ p : V, p ≠ a → p ≠ b → p ≠ x₁ ∧ p ≠ x₂) → False := by
    intro a b c d hua hin_a hin_b hcy hcd hyc hca hpx
    have hu_in : u.1 ∈ D.inNeighborSet a := (Digraph.mem_inNeighborSet_iff).mpr hua
    rw [hin_a, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in
    have huc : u.1 = c := hu_in.resolve_left u.2.2.2
    have hcb_not : ¬ D.Adj c b := fun h ↦ by
      have hmem : c ∈ D.inNeighborSet b := (Digraph.mem_inNeighborSet_iff).mpr h
      rw [hin_b, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 <;> [exact hcy h1; exact hcd h2]
    have hcy_not : ¬ D.Adj c y := hnot_adj_cyc c y
      ((G.connectedComponentMk y).mem_supp_of_adj_mem_supp
        ConnectedComponent.connectedComponentMk_mem hyc)
      ConnectedComponent.connectedComponentMk_mem
    have hc_cyc : IsCycleComp (G.connectedComponentMk c) := by
      have heq : G.connectedComponentMk c = G.connectedComponentMk y :=
        ConnectedComponent.eq.mpr hyc.symm.reachable
      rwa [heq]
    have hc_out2 : D.outDegree c = 2 := outDegree_eq_two_of_cceGraph_degree_eq_two hdegD
      (hD.cceGraph_eq.symm ▸ degree_eq_two_of_isCycleComp hc_cyc)
    rw [Digraph.outDegree_eq_ncard] at hc_out2
    have hfin := hdegD.outNeighborSet_finite c
    have hmem : a ∈ D.outNeighborSet c := (Digraph.mem_outNeighborSet_iff).mpr hca
    have hdiff := Set.ncard_sdiff_singleton_add_one hmem hfin
    have hpos : 0 < (D.outNeighborSet c \ {a}).ncard := by omega
    obtain ⟨p, hp⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
    have hpadj : D.Adj c p := (Digraph.mem_outNeighborSet_iff).mp hp.1
    have hpb : p ≠ b := fun h ↦ hcb_not (h ▸ hpadj)
    have hpa := hpx p hp.2 hpb
    rw [← huc] at hpadj
    exact hu_sink ⟨p, hpa.1, hpa.2, fun h ↦ hcy_not (h ▸ (huc ▸ hpadj))⟩
      (Digraph.induce_adj.mpr hpadj)
  rcases hz_mem with hzx1 | hzx2 | hzy
  · exact hother_branch (hzx1 ▸ huz) hin1' hin2' hy'y hy'_ne_y'' hyy' hy'x1
      fun _ h1 h2 ↦ ⟨h1, h2⟩
  · exact hother_branch (hzx2 ▸ huz) hin2' hin1' hy''y hy'_ne_y''.symm hyy'' hy''x2
      fun _ h1 h2 ↦ ⟨h2, h1⟩
  · rw [hzy] at huz
    have hu_in : u.1 ∈ D.inNeighborSet y := (Digraph.mem_inNeighborSet_iff).mpr huz
    rw [hin_y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in
    rcases hu_in with hu1 | hu2
    · exact hu_sink ⟨y', hy'_ne_x1, hy'_ne_x2, hy'y⟩
        (Digraph.induce_adj.mpr (hu1 ▸ hz1_adj.2))
    · have hy''_ne_x1 : y'' ≠ x₁ := fun h ↦ hx₁ x₂ (h ▸ hy''x2)
      have hy''_ne_x2 : y'' ≠ x₂ := hD.isAcyclicDegreeBounded.isLoopless.ne_of_adj hy''x2
      exact hu_sink ⟨y'', hy''_ne_x1, hy''_ne_x2, hy''y⟩
        (Digraph.induce_adj.mpr (hu2 ▸ hz2_adj.2))

/-- Every minimum-order graph `G_ℓ ∈ 𝒢_ℓ` (`ℓ ≥ 3`) has at least six isolated vertices
(`thm:cycle_component` (i)). -/
theorem six_le_isolatedCount_of_isMinOrderInCycleFamily [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hG : IsMinOrderInCycleFamily ℓ G) : 6 ≤ isolatedCount G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD⟩ := exists_isMinimalBoundedCCE hG.isInMinCompCycleFamily.isAcyclicCCEGraph
  have hsinks : 3 ≤ Nat.card {v : V // D.IsSink v} :=
    three_le_sinkCount_of_minimal hD hℓ hG
  have hrev_sinks : 3 ≤ Nat.card {v : V // D.reverse.IsSink v} :=
    three_le_sinkCount_of_minimal (isMinimalBoundedCCE_reverse_iff.mpr hD) hℓ hG
  have hsrcs : 3 ≤ Nat.card {v : V // D.IsSource v} := by
    simpa [Digraph.isSink_reverse_iff] using hrev_sinks
  have hdisj : ∀ v : V, D.IsSink v → ¬ D.IsSource v := by
    intro v hvsink hvsrc
    obtain ⟨w₁, w₂, _, hin, _, _⟩ := sink_on_cycle_and_inDegree_two hD hℓ hG hvsink
    have hw1 : D.Adj w₁ v := (Digraph.mem_inNeighborSet_iff).mp (hin ▸ Set.mem_insert _ _)
    exact hvsrc w₁ hw1
  let f : {v : V // D.IsSink v} ⊕ {v : V // D.IsSource v} → {v : V // G.IsIsolated v}
    | .inl v => ⟨v.1, fun w hw ↦ v.2.not_adj_cceGraph w (hD.cceGraph_eq ▸ hw)⟩
    | .inr v => ⟨v.1, fun w hw ↦ v.2.not_adj_cceGraph w (hD.cceGraph_eq ▸ hw)⟩
  have hinj : Function.Injective f := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
    · have heq : a = b := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext heq)
    · have heq : a = b := congrArg Subtype.val h
      exact False.elim (hdisj a ha (heq ▸ hb))
    · have heq : a = b := congrArg Subtype.val h
      exact False.elim (hdisj b hb (heq ▸ ha))
    · have heq : a = b := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext heq)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum, ← isolatedCount_def] at hle
  omega

private lemma card_trivial_add_nontrivial [Finite V] (G : SimpleGraph V) :
    Nat.card {c : G.ConnectedComponent // IsTrivialComp c} +
      Nat.card {c : G.ConnectedComponent // ¬ IsTrivialComp c} = componentCount G := by
  let e : G.ConnectedComponent ≃
      {c : G.ConnectedComponent // IsTrivialComp c} ⊕
        {c : G.ConnectedComponent // ¬ IsTrivialComp c} :=
    { toFun := fun c ↦ by
        classical exact if h : IsTrivialComp c then .inl ⟨c, h⟩ else .inr ⟨c, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun c ↦ by classical by_cases h : IsTrivialComp c <;> simp [h]
      right_inv := by rintro (⟨c, hc⟩ | ⟨c, hc⟩) <;> simp [hc] }
  rw [componentCount_def, Nat.card_congr e, Nat.card_sum]

/-- `G_3` is the unique graph (up to isomorphism) among finite `(2, 2)`-CCE graphs having a
unique nontrivial component that is a cycle and exactly `6` isolated vertices
(`thm:cycle_component` (ii)). -/
theorem unique_six_isolated_cycle_in_minCompFamily [Finite V] {H : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hH : H.IsAcyclicCCEGraph 2 2) (hc : HasCycleCompOfLength H ℓ)
    (hiso : isolatedCount H = 6)
    (huniq : ∀ c₁ c₂ : H.ConnectedComponent,
      ¬ IsTrivialComp c₁ → ¬ IsTrivialComp c₂ → c₁ = c₂) :
    ℓ = 3 ∧ Nonempty (H ≃g cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))) := by
  obtain ⟨c₀, ⟨e₀⟩⟩ := hasCycleCompOfLength_iff.mp hc
  have hc₀_card : Nat.card c₀ = ℓ := by simpa using Nat.card_congr e₀.toEquiv
  have hc₀_not_triv : ¬ IsTrivialComp c₀ := by
    rw [isTrivialComp_iff_natCard_eq_one, hc₀_card]
    omega
  have hother_triv : ∀ c : H.ConnectedComponent, c ≠ c₀ → IsTrivialComp c := by
    intro c hne
    by_contra hnt
    exact hne (huniq c c₀ hnt hc₀_not_triv)
  let iso : H ≃g c₀.toSimpleGraph ⊕g (⊥ : SimpleGraph {v : V // H.IsIsolated v}) :=
    { toEquiv :=
        { toFun := fun v ↦ by
            classical
            exact if h : v ∈ c₀.supp then .inl ⟨v, h⟩
              else .inr ⟨v, isTrivialComp_mk_iff_isIsolated.mp
                (hother_triv _ fun heq ↦ h ((heq ▸ c₀.mem_supp_iff v).mpr rfl))⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun v ↦ by dsimp; split_ifs with h <;> simp
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> dsimp <;> split_ifs with h
            · rfl
            · exact absurd hv h
            · exact absurd ((isTrivialComp_iff_isIsolated h).mpr hv) hc₀_not_triv
            · rfl }
      map_rel_iff' {u v} := by
        by_cases hu : u ∈ c₀.supp <;> by_cases hv : v ∈ c₀.supp <;>
          simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, SimpleGraph.sum_adj,
            SimpleGraph.bot_adj]
        · rfl
        · exact ⟨False.elim, fun h ↦ (isTrivialComp_mk_iff_isIsolated.mp
            (hother_triv _ fun heq ↦ hv ((heq ▸ c₀.mem_supp_iff v).mpr rfl))) u h.symm⟩
        · exact ⟨False.elim, fun h ↦ (isTrivialComp_mk_iff_isIsolated.mp
            (hother_triv _ fun heq ↦ hu ((heq ▸ c₀.mem_supp_iff u).mpr rfl))) v h⟩
        · exact ⟨False.elim, fun h ↦ (isTrivialComp_mk_iff_isIsolated.mp
            (hother_triv _ fun heq ↦ hu ((heq ▸ c₀.mem_supp_iff u).mpr rfl))) v h⟩ }
  have hcard_V : Nat.card V = ℓ + 6 := by
    have h1 := Nat.card_congr iso.toEquiv
    rw [Nat.card_sum, hc₀_card, ← isolatedCount_def, hiso] at h1
    exact h1
  have hbound := two_mul_add_three_le_card_of_hasCycleCompOfLength hℓ hH hc
  have hℓ_eq : ℓ = 3 := by omega
  subst hℓ_eq
  have : Fintype {v : V // H.IsIsolated v} := Fintype.ofFinite _
  have hiso_card : Fintype.card {v : V // H.IsIsolated v} = 6 := by
    rw [← Nat.card_eq_fintype_card, ← isolatedCount_def, hiso]
  let e_iso := Fintype.equivFinOfCardEq hiso_card
  let e_bot : (⊥ : SimpleGraph {v : V // H.IsIsolated v}) ≃g (⊥ : SimpleGraph (Fin 6)) :=
    ⟨e_iso, by simp⟩
  let e_sum : c₀.toSimpleGraph ⊕g (⊥ : SimpleGraph {v : V // H.IsIsolated v}) ≃g
      cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6)) :=
    { toEquiv := Equiv.sumCongr e₀.toEquiv e_bot.toEquiv
      map_rel_iff' := by
        rintro (a | a) (b | b) <;> simp [e₀.map_rel_iff, e_bot.map_rel_iff] }
  exact ⟨rfl, ⟨iso.trans e_sum⟩⟩

private lemma minOrder_le_seven_eq_three [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hG : IsMinOrderInCycleFamily ℓ G) (hcomp : componentCount G ≤ 7) :
    ℓ = 3 ∧ Nonempty (G ≃g cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))) := by
  have hiso_ge := six_le_isolatedCount_of_isMinOrderInCycleFamily hℓ hG
  rw [isolatedCount_eq_trivialCompCount] at hiso_ge
  obtain ⟨c₀, ⟨ec₀⟩⟩ := hasCycleCompOfLength_iff.mp
    hG.isInMinCompCycleFamily.hasCycleCompOfLength
  have hc₀_nt : ¬ IsTrivialComp c₀ := by
    have hcard : Nat.card c₀ = ℓ := by simpa using Nat.card_congr ec₀.toEquiv
    rw [isTrivialComp_iff_natCard_eq_one, hcard]
    omega
  have hnt_pos : 1 ≤ Nat.card {c : G.ConnectedComponent // ¬ IsTrivialComp c} :=
    @Nat.card_pos _ ⟨⟨c₀, hc₀_nt⟩⟩ _
  have hsplit := card_trivial_add_nontrivial G
  have htriv_eq : Nat.card {c : G.ConnectedComponent // IsTrivialComp c} = 6 := by omega
  have hnt_eq : Nat.card {c : G.ConnectedComponent // ¬ IsTrivialComp c} = 1 := by omega
  have hiso_eq : isolatedCount G = 6 := by rw [isolatedCount_eq_trivialCompCount, htriv_eq]
  have huniq : ∀ c₁ c₂ : G.ConnectedComponent,
      ¬ IsTrivialComp c₁ → ¬ IsTrivialComp c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2
    obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hnt_eq
    exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨c₁, h1⟩ ⟨c₂, h2⟩)
  exact unique_six_isolated_cycle_in_minCompFamily hℓ
    hG.isInMinCompCycleFamily.isAcyclicCCEGraph
    hG.isInMinCompCycleFamily.hasCycleCompOfLength hiso_eq huniq

/-- Any minimum-order graph `G_3 ∈ 𝒢_3` is isomorphic to
`cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))`. -/
theorem isMinOrderInCycleFamily_three_iso [Finite V] {G : SimpleGraph V}
    (hG : IsMinOrderInCycleFamily 3 G) :
    Nonempty (G ≃g cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))) := by
  obtain ⟨φ⟩ := d5Digraph_cceGraph_iso
  have hd5_cce : d5Digraph.cceGraph.IsAcyclicCCEGraph 2 2 :=
    isAcyclicCCEGraph_iff.mpr ⟨d5Digraph, d5Digraph_isAcyclicDegreeBounded, rfl⟩
  have hd5_cyc : HasCycleCompOfLength d5Digraph.cceGraph 3 := by
    refine (Iso.hasCycleCompOfLength_iff φ 3).mpr ?_
    refine hasCycleCompOfLength_iff.mpr
      ⟨(cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))).connectedComponentMk (.inl 0), ?_⟩
    have hcomp := comp_iso_of_preconnected (preconnected_cycleGraph (n := 3))
      ((cycleGraph 3).connectedComponentMk 0)
    have hsum := sumConnectedComponentToSimpleGraphIsoLeft (cycleGraph 3)
      (⊥ : SimpleGraph (Fin 6)) ((cycleGraph 3).connectedComponentMk 0)
    have hmap : ((cycleGraph 3).connectedComponentMk 0).map
        (Embedding.sumInl (G := cycleGraph 3) (H := (⊥ : SimpleGraph (Fin 6)))).toHom =
        (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 6))).connectedComponentMk (.inl 0) := by simp
    rw [← hmap]
    obtain ⟨ec⟩ := hcomp
    exact ⟨hsum.symm.trans ec⟩
  have hd5_comp : componentCount d5Digraph.cceGraph = 7 := by
    rw [Iso.componentCount_eq φ, componentCount_sum, componentCount_cycleGraph le_rfl,
      componentCount_bot, Nat.card_fin]
  have hcomp_le : componentCount G ≤ 7 := by
    simpa [hd5_comp] using hG.isInMinCompCycleFamily.le_componentCount hd5_cce hd5_cyc
  exact (minOrder_le_seven_eq_three le_rfl hG hcomp_le).2

end CycleComponentFamily

section IntervalThreshold

variable {V : Type*}

/-- Every finite `(2, 2)`-CCE graph with at most `7` connected components is an interval graph
(`thm:interval`, upper bound). -/
theorem isIntervalGraph_of_isAcyclicCCEGraph_of_componentCount_le_seven [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclicCCEGraph 2 2) (ht : componentCount G ≤ 7) :
    IsIntervalGraph G := by
  by_contra hnot
  rw [isIntervalGraph_iff_forall_connectedComponent] at hnot
  push Not at hnot
  obtain ⟨c, hc_not⟩ := hnot
  have hpc := pathOrCycleComponents_of_isBoundedCCEGraph hG.isBoundedCCEGraph
  have hc_cyc : IsCycleComp c :=
    (pathOrCycleComponents_iff.mp hpc c).resolve_left fun hp ↦ hc_not hp.isIntervalGraph
  obtain ⟨ℓ, hℓ3, ⟨ec⟩⟩ := isCycleComp_iff.mp hc_cyc
  have hℓ4 : 4 ≤ ℓ := by
    by_contra hlt4
    have hℓ_eq : ℓ = 3 := by omega
    subst hℓ_eq
    exact hc_not ((PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff ec).mpr
      isIntervalGraph_cycleGraph_three)
  have hcyc : HasCycleCompOfLength G ℓ := hasCycleCompOfLength_iff.mpr ⟨c, ⟨ec⟩⟩
  obtain ⟨m, Gℓ, hGℓ⟩ := exists_isMinOrderInCycleFamily hℓ3
  have hcomp_le : componentCount Gℓ ≤ 7 :=
    (hGℓ.isInMinCompCycleFamily.le_componentCount hG hcyc).trans ht
  have hℓ_eq := (minOrder_le_seven_eq_three hℓ3 hGℓ hcomp_le).1
  omega

/-- Tightness of `thm:interval`: `d6Digraph.cceGraph` is an `11`-vertex `(2, 2)`-CCE graph with
`8` connected components that is not an interval graph. -/
theorem exists_fin_eleven_isAcyclicCCEGraph_componentCount_eight_not_isIntervalGraph :
    ∃ G : SimpleGraph (Fin 11), G.IsAcyclicCCEGraph 2 2 ∧
      componentCount G = 8 ∧ ¬ IsIntervalGraph G :=
  ⟨d6Digraph.cceGraph, isAcyclicCCEGraph_iff.mpr ⟨d6Digraph, d6Digraph_isAcyclicDegreeBounded, rfl⟩,
    d6Digraph_cceGraph_componentCount, d6Digraph_cceGraph_not_isIntervalGraph⟩

end IntervalThreshold

end Papers.arxiv_2405_13363
