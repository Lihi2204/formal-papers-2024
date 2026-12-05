module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15579.CriticalCycleCore

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Critical-Exponent $p$-Norm Turán Bounds for Even Cycles and $s$-Bounded Bipartite Graphs

Formalizes the remainder of Section 6 (`\label{SEC:proof-graph-critical}`, lines 1559–1625) and
`\label{THM:graph-critical-point}` (lines 397–408) of `arXiv:2411.15579` (*Phase transition of
degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and Oleg Pikhurko) in
`namespace Papers.arxiv_2411_15579`:

- **Bipartite & global even-cycle bounds**: `bipartiteFamilyPNormTuran_evenCycleFamily_le`
  and `thm_graph_critical_point_one` (`\label{THM:graph-critical-point-1}`, line 400).
- **Critical $C_6$ & $s$-bounded bipartite bounds**: `thm_graph_critical_point_two`
  (`\label{THM:graph-critical-point-2}`, line 401), `thm_graph_critical_point_three`
  (`\label{THM:graph-critical-point-3}`, lines 402–406), and bundled `thm_graph_critical_point`
  (lines 397–408).

## Axiom disclosure

All declarations in this module (`bipartiteFamilyPNormTuran_evenCycleFamily_le`,
`thm_graph_critical_point_one`, `thm_graph_critical_point_two`, `thm_graph_critical_point_three`,
and `thm_graph_critical_point`) use strictly standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.

## Formalization notes

- In `THM:graph-critical-point-3` (`arXiv-version.tex`, lines 1592–1623), $\mathrm{ex}_s(n, F)$
  ranges over all $n$-vertex $F$-free graphs (not just bipartite ones), and $|W_1|$ or $|V(F)|$ may
  be $< s$; applying Dependent Random Choice directly to arbitrary $n$-vertex graphs with subset
  size $a = \min(s, |W_1|)$ yields the exact bound $2(|V(F)|^s / s! + |V(F)|) n^s$ for all
  $s \ge 1$.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter Asymptotics
open scoped SimpleGraph

/-! ### 1. Tuple-walk counting and even-cycle extraction -/

private lemma eventually_const_mul_rpow_lt_rpow {c α β : ℝ} (hαβ : α < β) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α < (n : ℝ) ^ β := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (max c 1), eventually_ge_atTop 1] with n hn hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc c * (n : ℝ) ^ α < (n : ℝ) ^ (β - α) * (n : ℝ) ^ α :=
        mul_lt_mul_of_pos_right ((le_max_left c 1).trans_lt hn) (Real.rpow_pos_of_pos hnR α)
    _ = (n : ℝ) ^ β := by rw [← Real.rpow_add hnR]; ring_nf

private lemma map_degree_apply {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ↪ W) [DecidableRel (G.map f).Adj] (v : V) :
    (G.map f).degree (f v) = G.degree v := by
  classical
  rw [← (G.map f).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine (card_bij (fun u _ ↦ f u) (fun u hu ↦ ((G.map f).mem_neighborFinset (f v) (f u)).mpr
      (SimpleGraph.map_adj_apply.mpr ((G.mem_neighborFinset v u).mp hu)))
    (fun _ _ _ _ h ↦ f.injective h) fun w hw ↦ ?_).symm
  rcases (SimpleGraph.map_adj f G (f v) w).mp (((G.map f).mem_neighborFinset (f v) w).mp hw) with
    ⟨_, v', hadj, hu', rfl⟩
  obtain rfl := f.injective hu'; exact ⟨v', (G.mem_neighborFinset _ v').mpr hadj, rfl⟩

private lemma isBipartiteWith_map_sumComm {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (G.map (Equiv.sumComm (Fin n) (Fin n)).toEmbedding).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; exact nomatch h), fun x y hadj ↦ ?_⟩
  rcases (SimpleGraph.map_adj (Equiv.sumComm (Fin n) (Fin n)).toEmbedding G x y).mp hadj with
    ⟨_, _, huv, rfl, rfl⟩
  rcases hbip.mem_of_adj huv with ⟨⟨i, hiu⟩, ⟨j, hjv⟩⟩ | ⟨⟨i, hiu⟩, ⟨j, hjv⟩⟩ <;>
    [exact Or.inr ⟨⟨i, by simp [← hiu]⟩, ⟨j, by simp [← hjv]⟩⟩;
      exact Or.inl ⟨⟨i, by simp [← hiu]⟩, ⟨j, by simp [← hjv]⟩⟩]

private lemma free_of_le {W V : Type*} {F : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hfree : F.Free G₂) : F.Free G₁ :=
  fun ⟨f⟩ ↦ hfree ⟨{ toHom := (SimpleGraph.Hom.ofLE hle).comp f.toHom, injective' := f.injective }⟩

private def IsTupleWalk {V : Type*} (G : SimpleGraph V) : (ℓ : ℕ) → (Fin (ℓ + 1) → V) → Prop
  | 0, _ => True
  | _ + 1, w => ∀ i : Fin _, G.Adj (w i.castSucc) (w i.succ)

private lemma isTupleWalk_succ_iff {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {w : Fin (ℓ + 2) → V} :
    IsTupleWalk G (ℓ + 1) w ↔ IsTupleWalk G ℓ (fun i : Fin (ℓ + 1) ↦ w i.castSucc) ∧
      G.Adj (w (Fin.last ℓ).castSucc) (w (Fin.last (ℓ + 1))) := by
  cases ℓ with
  | zero => exact ⟨fun h ↦ ⟨trivial, h 0⟩, fun ⟨_, h0⟩ i ↦ by fin_cases i; exact h0⟩
  | succ m => exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (m + 1))⟩,
      fun ⟨hp, hl⟩ i ↦ Fin.lastCases hl (fun j ↦ hp j) i⟩

private noncomputable def tupleWalkFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ℓ : ℕ) : Finset (Fin (ℓ + 1) → V) := by
  classical
  exact univ.filter (IsTupleWalk G ℓ)

private lemma mem_tupleWalkFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    {w : Fin (ℓ + 1) → V} : w ∈ tupleWalkFinset G ℓ ↔ IsTupleWalk G ℓ w := by
  classical
  unfold tupleWalkFinset; simp

private lemma card_tupleWalkFinset_eq_adjWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    #(tupleWalkFinset G ℓ) = G.adjWalkCount ℓ := by
  classical
  have huv : ∀ (k : ℕ) (u v : V),
      #((tupleWalkFinset G k).filter fun w ↦ w 0 = u ∧ w (Fin.last k) = v) =
        ((G.adjMatrix ℕ) ^ k) u v := fun k ↦ by
    induction k with
    | zero =>
      intro u v; by_cases heq : u = v
      · subst heq; rw [pow_zero, Matrix.one_apply_eq]; refine card_eq_one.mpr ⟨fun _ ↦ u, ?_⟩
        ext w; simp only [mem_filter, mem_tupleWalkFinset_iff, mem_singleton]
        exact ⟨fun ⟨_, h0, _⟩ ↦ funext fun i ↦ by fin_cases i; exact h0,
          fun h ↦ by subst h; exact ⟨trivial, rfl, rfl⟩⟩
      · rw [pow_zero, Matrix.one_apply_ne heq]
        exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw ↦
          heq ((mem_filter.mp hw).2.1.symm.trans (mem_filter.mp hw).2.2))
    | succ k ih =>
      intro u v; rw [pow_succ, Matrix.mul_apply]
      let P : V → Finset (Fin (k + 2) → V) := fun x ↦ (tupleWalkFinset G (k + 1)).filter fun w ↦
        w 0 = u ∧ w (Fin.last k).castSucc = x ∧ w (Fin.last (k + 1)) = v
      have hpart : (tupleWalkFinset G (k + 1)).filter
          (fun w ↦ w 0 = u ∧ w (Fin.last (k + 1)) = v) = univ.biUnion P := by
        ext w; simp only [P, mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨hw, h0, hl⟩ ↦ ⟨w (Fin.last k).castSucc, hw, h0, rfl, hl⟩,
          fun ⟨_, hw, h0, _, hl⟩ ↦ ⟨hw, h0, hl⟩⟩
      rw [hpart, card_biUnion fun _ _ _ _ hxy ↦ Finset.disjoint_left.mpr fun w hwx hwy ↦
        hxy ((mem_filter.mp hwx).2.2.1.symm.trans (mem_filter.mp hwy).2.2.1)]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hxv : G.Adj x v
      · rw [SimpleGraph.adjMatrix_apply]; simp only [hxv, ↓reduceIte, mul_one, ← ih u x]
        refine card_bij (fun w _ ↦ fun i : Fin (k + 1) ↦ w i.castSucc)
          (fun w hw ↦ mem_filter.mpr ⟨mem_tupleWalkFinset_iff.mpr
            (isTupleWalk_succ_iff.mp (mem_tupleWalkFinset_iff.mp (mem_filter.mp hw).1)).1,
            (mem_filter.mp hw).2.1, (mem_filter.mp hw).2.2.1⟩)
          (fun _ hw₁ _ hw₂ heq ↦ funext (Fin.lastCases
            ((mem_filter.mp hw₁).2.2.2.trans (mem_filter.mp hw₂).2.2.2.symm)
            (fun j ↦ congrFun heq j)))
          fun w' hw' ↦ by
            rcases mem_filter.mp hw' with ⟨hw'_tw, h0, hl'⟩
            exact ⟨Fin.snoc w' v, mem_filter.mpr ⟨mem_tupleWalkFinset_iff.mpr
              (isTupleWalk_succ_iff.mpr
                ⟨by simpa [Fin.snoc_castSucc] using mem_tupleWalkFinset_iff.mp hw'_tw,
                  by simpa [Fin.snoc_castSucc, Fin.snoc_last, hl'] using hxv⟩),
              by simpa using h0, by simpa [Fin.snoc_castSucc] using hl',
              Fin.snoc_last (α := fun _ ↦ V) v w'⟩, funext fun j ↦ by simp [Fin.snoc_castSucc]⟩
      · rw [SimpleGraph.adjMatrix_apply]; simp only [hxv, ↓reduceIte, mul_zero]
        refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
        rcases mem_filter.mp hw with ⟨hw_tw, _, hx, hl⟩
        exact hxv (hx ▸ hl ▸ (isTupleWalk_succ_iff.mp (mem_tupleWalkFinset_iff.mp hw_tw)).2)
  have hsum : #(tupleWalkFinset G ℓ) = ∑ u : V, ∑ v : V,
      #((tupleWalkFinset G ℓ).filter fun w ↦ w 0 = u ∧ w (Fin.last ℓ) = v) := by
    have hsplit : tupleWalkFinset G ℓ = univ.biUnion fun u : V ↦ univ.biUnion fun v : V ↦
        (tupleWalkFinset G ℓ).filter fun w ↦ w 0 = u ∧ w (Fin.last ℓ) = v := by
      ext w; simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun hw ↦ ⟨w 0, w (Fin.last ℓ), hw, rfl, rfl⟩, fun ⟨_, _, hw, _, _⟩ ↦ hw⟩
    conv_lhs => rw [hsplit]
    rw [card_biUnion fun _ _ _ _ hu ↦ by
        simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
        exact fun _ _ _ _ ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
          hu ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)]
    exact sum_congr rfl fun _ _ ↦ card_biUnion fun _ _ _ _ hv ↦ Finset.disjoint_left.mpr
      fun w h1 h2 ↦ hv ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
  rw [hsum, G.adjWalkCount_def]; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ huv ℓ u v

private noncomputable def snocEmb {V : Type*} {ℓ : ℕ} (w' : Fin (ℓ + 1) → V) :
    V ↪ (Fin (ℓ + 2) → V) where
  toFun v := Fin.snoc w' v
  inj' a b h := by simpa using congrFun h (Fin.last (ℓ + 1))

@[simp] private lemma snocEmb_last {V : Type*} {ℓ : ℕ} (w' : Fin (ℓ + 1) → V) (v : V) :
    snocEmb w' v (Fin.last (ℓ + 1)) = v := Fin.snoc_last (α := fun _ ↦ V) v w'

@[simp] private lemma snocEmb_castSucc {V : Type*} {ℓ : ℕ} (w' : Fin (ℓ + 1) → V) (v : V)
    (j : Fin (ℓ + 1)) : snocEmb w' v j.castSucc = w' j :=
  Fin.snoc_castSucc (α := fun _ ↦ V) v w' j

private lemma card_tupleWalkFinset_extend_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    {ℓ : ℕ} (S : Finset (Fin (ℓ + 1) → V)) :
    #(S.biUnion fun w' ↦ (G.neighborFinset (w' (Fin.last ℓ))).map (snocEmb w')) ≤ #S * Δ :=
  card_biUnion_le.trans <| (sum_le_sum fun _ _ ↦
    (card_map _).trans_le ((G.card_neighborFinset_eq_degree _).trans_le (hΔ _))).trans_eq
    (by rw [sum_const, smul_eq_mul])

private lemma card_tupleWalkFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ ℓ : ℕ, #(tupleWalkFinset G ℓ) ≤ Fintype.card V * Δ ^ ℓ
  | 0 => by
    classical
    rw [pow_zero, mul_one, show Fintype.card V = #(univ : Finset (Fin 1 → V)) by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, pow_one]]
    unfold tupleWalkFinset; exact card_le_card (filter_subset _ _)
  | ℓ + 1 => by
    classical
    have hmap : tupleWalkFinset G (ℓ + 1) ⊆ (tupleWalkFinset G ℓ).biUnion fun w' ↦
        (G.neighborFinset (w' (Fin.last ℓ))).map (snocEmb w') := fun w hw ↦ by
      have hw_tw := isTupleWalk_succ_iff.mp (mem_tupleWalkFinset_iff.mp hw)
      exact mem_biUnion.mpr ⟨fun i : Fin (ℓ + 1) ↦ w i.castSucc,
        mem_tupleWalkFinset_iff.mpr hw_tw.1, mem_map.mpr ⟨w (Fin.last (ℓ + 1)),
          (G.mem_neighborFinset _ _).mpr hw_tw.2,
          funext (Fin.lastCases (snocEmb_last _ _) fun j ↦ snocEmb_castSucc _ _ j)⟩⟩
    exact ((card_le_card hmap).trans (card_tupleWalkFinset_extend_le G hΔ _)).trans
      ((Nat.mul_le_mul_right Δ (card_tupleWalkFinset_le G hΔ ℓ)).trans_eq
        (by rw [pow_succ, mul_assoc]))

private lemma card_tupleWalkFinset_repeat_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ {ℓ : ℕ} {i j : Fin (ℓ + 1)}, i < j →
      #((tupleWalkFinset G ℓ).filter fun w ↦ w i = w j) ≤ Fintype.card V * Δ ^ (ℓ - 1)
  | 0, i, j, hij => by exfalso; have := Fin.isLt i; have := Fin.isLt j; omega
  | ℓ + 1, i, j, hij => by
    rw [show ℓ + 1 - 1 = ℓ by omega]
    by_cases hj : j = Fin.last (ℓ + 1)
    · subst hj
      let i' : Fin (ℓ + 1) :=
        ⟨i.val, by have := Fin.isLt i; have := Fin.isLt (Fin.last (ℓ + 1)); omega⟩
      let emb : (Fin (ℓ + 1) → V) ↪ (Fin (ℓ + 2) → V) :=
        ⟨fun w' ↦ snocEmb w' (w' i'), fun a b hab ↦ funext fun k ↦ by
          simpa using congrFun hab k.castSucc⟩
      have hsub : ((tupleWalkFinset G (ℓ + 1)).filter fun w ↦ w i = w (Fin.last (ℓ + 1))) ⊆
          (tupleWalkFinset G ℓ).map emb := fun w hw ↦ by
        rcases mem_filter.mp hw with ⟨hw_tw, hwij⟩
        refine mem_map.mpr ⟨fun k : Fin (ℓ + 1) ↦ w k.castSucc, mem_tupleWalkFinset_iff.mpr
          (isTupleWalk_succ_iff.mp (mem_tupleWalkFinset_iff.mp hw_tw)).1,
          funext (Fin.lastCases ?_ fun m ↦ ?_)⟩
        · exact (snocEmb_last (fun k : Fin (ℓ + 1) ↦ w k.castSucc) (w i'.castSucc)).trans
            (by rw [← hwij]; rfl)
        · exact snocEmb_castSucc (fun k : Fin (ℓ + 1) ↦ w k.castSucc) (w i'.castSucc) m
      exact (card_le_card hsub).trans ((card_map _).le.trans (card_tupleWalkFinset_le G hΔ ℓ))
    · have hj_lt : j.val < ℓ + 1 :=
        Nat.lt_of_le_of_ne (by have := Fin.isLt j; omega) (fun h ↦ hj (Fin.ext h))
      let i' : Fin (ℓ + 1) := ⟨i.val, by omega⟩; let j' : Fin (ℓ + 1) := ⟨j.val, hj_lt⟩
      let S := (tupleWalkFinset G ℓ).filter fun w' ↦ w' i' = w' j'
      have hsub : ((tupleWalkFinset G (ℓ + 1)).filter fun w ↦ w i = w j) ⊆
          S.biUnion fun w' ↦ (G.neighborFinset (w' (Fin.last ℓ))).map (snocEmb w') := fun w hw ↦ by
        rcases mem_filter.mp hw with ⟨hw_tw, hwij⟩
        have hw_s := isTupleWalk_succ_iff.mp (mem_tupleWalkFinset_iff.mp hw_tw)
        exact mem_biUnion.mpr ⟨fun k : Fin (ℓ + 1) ↦ w k.castSucc,
          mem_filter.mpr ⟨mem_tupleWalkFinset_iff.mpr hw_s.1, hwij⟩,
          mem_map.mpr ⟨w (Fin.last (ℓ + 1)), (G.mem_neighborFinset _ _).mpr hw_s.2,
            funext (Fin.lastCases (snocEmb_last _ _) fun m ↦ snocEmb_castSucc _ _ m)⟩⟩
      have hℓ1 : 1 ≤ ℓ := by have := Fin.isLt i'; have := show i' < j' from hij; omega
      exact ((card_le_card hsub).trans (card_tupleWalkFinset_extend_le G hΔ S)).trans
        ((Nat.mul_le_mul_right Δ (card_tupleWalkFinset_repeat_le G hΔ
          (show i' < j' from hij))).trans_eq
          (by rw [mul_assoc, ← pow_succ, show ℓ - 1 + 1 = ℓ by omega]))

private lemma card_injective_tupleWalkFinset_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    G.adjWalkCount ℓ ≤
      #((tupleWalkFinset G ℓ).filter fun w ↦ Function.Injective w) +
        (ℓ + 1) ^ 2 * (Fintype.card V * Δ ^ (ℓ - 1)) := by
  classical
  rw [← card_tupleWalkFinset_eq_adjWalkCount]
  let Pairs : Finset (Fin (ℓ + 1) × Fin (ℓ + 1)) := univ.filter fun p ↦ p.1 < p.2
  have hcov : tupleWalkFinset G ℓ ⊆ ((tupleWalkFinset G ℓ).filter fun w ↦ Function.Injective w) ∪
      Pairs.biUnion fun p ↦ (tupleWalkFinset G ℓ).filter fun w ↦ w p.1 = w p.2 := fun w hw ↦ by
    rw [mem_union]; by_cases hinj : Function.Injective w
    · exact Or.inl (mem_filter.mpr ⟨hw, hinj⟩)
    · rw [Function.Injective] at hinj; push Not at hinj
      rcases hinj with ⟨i, j, hwij, hne⟩; rcases lt_or_gt_of_ne hne with hij | hji <;>
        [exact Or.inr (mem_biUnion.mpr
          ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, mem_filter.mpr ⟨hw, hwij⟩⟩);
        exact Or.inr (mem_biUnion.mpr
          ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hji⟩, mem_filter.mpr ⟨hw, hwij.symm⟩⟩)]
  calc #(tupleWalkFinset G ℓ)
      ≤ #((tupleWalkFinset G ℓ).filter fun w ↦ Function.Injective w) +
          ∑ p ∈ Pairs, #((tupleWalkFinset G ℓ).filter fun w ↦ w p.1 = w p.2) :=
        (card_le_card hcov).trans
          ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ #((tupleWalkFinset G ℓ).filter fun w ↦ Function.Injective w) +
          (ℓ + 1) ^ 2 * (Fintype.card V * Δ ^ (ℓ - 1)) :=
        Nat.add_le_add_left (((sum_le_sum fun _ hp ↦
          card_tupleWalkFinset_repeat_le G hΔ (mem_filter.mp hp).2).trans_eq
            (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _
              ((card_le_card (filter_subset _ _)).trans_eq (by simp [sq])))) _

private lemma isTupleWalk_adj {V : Type*} {G : SimpleGraph V} :
    ∀ {ℓ : ℕ} {w : Fin (ℓ + 1) → V}, IsTupleWalk G ℓ w →
      ∀ {k : ℕ} (hk : k < ℓ), G.Adj (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩)
  | 0, _, _, _, hk => by omega
  | _ + 1, _, hw, k, hk => hw ⟨k, hk⟩

private def walkOfTuple {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {w : Fin (ℓ + 1) → V}
    (hw : IsTupleWalk G ℓ w) : ∀ k : ℕ, (hk : k ≤ ℓ) → G.Walk (w 0) (w ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => SimpleGraph.Walk.copy .nil rfl (congrArg w (Fin.ext (Nat.zero_mod (ℓ + 1)).symm))
  | k + 1, hk => (walkOfTuple hw k (by omega)).concat (isTupleWalk_adj hw (by omega))

private lemma walkOfTuple_length {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {w : Fin (ℓ + 1) → V}
    (hw : IsTupleWalk G ℓ w) : ∀ k (hk : k ≤ ℓ), (walkOfTuple hw k hk).length = k
  | 0, _ => by simp [walkOfTuple]
  | k + 1, hk => by
    dsimp only [walkOfTuple]
    rw [SimpleGraph.Walk.length_concat, walkOfTuple_length hw k (by omega)]

private lemma walkOfTuple_getVert {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {w : Fin (ℓ + 1) → V}
    (hw : IsTupleWalk G ℓ w) : ∀ (k t : ℕ) (ht : t ≤ k) (hk : k ≤ ℓ),
      (walkOfTuple hw k hk).getVert t = w ⟨t, by omega⟩
  | 0, t, ht, _ => by
    obtain rfl : t = 0 := by omega
    simp only [walkOfTuple, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_nil]
    exact congrArg w (Fin.ext (Nat.zero_mod (ℓ + 1)))
  | k + 1, t, ht, hk => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simpa only [walkOfTuple_length hw (k + 1) hk] using
        (walkOfTuple hw (k + 1) hk).getVert_length
    · dsimp only [walkOfTuple]
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append,
        walkOfTuple_length hw k (by omega)]
      split_ifs with h
      · exact walkOfTuple_getVert hw k t (by omega) (by omega)
      · obtain rfl : t = k := by omega
        simp [SimpleGraph.Walk.getVert_zero]

private lemma exists_evenCycle_of_two_injective_tupleWalks {V : Type*}
    {G : SimpleGraph V} {U W : Set V} (hUW : G.IsBipartiteWith U W) {ℓ : ℕ}
    {w₁ w₂ : Fin (ℓ + 1) → V} (hw₁ : IsTupleWalk G ℓ w₁) (hw₂ : IsTupleWalk G ℓ w₂)
    (hinj₁ : Function.Injective w₁) (hinj₂ : Function.Injective w₂)
    (hne : w₁ ≠ w₂) (h0 : w₁ 0 = w₂ 0) (hl : w₁ (Fin.last ℓ) = w₂ (Fin.last ℓ)) :
    ¬ IsEvenCycleFreeUpTo ℓ G := by
  have hpath : ∀ {w : Fin (ℓ + 1) → V} (hw : IsTupleWalk G ℓ w),
      Function.Injective w → (walkOfTuple hw ℓ le_rfl).IsPath := fun hw hinj ↦ by
    rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]; intro i hi j hj hij
    rw [walkOfTuple_length] at hi hj
    rw [walkOfTuple_getVert hw ℓ i hi le_rfl, walkOfTuple_getVert hw ℓ j hj le_rfl] at hij
    exact Fin.ext_iff.mp (hinj hij)
  let p₁ : G.Walk (w₁ 0) (w₁ (Fin.last ℓ)) := walkOfTuple hw₁ ℓ le_rfl
  let p₂ : G.Walk (w₁ 0) (w₁ (Fin.last ℓ)) := (walkOfTuple hw₂ ℓ le_rfl).copy h0.symm hl.symm
  have hne_p : p₁ ≠ p₂ := fun heq ↦ hne (funext fun i ↦ by
    have hget := congrArg (fun q : G.Walk (w₁ 0) (w₁ (Fin.last ℓ)) ↦ q.getVert i.val) heq
    dsimp only [p₁, p₂] at hget
    rwa [SimpleGraph.Walk.getVert_copy, walkOfTuple_getVert hw₁ ℓ i.val (by omega) le_rfl,
      walkOfTuple_getVert hw₂ ℓ i.val (by omega) le_rfl] at hget)
  obtain ⟨w, _, _, c, hcyc, hlen⟩ := (hpath hw₁ hinj₁).exists_isCycle_length_le_add_of_ne
    ((SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath hw₂ hinj₂)) hne_p
  rw [walkOfTuple_length hw₁ ℓ le_rfl,
    (SimpleGraph.Walk.length_copy _ _ _).trans (walkOfTuple_length hw₂ ℓ le_rfl)] at hlen
  have hc3 : 3 ≤ c.length := hcyc.1.three_le_length
  have heven : Even c.length := by
    by_contra hnot; exact (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mp hUW.isBipartite)
      ⟨w, c, hcyc, Nat.not_even_iff_odd.mp hnot⟩
  rcases heven with ⟨k, hk⟩; intro hfree
  exact isEvenCycleFreeUpTo_iff.mp hfree k (by omega) (by omega)
    ((SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < 2 * k)).mpr ⟨w, c, hcyc, by omega⟩)

/-! ### 2. Even-cycle critical-exponent bounds (`THM:graph-critical-point-1`, `-2`) -/

/-- Bipartite critical-exponent bound for the forbidden even-cycle family
`C_{≤ 2ℓ} = {C_4, C_6, ..., C_{2ℓ}}`: for `ℓ ≥ 3` and sufficiently large `n`,
`bipartiteFamilyPNormTuran n n (evenCycleFamily ℓ) (ℓ / (ℓ - 1)) ≤ 52 * 2^p * n^p`. -/
theorem bipartiteFamilyPNormTuran_evenCycleFamily_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop,
      bipartiteFamilyPNormTuran n n (evenCycleFamily ℓ) ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
        52 * (2 : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) *
          (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  set p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ); set ε : ℝ := 1 / (4 * (ℓ : ℝ) ^ 2)
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1) := by
    dsimp only [ε]; rw [div_add_div _ _ (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ((ℓ : ℝ) - 3)]
  have hexp_lt : 1 + (1 / (ℓ : ℝ) + ε) * ((ℓ - 1 : ℕ) : ℝ) < 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; dsimp only [ε]
    field_simp [show (ℓ : ℝ) ≠ 0 by positivity, show 4 * (ℓ : ℝ) ^ 2 ≠ 0 by positivity]
    nlinarith [sq_nonneg ((ℓ : ℝ) - 3)]
  filter_upwards [claim_even_cycle_hom_H hℓ hε0 hε1,
    eventually_const_mul_rpow_lt_rpow (c := 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) hexp_lt,
    eventually_ge_atTop 1] with n hhom hsm hn1
  have hsmall : ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ)) *
      ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε)) ^ (ℓ - 1) < (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε)) (ℓ - 1), ← Real.rpow_mul hn_pos.le,
      show ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ)) *
          (n : ℝ) ^ ((1 / (ℓ : ℝ) + ε) * ((ℓ - 1 : ℕ) : ℝ)) =
        (2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ (1 + (1 / (ℓ : ℝ) + ε) * ((ℓ - 1 : ℕ) : ℝ)) by
        rw [Real.rpow_add hn_pos, Real.rpow_one]; ring]
    simpa only [Real.rpow_two] using hsm
  rw [bipartiteFamilyPNormTuran_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨G₀, ⟨hbip₀, hfree₀⟩, rfl⟩; classical
  change graphNorm G₀ p ≤ 52 * (2 : ℝ) ^ p * (n : ℝ) ^ p; rw [graphNorm_eq_degreePower]
  have hfree_up := isEvenCycleFreeUpTo_iff_free_evenCycleFamily.mpr hfree₀
  by_contra! hgt; have hge : 52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G₀.degreePower p := hgt.le
  have hswap : ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G.degreePower p →
      ∑ v ∈ rightPart n, (G.degree v : ℝ) ^ p ≤ ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p →
      False := fun G _ hbip hfree hGnorm hside ↦ by
    set H := girthCoreGraph G ℓ ε; have hwalk := hhom G hbip hfree hGnorm hside
    set Δ : ℕ := Nat.floor ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε))
    have hΔ : ∀ v, H.degree v ≤ Δ := fun v ↦ Nat.le_floor (girthCoreGraph_degree_le G hn1 v)
    have hbad_le : ((ℓ + 1 : ℕ) : ℝ) ^ 2 *
        ((Fintype.card (Fin n ⊕ Fin n) : ℝ) * (Δ : ℝ) ^ (ℓ - 1)) < (n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ (1 / (ℓ : ℝ) + ε))) (ℓ - 1)
      rw [show (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) by simp [two_mul]]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ)),
        sq_nonneg ((ℓ + 1 : ℕ) : ℝ), hsmall]
    have hcardR : (4 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 <
        (#((tupleWalkFinset H ℓ).filter fun w ↦ Function.Injective w) : ℝ) := by
      have hcast : (H.adjWalkCount ℓ : ℝ) ≤
          (#((tupleWalkFinset H ℓ).filter fun w ↦ Function.Injective w) : ℝ) +
            ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card (Fin n ⊕ Fin n) : ℝ) * (Δ : ℝ) ^ (ℓ - 1)) := by
        exact_mod_cast card_injective_tupleWalkFinset_ge H ℓ hΔ
      linarith
    have h4_ge16 : (16 : ℝ) ≤ (4 : ℝ) ^ (ℓ - 1) :=
      (by norm_num : (16 : ℝ) = 4 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    let InjWalks := (tupleWalkFinset H ℓ).filter fun w ↦ Function.Injective w
    have hcard_lt : Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) < Fintype.card InjWalks := by
      have hprod : (Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) : ℝ) = 4 * (n : ℝ) ^ 2 := by
        simp; ring
      exact_mod_cast (by
        rw [hprod, show Fintype.card InjWalks = #InjWalks from Fintype.card_coe _]
        nlinarith : (Fintype.card ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) : ℝ) <
          (Fintype.card InjWalks : ℝ))
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne_sub, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun q : InjWalks ↦ (q.1 0, q.1 (Fin.last ℓ))) hcard_lt
    exact exists_evenCycle_of_two_injective_tupleWalks
      ⟨hbip.disjoint, fun _ _ hadj ↦ hbip.mem_of_adj (girthCoreGraph_le G ℓ ε hadj)⟩
      (mem_tupleWalkFinset_iff.mp (mem_filter.mp hw₁).1)
      (mem_tupleWalkFinset_iff.mp (mem_filter.mp hw₂).1) (mem_filter.mp hw₁).2
      (mem_filter.mp hw₂).2 (fun h ↦ hne_sub (Subtype.ext h)) (congrArg Prod.fst heq)
      (congrArg Prod.snd heq) (isEvenCycleFreeUpTo_of_le (girthCoreGraph_le G ℓ ε) hfree)
  by_cases hside :
      ∑ v ∈ rightPart n, (G₀.degree v : ℝ) ^ p ≤ ∑ v ∈ leftPart n, (G₀.degree v : ℝ) ^ p
  · exact hswap G₀ hbip₀ hfree_up hge hside
  · let e := Equiv.sumComm (Fin n) (Fin n); let G₀' := G₀.map e.toEmbedding
    have hp_pos : 0 < p := by
      dsimp only [p]; exact div_pos (by positivity) (by exact_mod_cast (by omega : 0 < ℓ - 1))
    have hswap_sum : ∀ {A B : Finset (Fin n ⊕ Fin n)}, B = A.map e.toEmbedding →
        ∑ v ∈ B, (G₀'.degree v : ℝ) ^ p = ∑ v ∈ A, (G₀.degree v : ℝ) ^ p := fun hAB ↦ by
      rw [hAB, sum_map]; exact sum_congr rfl fun v _ ↦ by rw [map_degree_apply G₀ e.toEmbedding v]
    have hleft_eq :
        ∑ v ∈ leftPart n, (G₀'.degree v : ℝ) ^ p = ∑ v ∈ rightPart n, (G₀.degree v : ℝ) ^ p :=
      hswap_sum (by
        ext x; simp only [Finset.mem_map, mem_leftPart_iff, mem_rightPart_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨Sum.inr i, ⟨i, rfl⟩, by simpa [e] using hi⟩,
          fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, by simpa [e] using h⟩⟩)
    have hright_eq :
        ∑ v ∈ rightPart n, (G₀'.degree v : ℝ) ^ p = ∑ v ∈ leftPart n, (G₀.degree v : ℝ) ^ p :=
      hswap_sum (by
        ext x; simp only [Finset.mem_map, mem_leftPart_iff, mem_rightPart_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, ⟨i, rfl⟩, by simpa [e] using hi⟩,
          fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, by simpa [e] using h⟩⟩)
    have hge' : 52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G₀'.degreePower p := by
      rw [← graphNorm_eq_degreePower, graphNorm_map G₀ e.toEmbedding hp_pos,
        graphNorm_eq_degreePower]
      exact hge
    exact hswap G₀' (isBipartiteWith_map_sumComm hbip₀)
      (isEvenCycleFreeUpTo_map e.toEmbedding hfree_up) hge'
      (by rw [hright_eq, hleft_eq]; exact (not_le.mp hside).le)

/-- Theorem 1.4(i) (`arXiv-version.tex`, line 400):
for every `ℓ ≥ 3` and sufficiently large `n`,
`ex_{ℓ/(ℓ-1)}(n, {C_4, C_6, ..., C_{2ℓ}}) ≤ 765 * n ^ (ℓ / (ℓ - 1))`. -/
theorem thm_graph_critical_point_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop,
      graphFamilyPNormTuran n (evenCycleFamily ℓ) ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
        765 * (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  set p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
  have hℓm1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
  have hp_ge1 : 1 ≤ p := by
    dsimp only [p]; rw [le_div_iff₀ hℓm1_pos, one_mul]; exact_mod_cast (by omega : ℓ - 1 ≤ ℓ)
  have hp_le : p ≤ 3 / 2 := by
    dsimp only [p]; rw [div_le_div_iff₀ hℓm1_pos (by norm_num),
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    linarith [show (3 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  filter_upwards [bipartiteFamilyPNormTuran_evenCycleFamily_le hℓ] with n hbip_le
  rw [graphFamilyPNormTuran_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨G, hG_free, rfl⟩; classical
  change graphNorm G p ≤ 765 * (n : ℝ) ^ p; rw [graphNorm_eq_degreePower]
  obtain ⟨S, _, hS_deg⟩ := exists_balanced_bipartite_degreePower_ge G hp_ge1
  have hGpad_le := pad_bipartite_degreePower_le (graphBipartiteSubgraph G S (univ \ S)) S
    (isBipartiteWith_graphBipartiteSubgraph G disjoint_sdiff_self_right)
    (isEvenCycleFreeUpTo_of_le (graphBipartiteSubgraph_le G S (univ \ S))
      (isEvenCycleFreeUpTo_iff_free_evenCycleFamily.mpr hG_free)) (zero_lt_one.trans_le hp_ge1)
  have h4p : (2 : ℝ) ^ p * (2 : ℝ) ^ p ≤ 8 := by
    rw [← Real.rpow_add (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : p + p ≤ 3)).trans_eq
      (by norm_num)
  calc G.degreePower p ≤ (2 : ℝ) ^ p * (graphBipartiteSubgraph G S (univ \ S)).degreePower p :=
        hS_deg
    _ ≤ (2 : ℝ) ^ p * (52 * (2 : ℝ) ^ p * (n : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left (hGpad_le.trans hbip_le) (by positivity)
    _ ≤ 52 * 8 * (n : ℝ) ^ p := by
        rw [show (2 : ℝ) ^ p * (52 * (2 : ℝ) ^ p * (n : ℝ) ^ p) =
          52 * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * (n : ℝ) ^ p by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4p (by norm_num)) (by positivity)
    _ ≤ 765 * (n : ℝ) ^ p := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Theorem 1.4(ii) (`arXiv-version.tex`, line 401):
for sufficiently large `n`, `ex_{3/2}(n, C_6) ≤ 2164 * n ^ (3 / 2)`. -/
theorem thm_graph_critical_point_two :
    ∀ᶠ n : ℕ in atTop,
      singleGraphPNormTuran n (SimpleGraph.cycleGraph 6) (3 / 2 : ℝ) ≤
        2164 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hbip3 := bipartiteFamilyPNormTuran_evenCycleFamily_le (ℓ := 3) le_rfl
  rw [show ((3 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) = (3 / 2 : ℝ) by norm_num] at hbip3
  filter_upwards [hbip3] with n hbip_le
  rw [singleGraphPNormTuran_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨G, hG_free, rfl⟩; classical
  change graphNorm G (3 / 2) ≤ 2164 * (n : ℝ) ^ (3 / 2 : ℝ); rw [graphNorm_eq_degreePower]
  obtain ⟨S, _, hS_deg⟩ := exists_balanced_bipartite_degreePower_ge G (p := 3 / 2) (by norm_num)
  let Gbip := graphBipartiteSubgraph G S (univ \ S)
  obtain ⟨H, hHG, hH_free, hH_deg⟩ := thm_furedi_naor_verstraete Gbip
    (isBipartiteWith_graphBipartiteSubgraph G disjoint_sdiff_self_right).isBipartite
    (free_of_le (graphBipartiteSubgraph_le G S (univ \ S)) hG_free)
  have hGbip_le_H :
      Gbip.degreePower (3 / 2) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * H.degreePower (3 / 2) := by
    rw [SimpleGraph.degreePower_def, SimpleGraph.degreePower_def, mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    calc (Gbip.degree v : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (H.degree v : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [hH_deg v]) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (H.degree v : ℝ) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have hH_bip : H.IsBipartiteWith (S : Set (Fin n)) ((univ \ S : Finset (Fin n)) : Set (Fin n)) :=
    ⟨Finset.disjoint_coe.mpr disjoint_sdiff_self_right, fun _ _ hadj ↦
      (isBipartiteWith_graphBipartiteSubgraph G disjoint_sdiff_self_right).mem_of_adj (hHG hadj)⟩
  have hHpad_le :=
    pad_bipartite_degreePower_le (ℓ := 3) H S hH_bip hH_free (p := 3 / 2) (by norm_num)
  have h2cube : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 32 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : (3 / 2 : ℝ) + 3 / 2 + 3 / 2 ≤ 5)).trans_eq (by norm_num)
  calc G.degreePower (3 / 2) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * Gbip.degreePower (3 / 2) := hS_deg
    _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) *
          (52 * (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hGbip_le_H.trans (mul_le_mul_of_nonneg_left
          (hHpad_le.trans hbip_le) (by positivity))) (by positivity)
    _ ≤ 52 * 32 * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) *
          (52 * (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) = 52 *
          ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) *
          (n : ℝ) ^ (3 / 2 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2cube (by norm_num))
          (by positivity)
    _ ≤ 2164 * (n : ℝ) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### 3. Critical $s$-bounded bipartite bound (`THM:graph-critical-point-3`) & main theorem -/

private lemma card_choose_div_le_factorial {n a s : ℕ} (ha1 : 1 ≤ a) (has : a ≤ s)
    (hn : s.factorial ≤ n) : (n.choose a : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s))]
  rcases eq_or_lt_of_le has with rfl | hlt
  · exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose] :
      n.choose a * a.factorial = n.descFactorial a).symm ▸ Nat.descFactorial_le_pow n a
  · have h12 := (Nat.choose_le_pow n a).trans
      (Nat.pow_le_pow_right ((Nat.factorial_pos s).trans_le hn) (Nat.le_pred_of_lt hlt))
    have h4 : n ^ (s - 1) * n = n ^ s := by rw [← pow_succ, Nat.sub_add_cancel (ha1.trans has)]
    exact_mod_cast
      (Nat.mul_le_mul_right s.factorial h12).trans ((Nat.mul_le_mul_left _ hn).trans_eq h4)

/-- Theorem 1.4(iii) (`arXiv-version.tex`, lines 402–406):
for every `s : ℕ`, every finite `s`-bounded bipartite graph `F` on `W`, and sufficiently large `n`,
`ex_s(n, F) ≤ 2 * (|W|^s / s! + |W|) * n^s`. -/
theorem thm_graph_critical_point_three {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {s : ℕ}
    (hF : IsSBoundedBipartite F s) :
    ∀ᶠ n : ℕ in atTop,
      singleGraphPNormTuran n F (s : ℝ) ≤
        2 * (((Fintype.card W : ℝ) ^ s) / (s.factorial : ℝ) + (Fintype.card W : ℝ)) *
          (n : ℝ) ^ s := by
  classical
  rcases isSBoundedBipartite_iff.mp hF with ⟨W₁, W₂, hWdisj, hWunion, hWbip, hWdeg⟩
  set t : ℕ := Fintype.card W
  have ht_eq : #W₁ + #W₂ = t := by rw [← card_union_of_disjoint hWdisj, hWunion, card_univ]
  set C : ℝ := 2 * (((t : ℝ) ^ s) / (s.factorial : ℝ) + (t : ℝ))
  filter_upwards [eventually_ge_atTop (max t (max s.factorial 1))] with n hn
  have hn_t : t ≤ n := le_trans (le_max_left _ _) hn
  have hn_fac : s.factorial ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : 0 < n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rw [singleGraphPNormTuran_def]; refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨G, hG_free, rfl⟩; change graphNorm G (s : ℝ) ≤ C * (n : ℝ) ^ s
  rw [graphNorm_eq_degreePower]; by_contra! hgt; set a : ℕ := min s #W₁
  by_cases ha0 : a = 0
  · have hno_adj : ∀ u v : W, ¬ F.Adj u v := fun u v hadj ↦ by
      rcases (by omega : s = 0 ∨ #W₁ = 0) with rfl | hW₁_zero
      · rcases hWbip.mem_of_adj hadj with ⟨_, hv⟩ | ⟨hu, _⟩
        · have hdv := hWdeg v (mem_coe.mp hv)
          have hpos : 0 < F.degree v := by
            rw [← F.card_neighborFinset_eq_degree, card_pos]
            exact ⟨u, (F.mem_neighborFinset _ _).mpr hadj.symm⟩
          omega
        · have hdu := hWdeg u (mem_coe.mp hu)
          have hpos : 0 < F.degree u := by
            rw [← F.card_neighborFinset_eq_degree, card_pos]
            exact ⟨v, (F.mem_neighborFinset _ _).mpr hadj⟩
          omega
      · have hW₁_empty : W₁ = ∅ := card_eq_zero.mp hW₁_zero
        rcases hWbip.mem_of_adj hadj with ⟨hu, _⟩ | ⟨_, hv⟩ <;>
          [exact notMem_empty u (hW₁_empty ▸ mem_coe.mp hu);
            exact notMem_empty v (hW₁_empty ▸ mem_coe.mp hv)]
    let f_emb := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hn_t)
    exact hG_free ⟨{
      toHom := { toFun := f_emb, map_rel' := fun {u v} hadj ↦ False.elim (hno_adj u v hadj) }
      injective' := f_emb.injective }⟩
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    let X : (Fin s → Fin n) → Finset (Fin n) :=
      fun ω ↦ univ.filter fun u ↦ ∀ i : Fin s, G.Adj u (ω i)
    let Bad : Finset (Finset (Fin n)) := (univ.powersetCard a).filter fun S ↦
      #(univ.filter fun w : Fin n ↦ ∀ u ∈ S, G.Adj u w) < t
    let Y : (Fin s → Fin n) → Finset (Finset (Fin n)) := fun ω ↦ Bad.filter fun S ↦ S ⊆ X ω
    have hX_sum : ∑ ω : Fin s → Fin n, (#(X ω) : ℝ) = G.degreePower (s : ℝ) := by
      have hnat : ∑ ω : Fin s → Fin n, #(X ω) = ∑ u : Fin n, G.degree u ^ s := by
        simp_rw [X, card_eq_sum_ones, sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun u _ ↦ ?_; rw [← sum_filter, ← card_eq_sum_ones]
        have hbij : #(univ.filter fun ω : Fin s → Fin n ↦ ∀ i : Fin s, G.Adj u (ω i)) =
            #(Fintype.piFinset fun _ : Fin s ↦ G.neighborFinset u) :=
          card_bij (fun ω _ ↦ ω) (fun _ hω ↦ Fintype.mem_piFinset.mpr fun i ↦
            (G.mem_neighborFinset _ _).mpr ((mem_filter.mp hω).2 i)) (fun _ _ _ _ h ↦ h)
            fun ω hω ↦ ⟨ω, mem_filter.mpr ⟨mem_univ _, fun i ↦
              (G.mem_neighborFinset _ _).mp (Fintype.mem_piFinset.mp hω i)⟩, rfl⟩
        rw [hbij, Fintype.card_piFinset, prod_const, card_fin, G.card_neighborFinset_eq_degree]
      rw [SimpleGraph.degreePower_def]
      exact_mod_cast
        (by simpa using hnat : (∑ ω : Fin s → Fin n, #(X ω)) = ∑ u : Fin n, G.degree u ^ s)
    have hY_sum :
        ∑ ω : Fin s → Fin n, (#(Y ω) : ℝ) ≤ ((t : ℝ) ^ s / (s.factorial : ℝ)) * (n : ℝ) ^ s := by
      have hnat : ∑ ω : Fin s → Fin n, #(Y ω) ≤ #Bad * t ^ s := by
        calc ∑ ω : Fin s → Fin n, #(Y ω)
            = ∑ ω : Fin s → Fin n, ∑ S ∈ Bad, if S ⊆ X ω then 1 else 0 :=
              sum_congr rfl fun _ _ ↦ by dsimp only [Y]; rw [card_eq_sum_ones, sum_filter]
          _ = ∑ S ∈ Bad, ∑ ω : Fin s → Fin n, if S ⊆ X ω then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ _S ∈ Bad, t ^ s := sum_le_sum fun S hS ↦ by
              set N := univ.filter fun w : Fin n ↦ ∀ u ∈ S, G.Adj u w
              have hle : ∑ ω : Fin s → Fin n, (if S ⊆ X ω then 1 else 0) ≤
                  #(Fintype.piFinset fun _ : Fin s ↦ N) := by
                rw [← sum_filter, ← card_eq_sum_ones]
                refine card_le_card_of_injOn (fun ω ↦ ω) (fun ω hω ↦ Fintype.mem_piFinset.mpr
                  fun i ↦ mem_filter.mpr ⟨mem_univ _, fun u hu ↦
                    (mem_filter.mp ((mem_filter.mp (mem_coe.mp hω)).2 hu)).2 i⟩)
                  fun _ _ _ _ h ↦ h
              rw [Fintype.card_piFinset, prod_const, card_fin] at hle
              exact hle.trans (Nat.pow_le_pow_left (mem_filter.mp hS).2.le s)
          _ = #Bad * t ^ s := by rw [sum_const, smul_eq_mul]
      have hBad_le : (#Bad : ℝ) ≤ (n.choose a : ℝ) := by
        exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq
          (by rw [card_powersetCard, card_univ, Fintype.card_fin])
      calc ∑ ω : Fin s → Fin n, (#(Y ω) : ℝ) ≤ (#Bad : ℝ) * (t : ℝ) ^ s := by exact_mod_cast hnat
        _ ≤ ((n : ℝ) ^ s / (s.factorial : ℝ)) * (t : ℝ) ^ s := mul_le_mul_of_nonneg_right
            (hBad_le.trans (card_choose_div_le_factorial ha1 (min_le_left _ _) hn_fac))
            (by positivity)
        _ = ((t : ℝ) ^ s / (s.factorial : ℝ)) * (n : ℝ) ^ s := by ring
    obtain ⟨ω, hω⟩ : ∃ ω : Fin s → Fin n, (t : ℝ) ≤ (#(X ω) : ℝ) - (#(Y ω) : ℝ) := by
      have hdiff : (t : ℝ) * (n : ℝ) ^ s ≤ ∑ ω : Fin s → Fin n, ((#(X ω) : ℝ) - (#(Y ω) : ℝ)) := by
        rw [sum_sub_distrib, hX_sum]
        have : 0 ≤ ((t : ℝ) ^ s / (s.factorial : ℝ) + (t : ℝ)) * (n : ℝ) ^ s := by positivity
        linarith [hgt.le]
      by_contra! hall
      have hlt := sum_lt_sum_of_nonempty
        (univ_nonempty : (univ : Finset (Fin s → Fin n)).Nonempty) fun ω _ ↦ hall ω
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, mul_comm, Fintype.card_fin] at hlt; linarith
    let fdel : Finset (Fin n) → Fin n := fun S ↦ if hS : S.Nonempty then hS.choose else ⟨0, hn_pos⟩
    have hfdel : ∀ S ∈ Y ω, fdel S ∈ S := fun S hS ↦ by
      have hSne : S.Nonempty := card_pos.mp
        (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hS).1).1).2]; omega)
      simp only [fdel, hSne, ↓reduceDIte]; exact hSne.choose_spec
    set X' : Finset (Fin n) := X ω \ (Y ω).image fdel
    have hX'_card : t ≤ #X' := by
      have h1 : #(X ω) ≤ #X' + #((Y ω).image fdel) := card_le_card_sdiff_add_card
      have h2 : #((Y ω).image fdel) ≤ #(Y ω) := card_image_le
      have hω' : t + #(Y ω) ≤ #(X ω) := by
        exact_mod_cast (show (t : ℝ) + (#(Y ω) : ℝ) ≤ (#(X ω) : ℝ) by linarith)
      omega
    have hX'_good : ∀ S ⊆ X', #S = a → t ≤ #(univ.filter fun w : Fin n ↦ ∀ u ∈ S, G.Adj u w) := by
      intro S hSX' hScard; by_contra! hlt
      have hS_Y : S ∈ Y ω := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hScard⟩, hlt⟩,
          hSX'.trans sdiff_subset⟩
      exact (mem_sdiff.mp (hSX' (hfdel S hS_Y))).2 (mem_image.mpr ⟨S, hS_Y, rfl⟩)
    obtain ⟨g₁_sub, hg₁_inj⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa [Fintype.card_coe] using (by omega : #W₁ ≤ #X') : Fintype.card W₁ ≤ Fintype.card X')
    let f₁ : W₁ → Fin n := fun x ↦ (g₁_sub x).1
    have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦ hg₁_inj (Subtype.ext h)
    let m := #W₂; let eW₂ : Fin m ≃ W₂ := W₂.equivFin.symm
    have hgreedy : ∀ k ≤ m, ∃ f₂ : Fin k → Fin n, Function.Injective f₂ ∧
        (∀ i : Fin k, f₂ i ∉ W₁.attach.image f₁) ∧
        (∀ (i : Fin k) (x : W₁) (hi : k ≤ m), F.Adj x.1 (eW₂ (Fin.castLE hi i)).1 →
          G.Adj (f₁ x) (f₂ i)) := fun k ↦ by
      induction k with
      | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ k ih =>
        intro hk; obtain ⟨f₂, hf₂_inj, hf₂_disj, hf₂_adj⟩ := ih (Nat.le_of_succ_le hk)
        let w₂ : W := (eW₂ ⟨k, hk⟩).1
        let N₁ : Finset (Fin n) := (W₁.attach.filter fun x ↦ F.Adj x.1 w₂).image f₁
        have hN₁_card : #N₁ ≤ a := by
          have hle_deg : #(W₁.attach.filter fun x ↦ F.Adj x.1 w₂) ≤ F.degree w₂ := by
            rw [← F.card_neighborFinset_eq_degree]
            exact card_le_card_of_injOn Subtype.val (fun _ hx ↦
              (F.mem_neighborFinset _ _).mpr ((mem_filter.mp (mem_coe.mp hx)).2.symm))
              (fun _ _ _ _ h ↦ Subtype.ext h)
          exact card_image_le.trans (le_min (hle_deg.trans (hWdeg w₂ (eW₂ ⟨k, hk⟩).2))
            (by simpa using card_filter_le W₁.attach (fun x ↦ F.Adj x.1 w₂)))
        obtain ⟨S, hN₁S, hSX', hScard⟩ := Finset.exists_subsuperset_card_eq
          (Finset.image_subset_iff.mpr fun x _ ↦ (g₁_sub x).2) hN₁_card (by omega : a ≤ #X')
        let Cands := univ.filter fun w : Fin n ↦ ∀ u ∈ S, G.Adj u w
        let Used := W₁.attach.image f₁ ∪ univ.image f₂
        have hUsed_lt : #Used < t := by
          have h1 : #(W₁.attach.image f₁) ≤ #W₁ := card_image_le.trans (by rw [card_attach])
          have h2 : #(univ.image f₂) ≤ k :=
            card_image_le.trans (by rw [card_univ, Fintype.card_fin])
          have h3 : #Used ≤ #(W₁.attach.image f₁) + #(univ.image f₂) := card_union_le _ _; omega
        obtain ⟨w_new, hw_new⟩ := card_pos.mp (by
          have h1 : #Cands ≤ #(Cands \ Used) + #Used := card_le_card_sdiff_add_card
          have h2 : t ≤ #Cands := hX'_good S hSX' hScard; omega : 0 < #(Cands \ Used))
        rcases mem_sdiff.mp hw_new with ⟨hw_Cands, hw_notUsed⟩
        have hw_not₂ : ∀ j : Fin k, f₂ j ≠ w_new := fun j h ↦
          hw_notUsed (mem_union_right _ (mem_image.mpr ⟨j, mem_univ j, h⟩))
        refine ⟨Fin.snoc f₂ w_new, Fin.lastCases
          (Fin.lastCases (fun _ ↦ rfl) fun j' hij ↦ by
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact False.elim (hw_not₂ j' hij.symm))
          (fun i' ↦ Fin.lastCases (fun hij ↦ by
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact False.elim (hw_not₂ i' hij))
            fun j' hij ↦ by
              simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hf₂_inj hij)),
          Fin.lastCases (by simpa using fun h ↦ hw_notUsed (mem_union_left _ h))
            (fun j ↦ by simpa [Fin.snoc_castSucc] using hf₂_disj j),
          fun i x _ hadj ↦ Fin.lastCases (fun hadj' ↦ by
            simp only [Fin.snoc_last]
            exact (mem_filter.mp hw_Cands).2 (f₁ x)
              (hN₁S (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_attach _ x, hadj'⟩, rfl⟩)))
            (fun j hadj' ↦ by
              simpa [Fin.snoc_castSucc] using hf₂_adj j x (Nat.le_of_succ_le hk) hadj') i hadj⟩
    obtain ⟨f₂, hf₂_inj, hf₂_disj, hf₂_adj⟩ := hgreedy m le_rfl
    let f : W → Fin n := fun w ↦ if hw : w ∈ W₁ then f₁ ⟨w, hw⟩
      else f₂ (eW₂.symm ⟨w, (mem_union.mp (hWunion ▸ mem_univ w)).resolve_left hw⟩)
    refine hG_free ⟨{
      toHom := { toFun := f, map_rel' := fun {u v} hadj ↦ ?_ },
      injective' := fun u v huv ↦ by
        change f u = f v at huv
        by_cases hu : u ∈ W₁ <;> by_cases hv : v ∈ W₁ <;> simp only [f, hu, hv, ↓reduceDIte] at huv
        · exact congrArg Subtype.val (hf₁_inj huv)
        · exact False.elim (hf₂_disj _
            (by rw [← huv]; exact mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩))
        · exact False.elim (hf₂_disj _
            (by rw [huv]; exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩))
        · exact congrArg Subtype.val (eW₂.symm.injective (hf₂_inj huv)) }⟩
    rcases hWbip.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu₁ : u ∈ W₁ := mem_coe.mp hu
      have hv₁ : v ∉ W₁ := Finset.disjoint_right.mp hWdisj (mem_coe.mp hv)
      simp only [f, hu₁, hv₁, ↓reduceDIte]
      exact hf₂_adj (eW₂.symm ⟨v, mem_coe.mp hv⟩) ⟨u, hu₁⟩ le_rfl (by simpa [eW₂] using hadj)
    · have hv₁ : v ∈ W₁ := mem_coe.mp hv
      have hu₁ : u ∉ W₁ := Finset.disjoint_right.mp hWdisj (mem_coe.mp hu)
      simp only [f, hv₁, hu₁, ↓reduceDIte]
      exact (hf₂_adj (eW₂.symm ⟨u, mem_coe.mp hu⟩) ⟨v, hv₁⟩ le_rfl
        (by simpa [eW₂] using hadj.symm)).symm

/-- Theorem 1.4 (`arXiv-version.tex`, lines 397–408):
bundled critical-exponent $p$-norm Turán bounds for $C_{\le 2\ell}$, $C_6$, and $s$-bounded
bipartite graphs for sufficiently large $n$. -/
theorem thm_graph_critical_point :
    (∀ ℓ : ℕ, 3 ≤ ℓ →
      ∀ᶠ n : ℕ in atTop,
        graphFamilyPNormTuran n (evenCycleFamily ℓ) ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
          765 * (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop,
      singleGraphPNormTuran n (SimpleGraph.cycleGraph 6) (3 / 2 : ℝ) ≤
        2164 * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
      {s : ℕ}, IsSBoundedBipartite F s →
      ∀ᶠ n : ℕ in atTop,
        singleGraphPNormTuran n F (s : ℝ) ≤
          2 * (((Fintype.card W : ℝ) ^ s) / (s.factorial : ℝ) + (Fintype.card W : ℝ)) *
            (n : ℝ) ^ s) :=
  ⟨fun _ hℓ ↦ thm_graph_critical_point_one hℓ, thm_graph_critical_point_two,
    fun _ _ _ hF ↦ thm_graph_critical_point_three hF⟩

/-- Unconditional non-degenerate witness showing that the complete bipartite graph `K_{2, 3}`
(`completeBipartiteGraph (Fin 2) (Fin 3)`) is `2`-bounded bipartite (`IsSBoundedBipartite`),
and therefore satisfies the `s = 2` bound of `thm_graph_critical_point_three`. -/
theorem isSBoundedBipartite_completeBipartiteGraph_witness :
    IsSBoundedBipartite (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ∀ᶠ n : ℕ in atTop,
        singleGraphPNormTuran n (completeBipartiteGraph (Fin 2) (Fin 3)) (2 : ℝ) ≤
          2 * (((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) ^ 2) / ((2 : ℕ).factorial : ℝ) +
            (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ)) * (n : ℝ) ^ 2 := by
  have hsb : IsSBoundedBipartite (completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
    refine isSBoundedBipartite_iff.mpr
      ⟨univ.image Sum.inl, univ.image Sum.inr, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      rintro _ hx hy
      rcases mem_image.mp hx with ⟨a, _, rfl⟩
      rcases mem_image.mp hy with ⟨b, _, hb⟩
      cases hb
    · ext x
      cases x <;> simp
    · refine ⟨?_, fun u v hadj ↦ ?_⟩
      · rw [Set.disjoint_left]
        intro x hx hy
        simp only [mem_coe, mem_image, mem_univ, true_and] at hx hy
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, hb⟩
        cases hb
      · rcases u with a | b <;> rcases v with c | d
        · simp at hadj
        · exact Or.inl ⟨mem_coe.mpr (mem_image_of_mem _ (mem_univ _)),
            mem_coe.mpr (mem_image_of_mem _ (mem_univ _))⟩
        · exact Or.inr ⟨mem_coe.mpr (mem_image_of_mem _ (mem_univ _)),
            mem_coe.mpr (mem_image_of_mem _ (mem_univ _))⟩
        · simp at hadj
    · intro v hv
      rcases mem_image.mp hv with ⟨b, _, rfl⟩
      have hdeg : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr b) = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hEq : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborFinset (Sum.inr b) =
            univ.image Sum.inl := by
          ext x
          cases x with
          | inl a => simp
          | inr c => simp
        rw [hEq, card_image_of_injective _ Sum.inl_injective, card_fin]
      exact hdeg.le
  exact ⟨hsb, thm_graph_critical_point_three hsb⟩

end Papers.arxiv_2411_15579
