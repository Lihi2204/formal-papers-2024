module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Benediktovich, "Spectral
   conditions of pancyclicity for t-tough graphs", arXiv:2406.17089,
   https://arxiv.org/abs/2406.17089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17089.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos
import Papers.arxiv_2406_17089.Closure
import Papers.arxiv_2406_17089.Pancyclicity

/-!
# Edge-Number Pancyclicity Condition for `t`-Tough Graphs (Theorem 2.1, arXiv:2406.17089)

This module proves **Theorem 2.1** of Vladimir I. Benediktovich, *"Spectral conditions of
pancyclicity for `t`-tough graphs"* (`arXiv:2406.17089`), unconditionally under standard Lean
axioms: every simple connected `t`-tough graph of order `n` and size
`m ≥ (n - 2t).choose 2 + 3 t^2` is pancyclic (and hence pancyclic or bipartite) when:

1. `t = 1` and `n ≥ 7`;
2. `t = 2` and `n ≥ 16`;
3. `t = 3` and `n ≥ 28`.

## Main results

* `Papers.arxiv_2406_17089.isHamiltonian_of_isTough_one_of_card_edgeFinset`,
  `Papers.arxiv_2406_17089.isHamiltonian_of_isTough_two_of_card_edgeFinset`,
  `Papers.arxiv_2406_17089.isHamiltonian_of_isTough_three_of_card_edgeFinset`:
  Hamiltonicity for each of the three parameter regimes via `(n - c)`-closure stability,
  degree-sum deficit analysis, toughness cutset bounds, and Chvátal–Erdős.
* `Papers.arxiv_2406_17089.isPancyclic_of_isTough_of_card_edgeFinset`: strengthened pancyclicity
  conclusion (since `4 m > n^2` in all three regimes, Bondy's 1971 theorem yields pancyclicity).
* `Papers.arxiv_2406_17089.theorem_2_1_one`, `Papers.arxiv_2406_17089.theorem_2_1_two`,
  `Papers.arxiv_2406_17089.theorem_2_1_three`, `Papers.arxiv_2406_17089.theorem_2_1`:
  **Theorem 2.1** (`arXiv:2406.17089`).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2406_17089

/-! ### 1. Combinatorial Graph Helpers -/

section Helpers

variable {V : Type*}

/-- Deleting one edge increases the number of connected components by at most `1`. -/
private lemma natCard_connectedComponent_deleteEdges_singleton_le [Finite V]
    (G : SimpleGraph V) (a b : V) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent ≤
      Nat.card G.ConnectedComponent + 1 := by
  classical
  let G' := G.deleteEdges {s(a, b)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le {s(a, b)}
  let φ : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
  have hreach_split : ∀ {x y : V} (p : G.Walk x y),
      G'.Reachable x y ∨ (G'.Reachable x a ∧ G'.Reachable b y) ∨
        (G'.Reachable x b ∧ G'.Reachable a y) := by
    intro x y p
    induction p with
    | nil => exact .inl Reachable.rfl
    | @cons x z y hadj q ih =>
      by_cases he : s(x, z) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact .inr (.inl ⟨Reachable.rfl, h1⟩)
          · exact .inl (h1.symm.trans h2)
          · exact .inl h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact .inr (.inr ⟨Reachable.rfl, h1⟩)
          · exact .inl h2
          · exact .inl (h1.symm.trans h2)
      · have hadj' : G'.Adj x z :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun h ↦ he (Set.mem_singleton_iff.mp h)⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (hadj'.reachable.trans h1)
        · exact .inr (.inl ⟨hadj'.reachable.trans h1, h2⟩)
        · exact .inr (.inr ⟨hadj'.reachable.trans h1, h2⟩)
  let cb : G'.ConnectedComponent := G'.connectedComponentMk b
  let S : Set G'.ConnectedComponent := ({cb} : Set G'.ConnectedComponent)ᶜ
  have hinj : Set.InjOn φ S := by
    intro C₁ hC₁ C₂ hC₂ hEq
    obtain ⟨v₁, rfl⟩ := C₁.exists_rep
    obtain ⟨v₂, rfl⟩ := C₂.exists_rep
    have hreachG : G.Reachable v₁ v₂ := ConnectedComponent.exact hEq
    obtain ⟨p⟩ := hreachG
    rcases hreach_split p with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ConnectedComponent.sound h1
    · exact (hC₂ (Set.mem_singleton_iff.mpr (ConnectedComponent.sound h2.symm))).elim
    · exact (hC₁ (Set.mem_singleton_iff.mpr (ConnectedComponent.sound h1))).elim
  have hS_le : S.ncard ≤ Nat.card G.ConnectedComponent := by
    have h2 : (φ '' S).ncard ≤ Nat.card G.ConnectedComponent := by
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
    have h3 : (Set.range (S.domRestrict φ)).ncard = S.ncard := by
      rw [Set.ncard_range_of_injective (Set.injOn_iff_injective.mp hinj), Nat.card_coe_set_eq]
    rw [Set.range_domRestrict] at h3
    exact h3 ▸ h2
  have hsum := Set.ncard_add_ncard_compl ({cb} : Set G'.ConnectedComponent)
  rw [Set.ncard_singleton] at hsum
  dsimp only [S, G'] at hS_le hsum
  omega

/-- Lower bound on connected components in terms of vertices and edges: `|V| ≤ c(G) + |E(G)|`. -/
private lemma card_le_natCard_connectedComponent_add_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ Nat.card G.ConnectedComponent + G.edgeFinset.card := by
  classical
  suffices hall : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → Fintype.card V ≤ Nat.card H.ConnectedComponent + m from
    hall G.edgeFinset.card G rfl
  intro m
  induction m with
  | zero =>
    intro H _ hm
    have hbot : H = ⊥ := H.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm)
    subst hbot
    have hbij : Function.Bijective (⊥ : SimpleGraph V).connectedComponentMk :=
      ⟨fun _ _ h ↦ by simpa [reachable_bot] using ConnectedComponent.exact h, Quot.mk_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, add_zero]
  | succ m ih =>
    intro H _ hm
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | h a b =>
      let H' := H.deleteEdges {s(a, b)}
      have hcardH' : H'.edgeFinset.card = m := by
        have hEq : H'.edgeFinset = H.edgeFinset.erase s(a, b) := by
          ext e'; simp only [H', mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
            Set.mem_singleton_iff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem he, hm]; omega
      have h1 := ih H' hcardH'
      have h2 := natCard_connectedComponent_deleteEdges_singleton_le H a b
      dsimp only [H'] at h1
      omega

/-- Helper counting isolated vertices in `H - W` with an extra witness `y ∉ W ∪ I`. -/
private lemma card_connectedComponent_induce_compl_ge_of_isolated [Finite V]
    {H : SimpleGraph V} {W I : Finset V} {y : V}
    (hdisj : Disjoint I W) (hyW : y ∉ W) (hyI : y ∉ I)
    (hisol : ∀ z ∈ I, ∀ u : V, H.Adj z u → u ∈ W) :
    I.card + 1 ≤ Nat.card (H.induce (W : Set V)ᶜ).ConnectedComponent := by
  classical
  let g : Option ↑I → (H.induce (W : Set V)ᶜ).ConnectedComponent
    | none => (H.induce (W : Set V)ᶜ).connectedComponentMk ⟨y, hyW⟩
    | some z => (H.induce (W : Set V)ᶜ).connectedComponentMk
        ⟨z.1, Finset.disjoint_left.mp hdisj z.2⟩
  have hreach_isol : ∀ (z : ↑I) (w : ↑(W : Set V)ᶜ),
      (H.induce (W : Set V)ᶜ).Reachable ⟨z.1, Finset.disjoint_left.mp hdisj z.2⟩ w → w.1 = z.1 := by
    intro z w ⟨q⟩
    cases q with
    | nil => rfl
    | @cons _ b _ hadj _ => exact (b.2 (hisol z.1 z.2 b.1 hadj)).elim
  have hginj : Function.Injective g := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some z =>
        have hEq : y = z.1 := hreach_isol z ⟨y, hyW⟩ (ConnectedComponent.exact hab).symm
        exact (hyI (hEq ▸ z.2)).elim
    | some z =>
      cases b with
      | none =>
        have hEq : y = z.1 := hreach_isol z ⟨y, hyW⟩ (ConnectedComponent.exact hab)
        exact (hyI (hEq ▸ z.2)).elim
      | some z' =>
        have hEq := hreach_isol z ⟨z'.1, Finset.disjoint_left.mp hdisj z'.2⟩
          (ConnectedComponent.exact hab)
        exact congrArg some (Subtype.ext hEq.symm)
  have hle := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe] at hle
  exact hle

/-- Contradiction when a `1`-tough graph has `|I|` isolated vertices in `H - W` plus an extra
vertex `y ∉ W ∪ I`, with `|W| < |I| + 1`. -/
private lemma false_of_isTough_one_of_isolated [Finite V] {H : SimpleGraph V}
    (ht : H.IsTough 1) {W I : Finset V} {y : V}
    (hdisj : Disjoint I W) (hyW : y ∉ W) (hyI : y ∉ I)
    (hisol : ∀ z ∈ I, ∀ u : V, H.Adj z u → u ∈ W) (hpos : 1 ≤ I.card)
    (hcard : W.card < I.card + 1) : False := by
  have hc_ge := card_connectedComponent_induce_compl_ge_of_isolated hdisj hyW hyI hisol
  have htough := (SimpleGraph.isTough_iff.mp ht) (W : Set V) (by omega)
  rw [Set.ncard_coe_finset] at htough
  have hcR : ((I.card + 1 : ℕ) : ℝ) ≤
      (Nat.card (H.induce (W : Set V)ᶜ).ConnectedComponent : ℝ) := by
    exact_mod_cast hc_ge
  have hWR : (W.card : ℝ) < ((I.card + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  linarith

/-- Cardinality of the complement subtype of a `Finset` in a `Fintype`. -/
private lemma card_coe_compl_finset [Fintype V] [DecidableEq V] (C : Finset V) :
    Fintype.card ↑(C : Set V)ᶜ = Fintype.card V - C.card := by
  rw [Fintype.card_of_subtype (univ \ C) (fun x ↦ by simp),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Convenience identity `2 * (n - a).choose 2 = (n - a) * (n - b)` when `b = a + 1`. -/
private lemma two_mul_choose_two_sub (n a b : ℕ) (hb : b = a + 1) :
    2 * (n - a).choose 2 = (n - a) * (n - b) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - a)).two_dvd,
    Nat.sub_sub, hb]

/-- Sum of degrees in an induced subgraph `H.induce Sᶜ` in terms of `H`-degrees and cross-edges
when every vertex of `C` is adjacent to every vertex of `Cᶜ`. -/
private lemma two_mul_edges_induce_compl_of_complete_join [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V)
    (hjoin : ∀ u ∈ C, ∀ v ∉ C, H.Adj u v) :
    2 * (H.induce (C : Set V)ᶜ).edgeFinset.card + C.card * (Fintype.card V - C.card) =
      ∑ v ∈ univ \ C, H.degree v := by
  classical
  have hdeg_ind : ∀ v : ↑(C : Set V)ᶜ,
      (H.induce (C : Set V)ᶜ).degree v + C.card = H.degree v.1 := fun v ↦ by
    have hvnot : v.1 ∉ C := v.2
    have hpart : H.neighborFinset v.1 =
        C ∪ (H.neighborFinset v.1 \ C) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hw; by_cases hwC : w ∈ C
        · exact .inl hwC
        · exact .inr ⟨hw, hwC⟩
      · rintro (hwC | ⟨hw, _⟩)
        · exact (H.mem_neighborFinset _ _).mpr (hjoin w hwC v.1 hvnot).symm
        · exact hw
    have hdisj : Disjoint C (H.neighborFinset v.1 \ C) := Finset.disjoint_sdiff
    have hcard_in : (H.induce (C : Set V)ᶜ).degree v = (H.neighborFinset v.1 \ C).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
      · rw [mem_neighborFinset] at hw
        exact Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr hw, w.2⟩
      · rw [Finset.mem_sdiff, mem_neighborFinset] at hw
        exact ⟨⟨w, hw.2⟩, ((H.induce (C : Set V)ᶜ).mem_neighborFinset _ _).mpr hw.1, rfl⟩
    rw [← H.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj, hcard_in,
      add_comm]
  have hsum_ind : ∑ v : ↑(C : Set V)ᶜ, ((H.induce (C : Set V)ᶜ).degree v + C.card) =
      ∑ v ∈ univ \ C, H.degree v := by
    calc ∑ v : ↑(C : Set V)ᶜ, ((H.induce (C : Set V)ᶜ).degree v + C.card)
        = ∑ v : ↑(C : Set V)ᶜ, H.degree v.1 := Finset.sum_congr rfl fun v _ ↦ hdeg_ind v
      _ = ∑ v ∈ univ \ C, H.degree v := by
          refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_sdiff.mpr ⟨mem_univ _, v.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
  rw [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, card_coe_compl_finset] at hsum_ind
  linarith

/-- If `C` consists of `r` universal vertices (`r + 1 ≤ card V`), then `H` is
`r`-vertex-connected. -/
private lemma isVertexConnected_of_universal [Fintype V]
    {H : SimpleGraph V} {C : Finset V} (hcard : C.card + 1 ≤ Fintype.card V)
    (huniv : ∀ u ∈ C, ∀ v : V, v ≠ u → H.Adj u v) :
    H.IsVertexConnected C.card := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard, fun S hS ↦ ?_⟩
  rw [← Set.coe_ncard_eq_encard, Nat.cast_lt] at hS
  have hex_u : ∃ u ∈ C, u ∉ S := by
    by_contra! hsub
    have hle : C.card ≤ S.ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite S)
    omega
  obtain ⟨u, huC, huS⟩ := hex_u
  intro a b
  have ha : (H.induce Sᶜ).Reachable ⟨u, huS⟩ a := by
    by_cases h : a.1 = u
    · have heq : (⟨u, huS⟩ : ↑Sᶜ) = a := Subtype.ext h.symm
      rw [heq]
    · exact Adj.reachable (huniv u huC a.1 h)
  have hb : (H.induce Sᶜ).Reachable ⟨u, huS⟩ b := by
    by_cases h : b.1 = u
    · have heq : (⟨u, huS⟩ : ↑Sᶜ) = b := Subtype.ext h.symm
      rw [heq]
    · exact Adj.reachable (huniv u huC b.1 h)
  exact ha.symm.trans hb

end Helpers

/-! ### 2. Unified `(n - c)`-Closed Tough Graph Degree-Sum Analysis -/

section ClosedAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Master structural and degree-sum package for a non-complete `(n - c)`-closed `t`-tough graph
`H` (`1 ≤ t`, `c < t`). Extracts a nonadjacent pair `(x, y)` maximizing `d(x) + d(y)` with
`k = d(x) ≤ d(y)` and partitions `V` into `S_y`, `C`, `M`, together with exact deficit identities
and toughness-forced deficit bounds. -/
private lemma closed_tough_decomposition {H : SimpleGraph V} [DecidableRel H.Adj]
    {t c : ℕ} (ht1 : 1 ≤ t) (hct : c < t) (hne : H ≠ ⊤)
    (hclosed : IsKClosed (Fintype.card V - c) H) (ht : H.IsTough (t : ℝ)) :
    ∃ (k : ℕ) (x y : V) (Sy C M : Finset V),
      let n := Fintype.card V
      2 * t ≤ k ∧
      2 * k ≤ n - c - 1 ∧
      x ∈ Sy ∧ y ∈ M ∧
      k + c ≤ Sy.card ∧
      C.card ≤ k ∧
      k + c + C.card + 1 ≤ n ∧
      Disjoint Sy C ∧ Disjoint Sy M ∧ Disjoint C M ∧
      Sy ∪ C ∪ M = univ ∧
      (∀ z ∈ Sy, H.degree z ≤ k) ∧
      (∀ w ∈ M, H.degree w ≤ n - c - k - 1) ∧
      (∀ u ∈ C, n - c - k ≤ H.degree u) ∧
      (∀ z ∈ Sy, ¬ H.Adj z y) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v) ∧
      (let defS := ∑ z ∈ Sy, (k - H.degree z)
       let defM := ∑ w ∈ M, (n - c - k - 1 - H.degree w)
       let defC := ∑ u ∈ C, (n - 1 - H.degree u)
       2 * H.edgeFinset.card + defS + defM + defC ≤
         (k + c) * k + (n - k - c - C.card) * (n - c - k - 1) + C.card * (n - 1) ∧
       2 * H.edgeFinset.card + defS + defM + defC =
         Sy.card * k + M.card * (n - c - k - 1) + C.card * (n - 1) ∧
       (C.card = k →
         let maxFull := (k - t) / t
         maxFull < Sy.card →
         (k + c - 1) + (Sy.card - maxFull) ≤ defS + defC)) := by
  classical
  set n := Fintype.card V
  have hmindeg : 2 * t ≤ H.minDegree := two_mul_le_minDegree_of_isTough_nat hne ht
  have hn_ge : 2 * t + 2 ≤ n := by
    have hcard := ht.ceil_two_mul_add_two_le_natCard hne
    rw [Nat.card_eq_fintype_card] at hcard
    have hceil : ⌈(2 : ℝ) * (t : ℝ)⌉₊ = 2 * t := by
      rw [show (2 : ℝ) * (t : ℝ) = ((2 * t : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    omega
  obtain ⟨a0, b0, hab0, hnot0⟩ := ne_top_iff_exists_not_adj.mp hne
  let P : Finset (V × V) := univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  obtain ⟨p, hpP, hp_max⟩ := P.exists_max_image (fun p ↦ H.degree p.1 + H.degree p.2)
    ⟨(a0, b0), mem_filter.mpr ⟨mem_univ _, hab0, hnot0⟩⟩
  obtain ⟨x, y, hxy, hnotxy, hdeg_xy, hmax⟩ :
      ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y ∧ H.degree x ≤ H.degree y ∧
        ∀ a b : V, a ≠ b → ¬ H.Adj a b → H.degree a + H.degree b ≤ H.degree x + H.degree y := by
    rw [mem_filter] at hpP
    rcases le_total (H.degree p.1) (H.degree p.2) with hle | hle
    · exact ⟨p.1, p.2, hpP.2.1, hpP.2.2, hle, fun a b hab hnot ↦
        hp_max (a, b) (mem_filter.mpr ⟨mem_univ _, hab, hnot⟩)⟩
    · refine ⟨p.2, p.1, hpP.2.1.symm, fun h ↦ hpP.2.2 h.symm, hle, fun a b hab hnot ↦ ?_⟩
      simpa [add_comm] using hp_max (a, b) (mem_filter.mpr ⟨mem_univ _, hab, hnot⟩)
  have hsum_le : H.degree x + H.degree y ≤ n - c - 1 := by
    by_contra! hgt
    have hge : n - c ≤ H.degree x + H.degree y := by omega
    exact hnotxy ((isKClosed_iff_degree (n - c) H).mp hclosed hxy hge)
  let k := H.degree x
  have hk_ge : 2 * t ≤ k := hmindeg.trans (H.minDegree_le_degree x)
  have hk_ub : 2 * k ≤ n - c - 1 := by omega
  let Sy : Finset V := (univ.erase y) \ H.neighborFinset y
  let C : Finset V := univ.filter fun u ↦ n - c - k ≤ H.degree u
  let M : Finset V := univ \ (Sy ∪ C)
  have hxSy : x ∈ Sy := by
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
    exact ⟨⟨hxy, mem_univ _⟩, fun h ↦ hnotxy h.symm⟩
  have hSy_card : Sy.card = n - 1 - H.degree y := by
    have hsub : H.neighborFinset y ⊆ univ.erase y := fun u hu ↦ by
      rw [mem_neighborFinset] at hu
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hu).symm, mem_univ _⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (mem_univ y), Finset.card_univ,
      H.card_neighborFinset_eq_degree]
  have hSy_ge : k + c ≤ Sy.card := by omega
  have hSy_deg : ∀ z ∈ Sy, H.degree z ≤ k := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hz
    have := hmax z y hz.1.1 (fun h ↦ hz.2 h.symm)
    omega
  have hSy_notadj : ∀ z ∈ Sy, ¬ H.Adj z y := fun z hz hadj ↦ by
    rw [Finset.mem_sdiff, mem_neighborFinset] at hz
    exact hz.2 hadj.symm
  have hC_sub_Nx : C ⊆ H.neighborFinset x := fun u hu ↦ by
    rw [mem_filter] at hu
    rw [mem_neighborFinset]
    have hux : x ≠ u := by rintro rfl; omega
    exact (isKClosed_iff_degree (n - c) H).mp hclosed hux (by omega)
  have hC_le : C.card ≤ k :=
    (Finset.card_le_card hC_sub_Nx).trans_eq (H.card_neighborFinset_eq_degree x)
  have hC_sub_Ny : C ⊆ H.neighborFinset y := fun u hu ↦ by
    rw [mem_filter] at hu
    rw [mem_neighborFinset]
    have huy : y ≠ u := by rintro rfl; omega
    exact (isKClosed_iff_degree (n - c) H).mp hclosed huy (by omega)
  have hdisj_SyC : Disjoint Sy C := by
    rw [Finset.disjoint_left]
    intro u huSy huC
    exact (Finset.mem_sdiff.mp huSy).2 (hC_sub_Ny huC)
  have hdisj_SyM : Disjoint Sy M :=
    Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  have hdisj_CM : Disjoint C M :=
    Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  have hunion : Sy ∪ C ∪ M = univ := by
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hyM : y ∈ M := by
    rw [Finset.mem_sdiff, Finset.mem_union, not_or]
    refine ⟨mem_univ _, fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl, fun h ↦ ?_⟩
    rw [mem_filter] at h; omega
  have hM_deg : ∀ w ∈ M, H.degree w ≤ n - c - k - 1 := fun w hw ↦ by
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hw
    have hnotC := hw.2.2
    rw [mem_filter] at hnotC
    have : ¬ n - c - k ≤ H.degree w := fun h ↦ hnotC ⟨mem_univ _, h⟩
    omega
  have hC_deg : ∀ u ∈ C, n - c - k ≤ H.degree u := fun u hu ↦ (mem_filter.mp hu).2
  have hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v := fun u hu v hv huv ↦
    (isKClosed_iff_degree (n - c) H).mp hclosed huv (by
      have := hC_deg u hu; have := hC_deg v hv; omega)
  have hcard_sum : Sy.card + C.card + M.card = n := by
    have h1 := Finset.card_union_of_disjoint hdisj_SyC
    have h2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_SyM, hdisj_CM⟩)
    rw [hunion, Finset.card_univ, h1] at h2
    omega
  have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨y, hyM⟩
  have hkcC : k + c + C.card + 1 ≤ n := by omega
  let defS := ∑ z ∈ Sy, (k - H.degree z)
  let defM := ∑ w ∈ M, (n - c - k - 1 - H.degree w)
  let defC := ∑ u ∈ C, (n - 1 - H.degree u)
  have hsum_Sy : (∑ z ∈ Sy, H.degree z) + defS = Sy.card * k := by
    dsimp only [defS]
    rw [← Finset.sum_add_distrib]
    calc ∑ z ∈ Sy, (H.degree z + (k - H.degree z))
        = ∑ _z ∈ Sy, k := Finset.sum_congr rfl fun z hz ↦ Nat.add_sub_of_le (hSy_deg z hz)
      _ = Sy.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_M : (∑ w ∈ M, H.degree w) + defM = M.card * (n - c - k - 1) := by
    dsimp only [defM]
    rw [← Finset.sum_add_distrib]
    calc ∑ w ∈ M, (H.degree w + (n - c - k - 1 - H.degree w))
        = ∑ _w ∈ M, (n - c - k - 1) :=
          Finset.sum_congr rfl fun w hw ↦ Nat.add_sub_of_le (hM_deg w hw)
      _ = M.card * (n - c - k - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_C : (∑ u ∈ C, H.degree u) + defC = C.card * (n - 1) := by
    dsimp only [defC]
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ C, (H.degree u + (n - 1 - H.degree u))
        = ∑ _u ∈ C, (n - 1) := Finset.sum_congr rfl fun u _ ↦
          Nat.add_sub_of_le (Nat.le_sub_one_of_lt (H.degree_lt_card_verts u))
      _ = C.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h2m_split : 2 * H.edgeFinset.card =
      (∑ z ∈ Sy, H.degree z) + (∑ w ∈ M, H.degree w) + (∑ u ∈ C, H.degree u) := by
    rw [← H.sum_degrees_eq_twice_card_edges, ← hunion,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_SyM, hdisj_CM⟩),
      Finset.sum_union hdisj_SyC]
    ring
  have hEq_def : 2 * H.edgeFinset.card + defS + defM + defC =
      Sy.card * k + M.card * (n - c - k - 1) + C.card * (n - 1) := by
    omega
  have hle_def : 2 * H.edgeFinset.card + defS + defM + defC ≤
      (k + c) * k + (n - k - c - C.card) * (n - c - k - 1) + C.card * (n - 1) := by
    rw [hEq_def]
    have h1 : Sy.card * k + M.card * (n - c - k - 1) ≤
        (k + c) * k + (n - k - c - C.card) * (n - c - k - 1) := by
      set d := Sy.card - (k + c)
      have hSy_eq : Sy.card = (k + c) + d := by omega
      have hM_eq : n - k - c - C.card = M.card + d := by omega
      have hkle : k ≤ n - c - k - 1 := by omega
      calc Sy.card * k + M.card * (n - c - k - 1)
          = ((k + c) + d) * k + M.card * (n - c - k - 1) := by rw [hSy_eq]
        _ = (k + c) * k + d * k + M.card * (n - c - k - 1) := by rw [add_mul]
        _ ≤ (k + c) * k + d * (n - c - k - 1) + M.card * (n - c - k - 1) := by
            have := Nat.mul_le_mul_left d hkle; omega
        _ = (k + c) * k + (M.card + d) * (n - c - k - 1) := by ring
        _ = (k + c) * k + (n - k - c - C.card) * (n - c - k - 1) := by rw [← hM_eq]
    omega
  have hdef_full : C.card = k →
      let maxFull := (k - t) / t
      maxFull < Sy.card → (k + c - 1) + (Sy.card - maxFull) ≤ defS + defC := by
    intro hCk maxFull hlt_full
    let Sfull : Finset V := Sy.filter fun z ↦ C ⊆ H.neighborFinset z
    let Smiss : Finset V := Sy \ Sfull
    have hisol_full : ∀ z ∈ Sfull, ∀ u : V, H.Adj z u → u ∈ C := by
      intro z hz u hadj
      rw [mem_filter] at hz
      have hsub : C ⊆ H.neighborFinset z := hz.2
      have hcard_le : (H.neighborFinset z).card ≤ C.card := by
        rw [H.card_neighborFinset_eq_degree, hCk]; exact hSy_deg z hz.1
      have hEq : C = H.neighborFinset z := Finset.eq_of_subset_of_card_le hsub hcard_le
      rw [hEq, mem_neighborFinset]; exact hadj
    have hdisj_SfullC : Disjoint Sfull C := hdisj_SyC.mono_left (filter_subset _ _)
    have hyC : y ∉ C := fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM
    have hySfull : y ∉ Sfull := fun h ↦ Finset.disjoint_left.mp hdisj_SyM (filter_subset _ _ h) hyM
    have hSfull_le : Sfull.card ≤ maxFull := by
      rcases Nat.eq_zero_or_pos Sfull.card with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · have hc_ge := card_connectedComponent_induce_compl_ge_of_isolated hdisj_SfullC hyC hySfull
          hisol_full
        have htough := (SimpleGraph.isTough_iff.mp ht) (C : Set V) (by omega)
        rw [Set.ncard_coe_finset, hCk] at htough
        have hcR : ((Sfull.card + 1 : ℕ) : ℝ) ≤
            (Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent : ℝ) := by exact_mod_cast hc_ge
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
        have hnat : t * (Sfull.card + 1) ≤ k := by
          have h1 : (t : ℝ) * ((Sfull.card : ℝ) + 1) ≤ (k : ℝ) := by
            push_cast at hcR
            calc (t : ℝ) * ((Sfull.card : ℝ) + 1)
                ≤ (t : ℝ) * (Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent : ℝ) :=
                  mul_le_mul_of_nonneg_left hcR ht_nn
              _ ≤ (k : ℝ) := htough
          exact_mod_cast h1
        have hnat2 : t * Sfull.card ≤ k - t := by
          rw [mul_add, mul_one] at hnat; omega
        exact (Nat.le_div_iff_mul_le ht1).mpr (by rwa [mul_comm])
    have hSmiss_ge : Sy.card - maxFull ≤ Smiss.card := by
      have hcard : Smiss.card = Sy.card - Sfull.card :=
        Finset.card_sdiff_of_subset (filter_subset (fun z ↦ C ⊆ H.neighborFinset z) Sy)
      omega
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0C, hu0_max⟩ := C.exists_max_image (fun u ↦ n - 1 - H.degree u) hC_ne
    let MΔ := n - 1 - H.degree u0
    have hMΔ_le : MΔ ≤ k + c - 1 := by
      have := hC_deg u0 hu0C; omega
    have hmiss_lb : ∀ z ∈ Smiss, k + c - MΔ ≤ k - H.degree z := fun z hz ↦ by
      rw [Finset.mem_sdiff, mem_filter] at hz
      have hnot_sub : ¬ C ⊆ H.neighborFinset z := fun h ↦ hz.2 ⟨hz.1, h⟩
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨u, huC, hu_not⟩ := hnot_sub
      rw [mem_neighborFinset] at hu_not
      have hzu : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz.1 (h ▸ huC)
      have hsum_zu : H.degree z + H.degree u ≤ n - c - 1 := by
        by_contra! hgt
        exact hu_not ((isKClosed_iff_degree (n - c) H).mp hclosed hzu (by omega))
      have hu_le : n - 1 - H.degree u ≤ MΔ := hu0_max u huC
      have hdu_lt : H.degree u ≤ n - 1 := Nat.le_sub_one_of_lt (H.degree_lt_card_verts u)
      have hdz_le : H.degree z ≤ k := hSy_deg z hz.1
      omega
    have hdefS_ge : Smiss.card * (k + c - MΔ) ≤ defS := by
      calc Smiss.card * (k + c - MΔ)
          = ∑ _z ∈ Smiss, (k + c - MΔ) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ Smiss, (k - H.degree z) := Finset.sum_le_sum hmiss_lb
        _ ≤ ∑ z ∈ Sy, (k - H.degree z) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hdefC_ge : MΔ ≤ defC :=
      Finset.single_le_sum (f := fun u ↦ n - 1 - H.degree u) (fun _ _ ↦ Nat.zero_le _) hu0C
    have hSmiss_pos : 1 ≤ Smiss.card := by omega
    have hlin : (k + c - 1) + Smiss.card ≤ MΔ + Smiss.card * (k + c - MΔ) := by
      have h1 : Smiss.card * (k + c - MΔ) = Smiss.card + Smiss.card * (k + c - 1 - MΔ) := by
        have : k + c - MΔ = 1 + (k + c - 1 - MΔ) := by omega
        rw [this, mul_add, mul_one]
      have h2 : k + c - 1 - MΔ ≤ Smiss.card * (k + c - 1 - MΔ) :=
        Nat.le_mul_of_pos_left _ hSmiss_pos
      omega
    omega
  exact ⟨k, x, y, Sy, C, M, hk_ge, hk_ub, hxSy, hyM, hSy_ge, hC_le, hkcC,
    hdisj_SyC, hdisj_SyM, hdisj_CM, hunion, hSy_deg, hM_deg, hC_deg, hSy_notadj, hC_clique,
    hle_def, hEq_def, hdef_full⟩

end ClosedAnalysis

/-! ### 3. Hamiltonicity in the Three Regimes of Theorem 2.1 -/

section HamiltonicityRegimes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 2.1 (Hamiltonicity, Case `t = 1`)**: every `1`-tough graph of order `n ≥ 7` with
`|E(G)| ≥ (n - 2).choose 2 + 3` is Hamiltonian. -/
theorem isHamiltonian_of_isTough_one_of_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (ht : G.IsTough 1)
    (hm : (Fintype.card V - 2).choose 2 + 3 ≤ G.edgeFinset.card) :
    G.IsHamiltonian := by
  classical
  set n := Fintype.card V with hn_def
  by_contra hnhG
  let H := kClosure n G
  have hHG : G ≤ H := le_kClosure n G
  have hH_closed : IsKClosed n H := isKClosed_kClosure n G
  have hH_tough : H.IsTough 1 := ht.mono (by norm_num) hHG
  have hH_nh : ¬ H.IsHamiltonian := by
    intro hH
    have hbc : (SimpleGraph.bondyChvatalClosure G).IsHamiltonian := by
      rwa [← kClosure_card_eq_bondyChvatalClosure]
    exact hnhG ((SimpleGraph.isHamiltonian_bondyChvatalClosure_iff (by omega)).mp hbc)
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ hH_nh (htop ▸ SimpleGraph.isHamiltonian_top (by omega))
  have hH_edges : (n - 2).choose 2 + 3 ≤ H.edgeFinset.card :=
    hm.trans (Finset.card_le_card fun e he ↦ by
      rw [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hHG he)
  have h2m_ge : (n - 2) * (n - 3) + 6 ≤ 2 * H.edgeFinset.card := by
    have hch := two_mul_choose_two_sub n 2 3 rfl
    omega
  obtain ⟨k, x, y, Sy, C, M, hk_ge, hk_ub, hxSy, hyM, hSy_ge, hC_le, hkcC,
    hdisj_SyC, hdisj_SyM, hdisj_CM, hunion, hSy_deg, hM_deg, hC_deg, hSy_notadj, hC_clique,
    hle_def, hEq_def, hdef_full⟩ :=
    closed_tough_decomposition (H := H) (t := 1) (c := 0) le_rfl (by omega) hH_ne_top
      (by simpa [← hn_def] using hH_closed) (by simpa using hH_tough)
  simp only [← hn_def, Nat.sub_zero, add_zero] at hk_ge hk_ub hSy_ge hkcC hM_deg hC_deg
  simp only [← hn_def, Nat.sub_zero, add_zero] at hle_def hEq_def hdef_full
  let defS := ∑ z ∈ Sy, (k - H.degree z)
  let defM := ∑ w ∈ M, (n - k - 1 - H.degree w)
  let defC := ∑ u ∈ C, (n - 1 - H.degree u)
  -- In both `C.card ≤ k - 1` and `C.card = k`, we get `2m ≤ k^2 + (n-2k+1)(n-k-1) + (k-1)(n-1)`.
  have hub_km1 : 2 * H.edgeFinset.card ≤
      k * k + (n - 2 * k + 1) * (n - k - 1) + (k - 1) * (n - 1) := by
    by_cases hCk : C.card = k
    · have hlt : (k - 1) / 1 < Sy.card := by omega
      have hdef := hdef_full hCk hlt
      have h1 : k ≤ defS + defC := by dsimp only [defS, defC]; omega
      have h2 : 2 * H.edgeFinset.card + k ≤
          k * k + (n - 2 * k) * (n - k - 1) + k * (n - 1) := by
        have := hle_def; rw [hCk, show n - k - k = n - 2 * k by omega] at this
        dsimp only [defS, defC] at h1; omega
      have h3 : k * k + (n - 2 * k) * (n - k - 1) + k * (n - 1) =
          k * k + (n - 2 * k + 1) * (n - k - 1) + (k - 1) * (n - 1) + k := by
        rw [show n - k - 1 = n - (k + 1) by omega]
        zify [show 2 * k ≤ n by omega, show k + 1 ≤ n by omega, show 1 ≤ k by omega,
          show 1 ≤ n by omega]
        ring
      omega
    · have hCle : C.card ≤ k - 1 := by omega
      have hmono : (n - k - C.card) * (n - k - 1) + C.card * (n - 1) ≤
          (n - 2 * k + 1) * (n - k - 1) + (k - 1) * (n - 1) := by
        set d := k - 1 - C.card
        have h1 : n - k - C.card = (n - 2 * k + 1) + d := by omega
        have h2 : k - 1 = C.card + d := by omega
        have h3 : d * (n - k - 1) ≤ d * (n - 1) := Nat.mul_le_mul_left d (by omega)
        calc (n - k - C.card) * (n - k - 1) + C.card * (n - 1)
            = ((n - 2 * k + 1) + d) * (n - k - 1) + C.card * (n - 1) := by rw [h1]
          _ = (n - 2 * k + 1) * (n - k - 1) + d * (n - k - 1) + C.card * (n - 1) := by rw [add_mul]
          _ ≤ (n - 2 * k + 1) * (n - k - 1) + d * (n - 1) + C.card * (n - 1) := by omega
          _ = (n - 2 * k + 1) * (n - k - 1) + (C.card + d) * (n - 1) := by ring
          _ = (n - 2 * k + 1) * (n - k - 1) + (k - 1) * (n - 1) := by rw [← h2]
      omega
  -- Compare with `(n - 2)(n - 3) + 6`: forces `(k - 2)(2n - 3k - 6) ≤ 0`.
  have hprod : ((k : ℤ) - 2) * (2 * (n : ℤ) - 3 * (k : ℤ) - 6) ≤ 0 := by
    have h1 : (n - 2) * (n - 3) + 6 ≤
        k * k + (n - 2 * k + 1) * (n - (k + 1)) + (k - 1) * (n - 1) := by
      have := h2m_ge.trans hub_km1
      rwa [show n - k - 1 = n - (k + 1) by omega] at this
    zify [show 2 ≤ n by omega, show 3 ≤ n by omega, show 2 * k ≤ n by omega,
      show k + 1 ≤ n by omega, show 1 ≤ k by omega, show 1 ≤ n by omega] at h1
    linarith
  have hcard_part : Sy.card + C.card + M.card = n := by
    have h1 := Finset.card_union_of_disjoint hdisj_SyC
    have h2 := Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hdisj_SyM, hdisj_CM⟩)
    rw [hunion, Finset.card_univ, ← hn_def, h1] at h2; omega
  have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨y, hyM⟩
  have hcases : k = 2 ∨ (k = 4 ∧ n = 9) ∨ (k = 3 ∧ n = 7) := by
    have hk2 : 2 ≤ k := hk_ge
    by_cases h2 : k = 2
    · exact .inl h2
    · have hk3 : 3 ≤ k := by omega
      have hneg : 2 * (n : ℤ) - 3 * (k : ℤ) - 6 ≤ 0 := by
        nlinarith only [hprod, show (0 : ℤ) < (k : ℤ) - 2 by omega]
      have hnegN : 2 * n ≤ 3 * k + 6 := by omega
      have h2k1 : 2 * k + 1 ≤ n := by omega
      omega
  rcases hcases with rfl | ⟨rfl, hn9⟩ | ⟨rfl, hn7⟩
  · -- Subcase `k = 2`, `n ≥ 7`.
    by_cases hC2 : C.card = 2
    · -- Every `z ∈ Sy` has `degree z = 2`; every `u ∈ C` has `degree u ≥ n - 2`; `2 + (n - 2) = n`!
      have hall_adj : ∀ z ∈ Sy, ∀ u ∈ C, H.Adj z u := fun z hz u hu ↦ by
        have hdz : 2 ≤ H.degree z :=
          (two_mul_le_minDegree_of_isTough_nat (k := 1) hH_ne_top
              (by simpa only [Nat.cast_one] using hH_tough)).trans
            (H.minDegree_le_degree z)
        have hdu := hC_deg u hu
        have hzu : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz (h ▸ hu)
        exact (isKClosed_iff_degree n H).mp hH_closed hzu (by omega)
      have hisol : ∀ z ∈ Sy, ∀ w : V, H.Adj z w → w ∈ C := fun z hz w hadj ↦ by
        have hsub : C ⊆ H.neighborFinset z := fun u hu ↦
          (H.mem_neighborFinset _ _).mpr (hall_adj z hz u hu)
        have hle : (H.neighborFinset z).card ≤ C.card := by
          rw [H.card_neighborFinset_eq_degree, hC2]; exact hSy_deg z hz
        rw [Finset.eq_of_subset_of_card_le hsub hle, mem_neighborFinset]; exact hadj
      exact false_of_isTough_one_of_isolated hH_tough hdisj_SyC
        (fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM)
        (fun h ↦ Finset.disjoint_left.mp hdisj_SyM h hyM) hisol (by omega) (by omega)
    · -- `C.card ≤ 1`; equality forces `C.card = 1`, `Sy.card = 2`, `M.card = n - 3`, deficits 0.
      have hC1 : C.card = 1 := by
        by_contra hne1
        have hC0 : C.card = 0 := by omega
        rw [hC0, Nat.sub_zero, show n - 2 - 1 = n - 3 by omega] at hle_def
        omega
      have hEq_n : 2 * 2 + (n - 3) * (n - 3) + 1 * (n - 1) = (n - 2) * (n - 3) + 6 := by
        zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]; ring
      rw [hC1] at hle_def hEq_def
      have hdef0 : defS + defM + defC = 0 := by
        dsimp only [defS, defM, defC]
        rw [show n - 2 - 1 = n - 3 by omega] at hle_def ⊢
        omega
      have hdefM0 : defM = 0 := by omega
      have hdefC0 : defC = 0 := by omega
      have hM_deg_eq : ∀ w ∈ M, H.degree w = n - 3 := fun w hw ↦ by
        have h0 : n - 2 - 1 - H.degree w = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum
            (f := fun w ↦ n - 2 - 1 - H.degree w) (fun _ _ ↦ Nat.zero_le _) hw).trans
            (by dsimp only [defM] at hdefM0; omega))
        have := hM_deg w hw; omega
      have hM_card : M.card = n - 3 := by
        have hS_eq : Sy.card * 2 + M.card * (n - 3) + 1 * (n - 1) =
            2 * 2 + (n - 3) * (n - 3) + 1 * (n - 1) := by
          dsimp only [defS, defM, defC] at hdef0
          rw [show n - 2 - 1 = n - 3 by omega] at hEq_def hle_def hdef0
          omega
        have hcard_sum : Sy.card + 1 + M.card = n := by omega
        zify [show 3 ≤ n by omega, show 1 ≤ n by omega] at hS_eq hcard_sum ⊢
        have h7 : (7 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith only [hS_eq, hcard_sum, h7]
      -- Every pair in `M` has degree sum `2(n - 3) ≥ n`, so `M` is a clique, and `C` is universal!
      obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hC1
      have hu0_deg : H.degree u0 = n - 1 := by
        have hu0C : u0 ∈ C := hu0_eq ▸ Finset.mem_singleton_self u0
        have h0 : n - 1 - H.degree u0 = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum
            (f := fun u ↦ n - 1 - H.degree u) (fun _ _ ↦ Nat.zero_le _) hu0C).trans
            (by dsimp only [defC] at hdefC0; omega))
        have := Nat.le_sub_one_of_lt (H.degree_lt_card_verts u0); omega
      have hno_MSy : ∀ w ∈ M, ∀ z ∈ Sy, ¬ H.Adj w z := fun w hw z hz hadj ↦ by
        have hsub : insert u0 (M.erase w) ⊆ H.neighborFinset w := by
          intro v hv
          rw [Finset.mem_insert, Finset.mem_erase] at hv
          rw [mem_neighborFinset]
          rcases hv with hvu0 | ⟨hvw, hvM⟩
          · rw [hvu0]
            have hwu0 : w ≠ u0 := fun h ↦ Finset.disjoint_left.mp hdisj_CM
              (hu0_eq ▸ Finset.mem_singleton_self u0) (h ▸ hw)
            exact ((H.degree_eq_card_sub_one u0).mp (hn_def ▸ hu0_deg) hwu0.symm).symm
          · exact (isKClosed_iff_degree n H).mp hH_closed hvw.symm (by
              rw [hM_deg_eq w hw, hM_deg_eq v hvM]; omega)
        have hu0_notM : u0 ∉ M.erase w := fun h ↦
          Finset.disjoint_left.mp hdisj_CM (hu0_eq ▸ Finset.mem_singleton_self u0)
            (Finset.erase_subset _ _ h)
        have hcard_sub : (insert u0 (M.erase w)).card = n - 3 := by
          rw [Finset.card_insert_of_notMem hu0_notM, Finset.card_erase_of_mem hw, hM_card]; omega
        have hEq_nbr : insert u0 (M.erase w) = H.neighborFinset w :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [H.card_neighborFinset_eq_degree, hM_deg_eq w hw, hcard_sub])
        have hz_mem : z ∈ insert u0 (M.erase w) := hEq_nbr ▸ (H.mem_neighborFinset _ _).mpr hadj
        rw [Finset.mem_insert, Finset.mem_erase] at hz_mem
        rcases hz_mem with hzu0 | ⟨_, hzM⟩
        · exact Finset.disjoint_left.mp hdisj_SyC hz (hzu0 ▸ hu0_eq ▸ Finset.mem_singleton_self u0)
        · exact Finset.disjoint_left.mp hdisj_SyM hz hzM
      -- Deleting `C = {u0}` disconnects `M` (containing `y`) from `Sy` (containing `x`).
      have hnot_reach : ¬ (H.induce (C : Set V)ᶜ).Reachable
          ⟨y, fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM⟩
          ⟨x, fun h ↦ Finset.disjoint_left.mp hdisj_SyC hxSy h⟩ := by
        rintro ⟨q⟩
        have hstay : ∀ {a b : ↑(C : Set V)ᶜ} (w : (H.induce (C : Set V)ᶜ).Walk a b),
            a.1 ∈ M → b.1 ∈ M := by
          intro a b w haM
          induction w with
          | nil => exact haM
          | @cons p q' _ hadj _ ih =>
            apply ih
            have hq_univ : q'.1 ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ _
            rw [Finset.mem_union, Finset.mem_union] at hq_univ
            rcases hq_univ with (hqSy | hqC) | hqM
            · exact (hno_MSy p.1 haM q'.1 hqSy hadj).elim
            · exact (q'.2 hqC).elim
            · exact hqM
        exact Finset.disjoint_left.mp hdisj_SyM hxSy (hstay q hyM)
      have hc2 : 2 ≤ Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent :=
        Finite.one_lt_card_iff_nontrivial.mpr
          ⟨_, _, fun h ↦ hnot_reach (ConnectedComponent.exact h)⟩
      have htough := (SimpleGraph.isTough_iff.mp hH_tough) (C : Set V) hc2
      rw [Set.ncard_coe_finset, hC1] at htough
      have hc2R : (2 : ℝ) ≤ (Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent : ℝ) := by
        exact_mod_cast hc2
      push_cast at htough; linarith
  · -- Subcase `k = 4, n = 9`.
    have h2m48 : 48 ≤ 2 * H.edgeFinset.card := by rw [hn9] at h2m_ge; omega
    by_cases hC4 : C.card = 4
    · rw [hC4, hn9] at hle_def hEq_def
      have hlt : (4 - 1) / 1 < Sy.card := by omega
      have hdef := hdef_full hC4 hlt
      have hSy4 : Sy.card = 4 := by omega
      have hdef_eq : defS + defC = 4 := by dsimp only [defS, defC]; rw [hn9] at *; omega
      have hdefM0 : defM = 0 := by dsimp only [defM]; rw [hn9] at *; omega
      -- Find a non-edge `(z0, u0) ∈ Sy × C`; if none, all 4 vertices of `Sy` are isolated.
      by_cases hall : ∀ z ∈ Sy, ∀ u ∈ C, H.Adj z u
      · have hisol : ∀ z ∈ Sy, ∀ w : V, H.Adj z w → w ∈ C := fun z hz w hadj ↦ by
          have hsub : C ⊆ H.neighborFinset z := fun u hu ↦
            (H.mem_neighborFinset _ _).mpr (hall z hz u hu)
          have hle : (H.neighborFinset z).card ≤ C.card := by
            rw [H.card_neighborFinset_eq_degree, hC4]; exact hSy_deg z hz
          rw [Finset.eq_of_subset_of_card_le hsub hle, mem_neighborFinset]; exact hadj
        exact false_of_isTough_one_of_isolated hH_tough hdisj_SyC
          (fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM)
          (fun h ↦ Finset.disjoint_left.mp hdisj_SyM h hyM) hisol (by omega) (by omega)
      · push Not at hall
        obtain ⟨z0, hz0Sy, u0, hu0C, hnot_zu⟩ := hall
        have hzu_ne : z0 ≠ u0 := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz0Sy (h ▸ hu0C)
        have hsum_zu : H.degree z0 + H.degree u0 ≤ 8 := by
          by_contra! hgt
          exact hnot_zu ((isKClosed_iff_degree n H).mp hH_closed hzu_ne (by omega))
        have hdz0_le : H.degree z0 ≤ 4 := hSy_deg z0 hz0Sy
        have hdu0_ge : 5 ≤ H.degree u0 := by have := hC_deg u0 hu0C; omega
        have hdu0_le : H.degree u0 ≤ 8 := by
          have := H.degree_lt_card_verts u0; omega
        have hpair_ge : 4 ≤ (4 - H.degree z0) + (8 - H.degree u0) := by omega
        have hdefS_ge : 4 - H.degree z0 ≤ defS :=
          Finset.single_le_sum (f := fun z ↦ 4 - H.degree z) (fun _ _ ↦ Nat.zero_le _) hz0Sy
        have hdefC_ge : 8 - H.degree u0 ≤ defC := by
          dsimp only [defC]; rw [hn9]
          exact Finset.single_le_sum (f := fun u ↦ 9 - 1 - H.degree u)
            (fun _ _ ↦ Nat.zero_le _) hu0C
        -- Thus `defS = 4 - d(z0)` and `defC = 8 - d(u0)`, so all other `z ∈ Sy` have deg 4 and all
        -- other `u ∈ C` have deg 8 (universal)!
        have hother_C : ∀ u ∈ C, u ≠ u0 → H.degree u = 8 := fun u hu hne_u ↦ by
          have h2 : (8 - H.degree u0) + (8 - H.degree u) ≤ defC := by
            have hsub : ({u0, u} : Finset V) ⊆ C := by
              intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := fun v ↦ n - 1 - H.degree v) hsub
            rw [Finset.sum_pair hne_u.symm] at hle
            dsimp only [defC]; rw [hn9] at hle ⊢; exact hle
          have hdu_lt := H.degree_lt_card_verts u
          omega
        have hother_Sy : ∀ z ∈ Sy, z ≠ z0 → H.degree z = 4 := fun z hz hne_z ↦ by
          have h2 : (4 - H.degree z0) + (4 - H.degree z) ≤ defS := by
            have hsub : ({z0, z} : Finset V) ⊆ Sy := by
              intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := fun v ↦ 4 - H.degree v) hsub
            rw [Finset.sum_pair hne_z.symm] at hle
            exact hle
          have hdz_le := hSy_deg z hz
          omega
        -- Every `z ∈ Sy` is isolated in `H - C`: for `z ≠ z0`, `d(z) = 4` and `4 + d(u) ≥ 9`;
        -- for `z0`, `C \ {u0}` (3 universal vertices) ⊆ `N(z0)` and `d(z0) = 3`!
        have hdz0_eq : H.degree z0 = 3 := by
          have hsub : C.erase u0 ⊆ H.neighborFinset z0 := fun u hu ↦ by
            rw [Finset.mem_erase] at hu
            rw [mem_neighborFinset]
            have hne_uz : z0 ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz0Sy (h ▸ hu.2)
            exact ((H.degree_eq_card_sub_one u).mp
              (by rw [← hn_def, hn9]; exact hother_C u hu.2 hu.1) hne_uz.symm).symm
          have hge3 : 3 ≤ H.degree z0 := by
            rw [← H.card_neighborFinset_eq_degree]
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu0C, hC4] at this; omega
          omega
        have hisol : ∀ z ∈ Sy, ∀ w : V, H.Adj z w → w ∈ C := by
          intro z hz w hadj
          by_cases hzz : z = z0
          · rw [hzz] at hadj
            have hsub : C.erase u0 ⊆ H.neighborFinset z0 := fun u hu ↦ by
              rw [Finset.mem_erase] at hu
              rw [mem_neighborFinset]
              have hne_uz : z0 ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz0Sy (h ▸ hu.2)
              exact ((H.degree_eq_card_sub_one u).mp
                (by rw [← hn_def, hn9]; exact hother_C u hu.2 hu.1) hne_uz.symm).symm
            have hEq : C.erase u0 = H.neighborFinset z0 :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [H.card_neighborFinset_eq_degree, hdz0_eq, Finset.card_erase_of_mem hu0C, hC4])
            exact Finset.erase_subset _ _ (hEq ▸ (H.mem_neighborFinset _ _).mpr hadj)
          · have hsub : C ⊆ H.neighborFinset z := fun u hu ↦ by
              rw [mem_neighborFinset]
              have hne_uz : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz (h ▸ hu)
              exact (isKClosed_iff_degree n H).mp hH_closed hne_uz (by
                rw [hother_Sy z hz hzz]; have := hC_deg u hu; omega)
            have hEq : C = H.neighborFinset z :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [H.card_neighborFinset_eq_degree, hother_Sy z hz hzz, hC4])
            exact hEq ▸ (H.mem_neighborFinset _ _).mpr hadj
        exact false_of_isTough_one_of_isolated hH_tough hdisj_SyC
          (fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM)
          (fun h ↦ Finset.disjoint_left.mp hdisj_SyM h hyM) hisol (by omega) (by omega)
    · -- `C.card ≤ 3`: forces `C.card = 3`, `defS = defM = defC = 0`, so 3 universal vertices and
      -- remaining 6 vertices induce a 1-regular graph (`α(H) ≤ 3 ≤ κ(H)` → Chvátal–Erdős!).
      have hC3 : C.card = 3 := by
        by_contra hne3
        have hCle2 : C.card ≤ 2 := by omega
        have h1 : (9 - 4 - C.card) * 4 + C.card * 8 ≤ 3 * 4 + 2 * 8 := by omega
        rw [hn9] at hle_def; omega
      rw [hC3, hn9] at hle_def hEq_def
      have hdef0 : defS + defM + defC = 0 := by dsimp only [defS, defM, defC]; rw [hn9]; omega
      have huniv : ∀ u ∈ C, ∀ v : V, v ≠ u → H.Adj u v := fun u hu v hvu ↦ by
        have h0 : 8 - H.degree u = 0 := by
          have := Finset.single_le_sum (f := fun w ↦ n - 1 - H.degree w)
            (fun _ _ ↦ Nat.zero_le _) hu
          dsimp only [defC] at hdef0; rw [hn9] at this hdef0; omega
        have hdu : H.degree u = Fintype.card V - 1 := by
          have := H.degree_lt_card_verts u; omega
        exact (H.degree_eq_card_sub_one u).mp hdu hvu.symm
      have hdeg_out : ∀ v ∉ C, H.degree v = 4 := fun v hvC ↦ by
        have hv_mem : v ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ v
        rw [Finset.mem_union, Finset.mem_union] at hv_mem
        rcases hv_mem with (hvSy | hvC') | hvM
        · have h0 : 4 - H.degree v = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum
              (f := fun z ↦ 4 - H.degree z) (fun _ _ ↦ Nat.zero_le _) hvSy).trans
              (by dsimp only [defS] at hdef0; omega))
          have := hSy_deg v hvSy; omega
        · exact (hvC hvC').elim
        · have h0 : 4 - H.degree v = 0 := by
            have := Finset.single_le_sum (f := fun w ↦ n - 4 - 1 - H.degree w)
              (fun _ _ ↦ Nat.zero_le _) hvM
            dsimp only [defM] at hdef0; rw [hn9] at this hdef0; omega
          have := hM_deg v hvM; omega
      have hvc3 : (3 : ℕ∞) ≤ H.vertexConnectivity := by
        have hconn := isVertexConnected_of_universal (C := C) (by omega) huniv
        rw [hC3] at hconn
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 3).mp hconn
      -- Prove `H.indepNum ≤ 3`: any independent set `I` either meets `C` (`|I| ≤ 1`) or lies in
      -- `V \ C`, where every vertex has degree `4 - 3 = 1` inside `V \ C`, so `|I| ≤ 3`.
      have hindep_le : H.indepNum ≤ 3 := by
        obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
        rw [← hI.card_eq]
        by_cases hmeet : ∃ u ∈ I, u ∈ C
        · obtain ⟨u, huI, huC⟩ := hmeet
          have hsub : I ⊆ {u} := fun v hvI ↦ by
            rw [Finset.mem_singleton]
            by_contra hvu
            exact hI.isIndepSet huI hvI (Ne.symm hvu) (huniv u huC v hvu)
          exact (Finset.card_le_card hsub).trans (by simp)
        · push Not at hmeet
          -- Every `v ∈ I` has a unique neighbor `f v ∈ (univ \ C) \ I`, and `f` is injective since
          -- every `w ∈ univ \ C` also has degree `1` in `univ \ C`!
          have hdeg_in : ∀ v ∈ univ \ C, (H.neighborFinset v \ C).card = 1 := fun v hv ↦ by
            have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
            have hC_sub : C ⊆ H.neighborFinset v := fun u hu ↦
              (H.mem_neighborFinset _ _).mpr (huniv u hu v (fun h ↦ hvC (h ▸ hu))).symm
            rw [Finset.card_sdiff_of_subset hC_sub, H.card_neighborFinset_eq_degree,
              hdeg_out v hvC, hC3]
          have hex_nbr : ∀ v ∈ I, ∃ w ∈ (univ \ C) \ I, H.Adj v w := fun v hvI ↦ by
            have hv_out : v ∈ univ \ C := Finset.mem_sdiff.mpr ⟨mem_univ _, hmeet v hvI⟩
            have hpos : 0 < (H.neighborFinset v \ C).card := by rw [hdeg_in v hv_out]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_sdiff, mem_neighborFinset] at hw
            refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hw.2⟩, fun hwI ↦ ?_⟩,
              hw.1⟩
            exact hI.isIndepSet hvI hwI (H.ne_of_adj hw.1) hw.1
          choose f hf_mem hf_adj using hex_nbr
          have hfinj : Set.InjOn (fun v : V ↦ if hv : v ∈ I then f v hv else v) (I : Set V) := by
            intro v₁ hv₁ v₂ hv₂ hEq
            simp only [Finset.mem_coe] at hv₁ hv₂
            simp only [hv₁, hv₂, ↓reduceDIte] at hEq
            set w := f v₁ hv₁
            have hw_out : w ∈ univ \ C := (Finset.mem_sdiff.mp (hf_mem v₁ hv₁)).1
            have h1 : v₁ ∈ H.neighborFinset w \ C :=
              Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr (hf_adj v₁ hv₁).symm,
                hmeet v₁ hv₁⟩
            have h2 : v₂ ∈ H.neighborFinset w \ C :=
              Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr (hEq ▸ hf_adj v₂ hv₂).symm,
                hmeet v₂ hv₂⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hdeg_in w hw_out)
            rw [hz, Finset.mem_singleton] at h1 h2
            exact h1.trans h2.symm
          have hle_compl : I.card ≤ ((univ \ C) \ I).card := by
            refine Finset.card_le_card_of_injOn (fun v ↦ if hv : v ∈ I then f v hv else v)
              (fun v hv ↦ by simp only [Finset.mem_coe] at hv ⊢; simp [hv, hf_mem v hv]) hfinj
          have hI_sub : I ⊆ univ \ C := fun v hv ↦ Finset.mem_sdiff.mpr ⟨mem_univ _, hmeet v hv⟩
          have hcard_out : (univ \ C).card = 6 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hn_def,
              hn9, hC3]
          rw [Finset.card_sdiff_of_subset hI_sub, hcard_out] at hle_compl
          omega
      have hH_ham : H.IsHamiltonian :=
        SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity (by omega)
          ((Nat.cast_le.mpr hindep_le).trans hvc3)
      exact hH_nh hH_ham
  · -- Subcase `k = 3, n = 7`.
    have h2m26 : 26 ≤ 2 * H.edgeFinset.card := by rw [hn7] at h2m_ge; omega
    by_cases hC3 : C.card = 3
    · rw [hC3, hn7] at hle_def hEq_def
      have hSy3 : Sy.card = 3 := by omega
      have hdef_le : defS + defM + defC ≤ 4 := by dsimp only [defS, defM, defC]; rw [hn7]; omega
      by_cases hall : ∀ z ∈ Sy, ∀ u ∈ C, H.Adj z u
      · have hisol : ∀ z ∈ Sy, ∀ w : V, H.Adj z w → w ∈ C := fun z hz w hadj ↦ by
          have hsub : C ⊆ H.neighborFinset z := fun u hu ↦
            (H.mem_neighborFinset _ _).mpr (hall z hz u hu)
          have hle : (H.neighborFinset z).card ≤ C.card := by
            rw [H.card_neighborFinset_eq_degree, hC3]; exact hSy_deg z hz
          rw [Finset.eq_of_subset_of_card_le hsub hle, mem_neighborFinset]; exact hadj
        exact false_of_isTough_one_of_isolated hH_tough hdisj_SyC
          (fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM)
          (fun h ↦ Finset.disjoint_left.mp hdisj_SyM h hyM) hisol (by omega) (by omega)
      · push Not at hall
        obtain ⟨z0, hz0Sy, u0, hu0C, hnot_zu⟩ := hall
        have hzu_ne : z0 ≠ u0 := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz0Sy (h ▸ hu0C)
        have hsum_zu : H.degree z0 + H.degree u0 ≤ 6 := by
          by_contra! hgt
          exact hnot_zu ((isKClosed_iff_degree n H).mp hH_closed hzu_ne (by omega))
        have hdz0_ge : 2 ≤ H.degree z0 :=
          (two_mul_le_minDegree_of_isTough_nat (k := 1) hH_ne_top
              (by simpa only [Nat.cast_one] using hH_tough)).trans
            (H.minDegree_le_degree z0)
        have hdu0_ge : 4 ≤ H.degree u0 := by have := hC_deg u0 hu0C; omega
        have hdz0_eq : H.degree z0 = 2 := by omega
        have hdu0_eq : H.degree u0 = 4 := by omega
        have hdefS_z0 : 1 ≤ defS := by
          have := Finset.single_le_sum (f := fun z ↦ 3 - H.degree z) (fun _ _ ↦ Nat.zero_le _) hz0Sy
          dsimp only [defS]; omega
        have hdefC_u0 : 2 ≤ defC := by
          have := Finset.single_le_sum (f := fun u ↦ n - 1 - H.degree u)
            (fun _ _ ↦ Nat.zero_le _) hu0C
          dsimp only [defC]; omega
        have hM1 : M.card = 1 := by omega
        have hMeq : M = {y} := by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hM1
          rw [hw, Finset.mem_singleton] at hyM
          exact hyM ▸ hw
        -- Remaining deficit beyond `(z0, u0)` is at most 1; so either `defS = 1` or `defC = 2`.
        have hisol : ∀ z ∈ Sy, ∀ w : V, H.Adj z w → w ∈ C := by
          by_cases hdefS1 : defS = 1
          · -- Every `z ∈ Sy \ {z0}` has degree 3, so `z` is adj to all of `C` (`3 + 4 = 7`),
            -- hence `N(z) = C`; and `z0` cannot be adj to `y` (`Sy`), nor to any `z ∈ Sy \ {z0}`!
            have hother_Sy : ∀ z ∈ Sy, z ≠ z0 → H.degree z = 3 := fun z hz hne_z ↦ by
              have hsub : ({z0, z} : Finset V) ⊆ Sy := by
                intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset (f := fun v ↦ 3 - H.degree v) hsub
              rw [Finset.sum_pair hne_z.symm] at hle
              have := hSy_deg z hz; dsimp only [defS] at hdefS1; omega
            have hisol_other : ∀ z ∈ Sy, z ≠ z0 → ∀ w : V, H.Adj z w → w ∈ C :=
              fun z hz hne_z w hadj ↦ by
                have hsub : C ⊆ H.neighborFinset z := fun u hu ↦ by
                  rw [mem_neighborFinset]
                  have hne_uz : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz (h ▸ hu)
                  exact (isKClosed_iff_degree n H).mp hH_closed hne_uz (by
                    rw [hother_Sy z hz hne_z]; have := hC_deg u hu; omega)
                have hEq : C = H.neighborFinset z := Finset.eq_of_subset_of_card_le hsub (by
                  rw [H.card_neighborFinset_eq_degree, hother_Sy z hz hne_z, hC3])
                exact hEq ▸ (H.mem_neighborFinset _ _).mpr hadj
            intro z hz w hadj
            by_cases hzz : z = z0
            · rw [hzz] at hadj
              have hw_univ : w ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ w
              rw [Finset.mem_union, Finset.mem_union] at hw_univ
              rcases hw_univ with (hwSy | hwC) | hwM
              · have hne_wz : w ≠ z0 := (H.ne_of_adj hadj).symm
                exact (Finset.disjoint_left.mp hdisj_SyC hz0Sy
                  (hisol_other w hwSy hne_wz z0 hadj.symm)).elim
              · exact hwC
              · rw [hMeq, Finset.mem_singleton] at hwM
                exact (hSy_notadj z0 hz0Sy (hwM ▸ hadj)).elim
            · exact hisol_other z hz hzz w hadj
          · -- `defS ≥ 2`, so `defC = 2`: both vertices in `C \ {u0}` have degree 6 (universal)!
            have hdefC2 : defC = 2 := by omega
            have hother_C : ∀ u ∈ C, u ≠ u0 → H.degree u = 6 := fun u hu hne_u ↦ by
              have hsub : ({u0, u} : Finset V) ⊆ C := by
                intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset (f := fun v ↦ n - 1 - H.degree v) hsub
              rw [Finset.sum_pair hne_u.symm, hn7] at hle
              have := H.degree_lt_card_verts u; dsimp only [defC] at hdefC2; omega
            intro z hz w hadj
            have hdz_ge : 2 ≤ H.degree z :=
              (two_mul_le_minDegree_of_isTough_nat (k := 1) hH_ne_top
              (by simpa only [Nat.cast_one] using hH_tough)).trans
                (H.minDegree_le_degree z)
            have hdz_le : H.degree z ≤ 3 := hSy_deg z hz
            rcases (show H.degree z = 2 ∨ H.degree z = 3 by omega) with h2 | h3
            · have hsub : C.erase u0 ⊆ H.neighborFinset z := fun u hu ↦ by
                rw [Finset.mem_erase] at hu
                rw [mem_neighborFinset]
                have hne_uz : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz (h ▸ hu.2)
                exact ((H.degree_eq_card_sub_one u).mp
                  (by rw [← hn_def, hn7]; exact hother_C u hu.2 hu.1) hne_uz.symm).symm
              have hEq : C.erase u0 = H.neighborFinset z := Finset.eq_of_subset_of_card_le hsub (by
                rw [H.card_neighborFinset_eq_degree, h2, Finset.card_erase_of_mem hu0C, hC3])
              exact Finset.erase_subset _ _ (hEq ▸ (H.mem_neighborFinset _ _).mpr hadj)
            · have hsub : C ⊆ H.neighborFinset z := fun u hu ↦ by
                rw [mem_neighborFinset]
                have hne_uz : z ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj_SyC hz (h ▸ hu)
                exact (isKClosed_iff_degree n H).mp hH_closed hne_uz (by
                  rw [h3]; have := hC_deg u hu; omega)
              have hEq : C = H.neighborFinset z := Finset.eq_of_subset_of_card_le hsub (by
                rw [H.card_neighborFinset_eq_degree, h3, hC3])
              exact hEq ▸ (H.mem_neighborFinset _ _).mpr hadj
        exact false_of_isTough_one_of_isolated hH_tough hdisj_SyC
          (fun h ↦ Finset.disjoint_left.mp hdisj_CM h hyM)
          (fun h ↦ Finset.disjoint_left.mp hdisj_SyM h hyM) hisol (by omega) (by omega)
    · -- `C.card ≤ 2`: forces `C.card = 2`, total deficit `≤ 1`, so `C` is universal (`defC = 0`,
      -- since `5 + 3 = 8 ≥ 7`) and `|E(H - C)| ≤ 2`, giving `c(H - C) ≥ 5 - 2 = 3 > 2 = |C|`!
      have hC2 : C.card = 2 := by
        by_contra hne2
        have hCle1 : C.card ≤ 1 := by omega
        rw [hn7] at hle_def
        have : (7 - 3 - C.card) * 3 + C.card * 6 ≤ 3 * 3 + 1 * 6 := by omega
        omega
      rw [hC2, hn7] at hle_def hEq_def
      have hdef_le : defS + defM + defC ≤ 1 := by dsimp only [defS, defM, defC]; rw [hn7]; omega
      have hjoin : ∀ u ∈ C, ∀ v ∉ C, H.Adj u v := fun u hu v hvC ↦ by
        have hdu_ge : 5 ≤ H.degree u := by
          have := Finset.single_le_sum (f := fun w ↦ n - 1 - H.degree w)
            (fun _ _ ↦ Nat.zero_le _) hu
          dsimp only [defC] at hdef_le; rw [hn7] at this hdef_le; omega
        have hdv_ge : 2 ≤ H.degree v :=
          (two_mul_le_minDegree_of_isTough_nat (k := 1) hH_ne_top
              (by simpa only [Nat.cast_one] using hH_tough)).trans
            (H.minDegree_le_degree v)
        have huv : u ≠ v := fun h ↦ hvC (h ▸ hu)
        exact (isKClosed_iff_degree n H).mp hH_closed huv (by omega)
      have hsum_out : ∑ v ∈ univ \ C, H.degree v ≤ 15 := by
        calc ∑ v ∈ univ \ C, H.degree v
            ≤ ∑ _v ∈ univ \ C, 3 := Finset.sum_le_sum fun v hv ↦ by
              have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
              have hv_univ : v ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ v
              rw [Finset.mem_union, Finset.mem_union] at hv_univ
              rcases hv_univ with (hvSy | hvC') | hvM
              · exact hSy_deg v hvSy
              · exact (hvC hvC').elim
              · have := hM_deg v hvM; omega
          _ = (univ \ C).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 15 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hn_def,
                hn7, hC2]
      have hedge_out := two_mul_edges_induce_compl_of_complete_join H C hjoin
      rw [← hn_def, hC2, hn7] at hedge_out
      have hE_le : (H.induce (C : Set V)ᶜ).edgeFinset.card ≤ 2 := by omega
      have hcomp_lb :=
        card_le_natCard_connectedComponent_add_card_edgeFinset (H.induce (C : Set V)ᶜ)
      rw [card_coe_compl_finset, ← hn_def, hC2, hn7] at hcomp_lb
      have hc3 : 3 ≤ Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent := by omega
      have htough := (SimpleGraph.isTough_iff.mp hH_tough) (C : Set V) (by omega)
      rw [Set.ncard_coe_finset, hC2] at htough
      have hc3R : (3 : ℝ) ≤ (Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent : ℝ) := by
        exact_mod_cast hc3
      push_cast at htough; linarith

/-- **Theorem 2.1 (Hamiltonicity, Case `t = 2`)**: every `2`-tough graph of order `n ≥ 16` with
`|E(G)| ≥ (n - 4).choose 2 + 12` is Hamiltonian. -/
theorem isHamiltonian_of_isTough_two_of_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 16 ≤ Fintype.card V) (ht : G.IsTough 2)
    (hm : (Fintype.card V - 4).choose 2 + 12 ≤ G.edgeFinset.card) :
    G.IsHamiltonian := by
  classical
  set n := Fintype.card V with hn_def
  by_contra hnhG
  let H := kClosure (n - 1) G
  have hHG : G ≤ H := le_kClosure (n - 1) G
  have hH_closed : IsKClosed (n - 1) H := isKClosed_kClosure (n - 1) G
  have hH_tough : H.IsTough 2 := ht.mono (by norm_num) hHG
  have hH_nh : ¬ H.IsHamiltonian := fun hH ↦ hnhG ((proposition_2_5 ht).mp hH)
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ hH_nh (htop ▸ SimpleGraph.isHamiltonian_top (by omega))
  have hH_edges : (n - 4).choose 2 + 12 ≤ H.edgeFinset.card :=
    hm.trans (Finset.card_le_card fun e he ↦ by
      rw [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hHG he)
  have h2m_ge : (n - 4) * (n - 5) + 24 ≤ 2 * H.edgeFinset.card := by
    have hch := two_mul_choose_two_sub n 4 5 rfl
    omega
  obtain ⟨k, x, y, Sy, C, M, hk_ge, hk_ub, hxSy, hyM, hSy_ge, hC_le, hkcC,
    hdisj_SyC, hdisj_SyM, hdisj_CM, hunion, hSy_deg, hM_deg, hC_deg, _, _,
    hle_def, _, hdef_full⟩ :=
    closed_tough_decomposition (H := H) (t := 2) (c := 1) (by omega) (by omega) hH_ne_top
      hH_closed (by simpa using hH_tough)
  simp only [← hn_def] at hk_ub hkcC hM_deg hC_deg hle_def hdef_full
  let defS := ∑ z ∈ Sy, (k - H.degree z)
  let defM := ∑ w ∈ M, (n - 1 - k - 1 - H.degree w)
  let defC := ∑ u ∈ C, (n - 1 - H.degree u)
  by_cases hCk : C.card = k
  · -- `s = k`: `2 * (defS + defC) ≥ 3 * k + 4`, impossible for all `n ≥ 16`.
    have hlt : (k - 2) / 2 < Sy.card := by omega
    have hdef := hdef_full hCk hlt
    have hdiv : 2 * ((k - 2) / 2) ≤ k - 2 := Nat.mul_div_le (k - 2) 2
    have h1 : 3 * k + 4 ≤ 2 * (defS + defC) := by dsimp only [defS, defC]; omega
    rw [hCk] at hle_def
    have hnat : 2 * ((n - 4) * (n - 5) + 24) + (3 * k + 4) ≤
        2 * ((k + 1) * k + (n - (2 * k + 1)) * (n - (k + 2)) + k * (n - 1)) := by
      rw [show n - k - 1 - k = n - (2 * k + 1) by omega,
        show n - 1 - k - 1 = n - (k + 2) by omega] at hle_def
      dsimp only [defS, defC] at h1; omega
    zify [show 4 ≤ n by omega, show 5 ≤ n by omega, show 2 * k + 1 ≤ n by omega,
      show k + 2 ≤ n by omega, show 1 ≤ n by omega] at hnat
    by_cases hk6 : k ≤ 6
    · have hp1 : (0 : ℤ) ≤ (4 * (k : ℤ) - 12) * ((n : ℤ) - 16) :=
        mul_nonneg (by omega) (by omega)
      have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 4) * (6 - (k : ℤ)) := mul_nonneg (by omega) (by omega)
      have hk6Z : (k : ℤ) ≤ 6 := by exact_mod_cast hk6
      linarith only [hnat, hp1, hp2, hk6Z]
    · have hp1 : (0 : ℤ) ≤ (4 * (k : ℤ) - 12) * ((n : ℤ) - 2 * (k : ℤ) - 2) :=
        mul_nonneg (by omega) (by omega)
      have hsq : (0 : ℤ) ≤ ((k : ℤ) - 7) ^ 2 := sq_nonneg _
      have hk7Z : (7 : ℤ) ≤ (k : ℤ) := by omega
      linarith only [hnat, hp1, hsq, hk7Z]
  · by_cases hCkm1 : C.card = k - 1
    · -- `s = k - 1`: strictly impossible for all `(n, k)` except `(16, 7)` and `(18, 8)`.
      rw [hCkm1] at hle_def
      have hnat : (n - 4) * (n - 5) + 24 ≤
          (k + 1) * k + (n - 2 * k) * (n - (k + 2)) + (k - 1) * (n - 1) := by
        rw [show n - k - 1 - (k - 1) = n - 2 * k by omega,
          show n - 1 - k - 1 = n - (k + 2) by omega] at hle_def
        omega
      have hZ_ub := hnat
      zify [show 4 ≤ n by omega, show 5 ≤ n by omega, show 2 * k ≤ n by omega,
        show k + 2 ≤ n by omega, show 1 ≤ k by omega, show 1 ≤ n by omega] at hZ_ub
      have hsmall : (n = 16 ∧ k = 7) ∨ (n = 18 ∧ k = 8) := by
        by_cases hn19 : 19 ≤ n
        · exfalso
          by_cases hk8 : k ≤ 8
          · have hp1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 6) * ((n : ℤ) - 19) :=
              mul_nonneg (by omega) (by omega)
            have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 4) * (8 - (k : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have hk8Z : (k : ℤ) ≤ 8 := by exact_mod_cast hk8
            linarith only [hZ_ub, hp1, hp2, hk8Z]
          · have hp1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 6) * ((n : ℤ) - 2 * (k : ℤ) - 2) :=
              mul_nonneg (by omega) (by omega)
            have hsq : (0 : ℤ) ≤ ((k : ℤ) - 9) ^ 2 := sq_nonneg _
            have hk9Z : (9 : ℤ) ≤ (k : ℤ) := by omega
            linarith only [hZ_ub, hp1, hsq, hk9Z]
        · rcases (show n = 16 ∨ n = 17 ∨ n = 18 by omega) with hn16 | hn17 | hn18
          · rw [hn16] at hnat
            rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · exact .inl ⟨hn16, rfl⟩
          · rw [hn17] at hnat
            rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl | rfl <;>
              omega
          · rw [hn18] at hnat
            rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
              rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · exact .inr ⟨hn18, rfl⟩
      -- In both `(16, 7, s = 6)` and `(18, 8, s = 7)`, total deficit `≤ 4 < k + 1`, so every
      -- `u ∈ C` is adjacent to every `v ∉ C`, giving `|E(H - C)| ≤ 5` and `2 * c(H - C) > |C|`!
      have hdef_lt : defS + defM + defC < k + 1 := by
        dsimp only [defS, defM, defC]
        rcases hsmall with ⟨hn16, hk7⟩ | ⟨hn18, hk8⟩
        · rw [hn16] at h2m_ge; rw [hn16, hk7] at hle_def ⊢; omega
        · rw [hn18] at h2m_ge; rw [hn18, hk8] at hle_def ⊢; omega
      have hdeg_out_le : ∀ v ∉ C, H.degree v ≤ k := fun v hvC ↦ by
        have hv_univ : v ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ v
        rw [Finset.mem_union, Finset.mem_union] at hv_univ
        rcases hv_univ with (hvSy | hvC') | hvM
        · exact hSy_deg v hvSy
        · exact (hvC hvC').elim
        · have := hM_deg v hvM; rcases hsmall with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hjoin : ∀ u ∈ C, ∀ v ∉ C, H.Adj u v := fun u hu v hvC ↦ by
        by_contra hnot
        have huv : u ≠ v := fun h ↦ hvC (h ▸ hu)
        have hsum_uv : H.degree u + H.degree v ≤ n - 2 := by
          by_contra! hgt
          exact hnot ((isKClosed_iff_degree (n - 1) H).mp hH_closed huv (by omega))
        have hdefC_u : n - 1 - H.degree u ≤ defC :=
          Finset.single_le_sum (f := fun w ↦ n - 1 - H.degree w) (fun _ _ ↦ Nat.zero_le _) hu
        have hdef_v : k - H.degree v ≤ defS + defM := by
          have hv_univ : v ∈ Sy ∪ C ∪ M := hunion ▸ mem_univ v
          rw [Finset.mem_union, Finset.mem_union] at hv_univ
          rcases hv_univ with (hvSy | hvC') | hvM
          · exact (Finset.single_le_sum (f := fun z ↦ k - H.degree z)
              (fun _ _ ↦ Nat.zero_le _) hvSy).trans (Nat.le_add_right _ _)
          · exact (hvC hvC').elim
          · have hmv := Finset.single_le_sum (f := fun w ↦ n - 1 - k - 1 - H.degree w)
              (fun _ _ ↦ Nat.zero_le _) hvM
            have hkeq : k - H.degree v = n - 1 - k - 1 - H.degree v := by
              rcases hsmall with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            rw [hkeq]
            exact hmv.trans (Nat.le_add_left _ _)
        have hdu_le : H.degree u ≤ n - 1 := Nat.le_sub_one_of_lt (H.degree_lt_card_verts u)
        have hdv_le : H.degree v ≤ k := hdeg_out_le v hvC
        omega
      have hsum_out : ∑ v ∈ univ \ C, H.degree v ≤ (n - C.card) * k := by
        calc ∑ v ∈ univ \ C, H.degree v
            ≤ ∑ _v ∈ univ \ C, k := Finset.sum_le_sum fun v hv ↦
              hdeg_out_le v (Finset.mem_sdiff.mp hv).2
          _ = (univ \ C).card * k := by rw [Finset.sum_const, smul_eq_mul]
          _ = (n - C.card) * k := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hedge_out := two_mul_edges_induce_compl_of_complete_join H C hjoin
      rw [← hn_def] at hedge_out
      have hE_le : (H.induce (C : Set V)ᶜ).edgeFinset.card ≤ 5 := by
        rw [hCkm1] at hedge_out hsum_out
        rcases hsmall with ⟨hn16, hk7⟩ | ⟨hn18, hk8⟩
        · rw [hn16, hk7] at hedge_out hsum_out; omega
        · rw [hn18, hk8] at hedge_out hsum_out; omega
      have hcomp_lb :=
        card_le_natCard_connectedComponent_add_card_edgeFinset (H.induce (C : Set V)ᶜ)
      rw [card_coe_compl_finset, ← hn_def] at hcomp_lb
      have hc_ge : C.card + 1 ≤ 2 * Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent := by
        rcases hsmall with ⟨hn16, hk7⟩ | ⟨hn18, hk8⟩ <;> omega
      have htough := (SimpleGraph.isTough_iff.mp hH_tough) (C : Set V) (by omega)
      rw [Set.ncard_coe_finset] at htough
      have hcR : ((C.card + 1 : ℕ) : ℝ) ≤
          2 * (Nat.card (H.induce (C : Set V)ᶜ).ConnectedComponent : ℝ) := by exact_mod_cast hc_ge
      push_cast at hcR; linarith
    · -- `s ≤ k - 2`: strictly impossible for all `n ≥ 16`!
      have hCle : C.card ≤ k - 2 := by omega
      have hmono : (n - k - 1 - C.card) * (n - 1 - k - 1) + C.card * (n - 1) ≤
          (n - k - 1 - (k - 2)) * (n - 1 - k - 1) + (k - 2) * (n - 1) := by
        set d := k - 2 - C.card
        have h1 : n - k - 1 - C.card = (n - k - 1 - (k - 2)) + d := by omega
        have h2 : k - 2 = C.card + d := by omega
        have h3 : d * (n - 1 - k - 1) ≤ d * (n - 1) := Nat.mul_le_mul_left d (by omega)
        rw [h1, h2, add_mul, add_mul]; omega
      have hnat : (n - 4) * (n - 5) + 24 ≤
          (k + 1) * k + (n - (2 * k - 1)) * (n - (k + 2)) + (k - 2) * (n - 1) := by
        rw [show n - k - 1 - (k - 2) = n - (2 * k - 1) by omega,
          show n - 1 - k - 1 = n - (k + 2) by omega] at hmono
        rw [show n - 1 - k - 1 = n - (k + 2) by omega] at hle_def
        omega
      zify [show 4 ≤ n by omega, show 5 ≤ n by omega, show 2 * k - 1 ≤ n by omega,
        show 1 ≤ 2 * k by omega, show k + 2 ≤ n by omega, show 2 ≤ k by omega,
        show 1 ≤ n by omega] at hnat
      have hp1 : (0 : ℤ) ≤ ((k : ℤ) - 3) * ((n : ℤ) - 2 * (k : ℤ) - 2) :=
        mul_nonneg (by omega) (by omega)
      have hsq : (0 : ℤ) ≤ (2 * (k : ℤ) - 11) ^ 2 := sq_nonneg _
      linarith only [hnat, hp1, hsq]

/-- **Theorem 2.1 (Hamiltonicity, Case `t = 3`)**: every `3`-tough graph of order `n ≥ 28` with
`|E(G)| ≥ (n - 6).choose 2 + 27` is Hamiltonian. -/
theorem isHamiltonian_of_isTough_three_of_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 28 ≤ Fintype.card V) (ht : G.IsTough 3)
    (hm : (Fintype.card V - 6).choose 2 + 27 ≤ G.edgeFinset.card) :
    G.IsHamiltonian := by
  classical
  set n := Fintype.card V with hn_def
  by_contra hnhG
  let H := kClosure (n - 2) G
  have hHG : G ≤ H := le_kClosure (n - 2) G
  have hH_closed : IsKClosed (n - 2) H := isKClosed_kClosure (n - 2) G
  have hH_tough : H.IsTough 3 := ht.mono (by norm_num) hHG
  have hH_nh : ¬ H.IsHamiltonian := fun hH ↦
    hnhG ((isHamiltonian_kClosure_sub_two_iff_of_isTough_three ht).mp hH)
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ hH_nh (htop ▸ SimpleGraph.isHamiltonian_top (by omega))
  have hH_edges : (n - 6).choose 2 + 27 ≤ H.edgeFinset.card :=
    hm.trans (Finset.card_le_card fun e he ↦ by
      rw [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hHG he)
  have h2m_ge : (n - 6) * (n - 7) + 54 ≤ 2 * H.edgeFinset.card := by
    have hch := two_mul_choose_two_sub n 6 7 rfl
    omega
  obtain ⟨k, _, _, Sy, C, M, hk_ge, hk_ub, _, _, hSy_ge, hC_le, hkcC,
    _, _, _, _, _, _, _, _, _, hle_def, _, hdef_full⟩ :=
    closed_tough_decomposition (H := H) (t := 3) (c := 2) (by omega) (by omega) hH_ne_top
      hH_closed (by simpa using hH_tough)
  simp only [← hn_def] at hk_ub hkcC hle_def hdef_full
  let defS := ∑ z ∈ Sy, (k - H.degree z)
  let defC := ∑ u ∈ C, (n - 1 - H.degree u)
  by_cases hCk : C.card = k
  · -- `s = k`: `3 * (defS + defC) ≥ 5 * k + 12`, strictly impossible for all `n ≥ 28`.
    have hlt : (k - 3) / 3 < Sy.card := by omega
    have hdef := hdef_full hCk hlt
    have hdiv : 3 * ((k - 3) / 3) ≤ k - 3 := Nat.mul_div_le (k - 3) 3
    have h1 : 5 * k + 12 ≤ 3 * (defS + defC) := by dsimp only [defS, defC]; omega
    rw [hCk] at hle_def
    have hnat : 3 * ((n - 6) * (n - 7) + 54) + (5 * k + 12) ≤
        3 * ((k + 2) * k + (n - (2 * k + 2)) * (n - (k + 3)) + k * (n - 1)) := by
      rw [show n - k - 2 - k = n - (2 * k + 2) by omega,
        show n - 2 - k - 1 = n - (k + 3) by omega] at hle_def
      dsimp only [defS, defC] at h1; omega
    zify [show 6 ≤ n by omega, show 7 ≤ n by omega, show 2 * k + 2 ≤ n by omega,
      show k + 3 ≤ n by omega, show 1 ≤ n by omega] at hnat
    by_cases hk12 : k ≤ 12
    · have hp1 : (0 : ℤ) ≤ (6 * (k : ℤ) - 24) * ((n : ℤ) - 28) :=
        mul_nonneg (by omega) (by omega)
      have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 6) * (12 - (k : ℤ)) := mul_nonneg (by omega) (by omega)
      have hk12Z : (k : ℤ) ≤ 12 := by exact_mod_cast hk12
      linarith only [hnat, hp1, hp2, hk12Z]
    · have hp1 : (0 : ℤ) ≤ (6 * (k : ℤ) - 24) * ((n : ℤ) - 2 * (k : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      have hsq : (0 : ℤ) ≤ ((k : ℤ) - 13) ^ 2 := sq_nonneg _
      have hk13Z : (13 : ℤ) ≤ (k : ℤ) := by omega
      linarith only [hnat, hp1, hsq, hk13Z]
  · -- `s ≤ k - 1`: strictly impossible for all `n ≥ 28`!
    have hCle : C.card ≤ k - 1 := by omega
    have hmono : (n - k - 2 - C.card) * (n - 2 - k - 1) + C.card * (n - 1) ≤
        (n - k - 2 - (k - 1)) * (n - 2 - k - 1) + (k - 1) * (n - 1) := by
      set d := k - 1 - C.card
      have h1 : n - k - 2 - C.card = (n - k - 2 - (k - 1)) + d := by omega
      have h2 : k - 1 = C.card + d := by omega
      have h3 : d * (n - 2 - k - 1) ≤ d * (n - 1) := Nat.mul_le_mul_left d (by omega)
      rw [h1, h2, add_mul, add_mul]; omega
    have hnat : (n - 6) * (n - 7) + 54 ≤
        (k + 2) * k + (n - (2 * k + 1)) * (n - (k + 3)) + (k - 1) * (n - 1) := by
      rw [show n - k - 2 - (k - 1) = n - (2 * k + 1) by omega,
        show n - 2 - k - 1 = n - (k + 3) by omega] at hmono
      rw [show n - 2 - k - 1 = n - (k + 3) by omega] at hle_def
      omega
    zify [show 6 ≤ n by omega, show 7 ≤ n by omega, show 2 * k + 1 ≤ n by omega,
      show k + 3 ≤ n by omega, show 1 ≤ k by omega, show 1 ≤ n by omega] at hnat
    by_cases hk12 : k ≤ 12
    · have hp1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 8) * ((n : ℤ) - 28) :=
        mul_nonneg (by omega) (by omega)
      have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 6) * (12 - (k : ℤ)) := mul_nonneg (by omega) (by omega)
      have hk12Z : (k : ℤ) ≤ 12 := by exact_mod_cast hk12
      linarith only [hnat, hp1, hp2, hk12Z]
    · have hp1 : (0 : ℤ) ≤ (2 * (k : ℤ) - 8) * ((n : ℤ) - 2 * (k : ℤ) - 3) :=
        mul_nonneg (by omega) (by omega)
      have hp2 : (0 : ℤ) ≤ ((k : ℤ) - 13) * ((k : ℤ) - 5) := mul_nonneg (by omega) (by omega)
      linarith only [hnat, hp1, hp2]

end HamiltonicityRegimes

/-! ### 4. Theorem 2.1 (`arXiv:2406.17089`) -/

section Theorem21

variable {V : Type*} [Fintype V]

/-- Strengthened pancyclicity conclusion of **Theorem 2.1** (`arXiv:2406.17089`): under any of the
three `(t, n)` regimes with `|E(G)| ≥ (n - 2t).choose 2 + 3 t^2`, `G` is in fact strictly
pancyclic (never bipartite, since `4 |E(G)| > n^2`). -/
theorem isPancyclic_of_isTough_of_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hm : (Fintype.card V - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card) :
    IsPancyclic G := by
  classical
  set n := Fintype.card V
  rcases hreg with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · have hH := isHamiltonian_of_isTough_one_of_card_edgeFinset hn
      (by simpa only [Nat.cast_one] using ht) (by simpa using hm)
    have h4m : n ^ 2 < 4 * G.edgeFinset.card := by
      have hch := two_mul_choose_two_sub n 2 3 rfl
      have h1 : (n - 2) * (n - 3) + 6 ≤ 2 * G.edgeFinset.card := by
        have : (n - 2).choose 2 + 3 ≤ G.edgeFinset.card := by simpa using hm
        omega
      zify [show 2 ≤ n by omega, show 3 ≤ n by omega] at h1 ⊢
      nlinarith only [h1, show (7 : ℤ) ≤ n by exact_mod_cast hn]
    exact isPancyclic_of_isHamiltonian_of_sq_lt_four_mul_card_edgeFinset hH (by omega) h4m
  · have hH := isHamiltonian_of_isTough_two_of_card_edgeFinset hn
      (by simpa only [Nat.cast_ofNat] using ht) (by simpa using hm)
    have h4m : n ^ 2 < 4 * G.edgeFinset.card := by
      have hch := two_mul_choose_two_sub n 4 5 rfl
      have h1 : (n - 4) * (n - 5) + 24 ≤ 2 * G.edgeFinset.card := by
        have : (n - 4).choose 2 + 12 ≤ G.edgeFinset.card := by simpa using hm
        omega
      zify [show 4 ≤ n by omega, show 5 ≤ n by omega] at h1 ⊢
      nlinarith only [h1, show (16 : ℤ) ≤ n by exact_mod_cast hn]
    exact isPancyclic_of_isHamiltonian_of_sq_lt_four_mul_card_edgeFinset hH (by omega) h4m
  · have hH := isHamiltonian_of_isTough_three_of_card_edgeFinset hn
      (by simpa only [Nat.cast_ofNat] using ht) (by simpa using hm)
    have h4m : n ^ 2 < 4 * G.edgeFinset.card := by
      have hch := two_mul_choose_two_sub n 6 7 rfl
      have h1 : (n - 6) * (n - 7) + 54 ≤ 2 * G.edgeFinset.card := by
        have : (n - 6).choose 2 + 27 ≤ G.edgeFinset.card := by simpa using hm
        omega
      zify [show 6 ≤ n by omega, show 7 ≤ n by omega] at h1 ⊢
      nlinarith only [h1, show (28 : ℤ) ≤ n by exact_mod_cast hn]
    exact isPancyclic_of_isHamiltonian_of_sq_lt_four_mul_card_edgeFinset hH (by omega) h4m

/-- **Theorem 2.1, Part 1** (`arXiv:2406.17089`): a `1`-tough finite simple graph of order
`n ≥ 7` with `m ≥ (n - 2).choose 2 + 3` edges is pancyclic or bipartite (connectedness follows
automatically from `1`-toughness and `n ≥ 7`). -/
theorem theorem_2_1_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (ht : G.IsTough 1)
    (hm : (Fintype.card V - 2).choose 2 + 3 ≤ G.edgeFinset.card) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_card_edgeFinset (t := 1)
    (by simpa only [Nat.cast_one] using ht) (.inl ⟨rfl, hn⟩) (by simpa using hm))

/-- **Theorem 2.1, Part 2** (`arXiv:2406.17089`): a `2`-tough finite simple graph of order
`n ≥ 16` with `m ≥ (n - 4).choose 2 + 12` edges is pancyclic or bipartite (connectedness follows
automatically from `2`-toughness and `n ≥ 16`). -/
theorem theorem_2_1_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 16 ≤ Fintype.card V) (ht : G.IsTough 2)
    (hm : (Fintype.card V - 4).choose 2 + 12 ≤ G.edgeFinset.card) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_card_edgeFinset (t := 2)
    (by simpa only [Nat.cast_ofNat] using ht) (.inr (.inl ⟨rfl, hn⟩)) (by simpa using hm))

/-- **Theorem 2.1, Part 3** (`arXiv:2406.17089`): a `3`-tough finite simple graph of order
`n ≥ 28` with `m ≥ (n - 6).choose 2 + 27` edges is pancyclic or bipartite (connectedness follows
automatically from `3`-toughness and `n ≥ 28`). -/
theorem theorem_2_1_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 28 ≤ Fintype.card V) (ht : G.IsTough 3)
    (hm : (Fintype.card V - 6).choose 2 + 27 ≤ G.edgeFinset.card) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_card_edgeFinset (t := 3)
    (by simpa only [Nat.cast_ofNat] using ht) (.inr (.inr ⟨rfl, hn⟩)) (by simpa using hm))

/-- **Theorem 2.1** (`arXiv:2406.17089`, unified statement): a `t`-tough finite simple graph of
order `n` and size `m ≥ (n - 2t).choose 2 + 3 t^2` is pancyclic or bipartite when `(t = 1, n ≥ 7)`,
`(t = 2, n ≥ 16)`, or `(t = 3, n ≥ 28)` (connectedness follows automatically from `t ≥ 1`). -/
theorem theorem_2_1 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hm : (Fintype.card V - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_card_edgeFinset ht hreg hm)

end Theorem21

end Papers.arxiv_2406_17089
