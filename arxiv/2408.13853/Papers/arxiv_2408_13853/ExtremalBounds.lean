module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2408_13853.Orientations

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Basic

/-!
# Extremal Edge Bounds and Tight Constructions for Cordial and $(2,3)$-Orientable Graphs

Formalizes Sections 3.1.2, 3.2.2, and 3.3.2 of *Graph Cordiality -- Extremes and Preservers*
(`arXiv:2408.13853`), including sharp upper bounds on $|E(G)|$, characterizations of cordial and
$(2,3)$-orientable complete graphs, tightness and edge-avoiding extremal constructions used in the
linear preserver classification, and formalizations of Errata 2 and 3.

## Main declarations

- Section 3.1.2 (`(ZMod 2, +)`-cordial): `addCordialMaxEdges`,
  `card_edgeFinset_le_of_isAddCordial`, `ncard_edgeSet_le_of_isAddCordial`,
  `isAddCordial_completeGraph_iff`, `exists_isAddCordial_maxEdges_edge_avoiding`,
  `exists_isAddCordial_card_edgeSet_eq`.
- Section 3.2.2 (`(ZMod 2, ×)`-cordial + Erratum 2): `prodCordialPaperBound`,
  `prodCordialMaxEdges`, `isProdCordial_pathGraph_four`,
  `card_edgeFinset_pathGraph_four_gt_paperBound`, `card_edgeFinset_le_of_isProdCordial`,
  `ncard_edgeSet_le_of_isProdCordial`, `isProdCordial_completeGraph_iff`,
  `exists_isProdCordial_maxEdges_edge_avoiding`, `exists_isProdCordial_card_edgeSet_eq`.
- Section 3.3.2 (`(2,3)`-orientable + Erratum 3): `bipartiteMaxEdges`, `twoThreePaperBound`,
  `twoThreeMaxEdges`, `exists_isTwoThreeOrientable_fin7_gt_paperBound`,
  `card_edgeFinset_le_of_isTwoThreeOrientable`, `ncard_edgeSet_le_of_isTwoThreeOrientable`,
  `isTwoThreeOrientable_completeGraph_iff`,
  `exists_isTwoThreeOrientable_maxEdges_edge_avoiding`,
  `exists_isTwoThreeOrientable_card_edgeSet_eq`.

## Formalization Notes

- **Erratum 2 (Section 3.2.2, `main.tex:181`)**: The paper states a maximum edge bound of
  $\lceil n/2 \rceil(\lceil n/2 \rceil - 1)$ for $(\mathbb{Z}_2, \times)$-cordial graphs on $n$
  vertices (omitting the $+1$ slack when $|g^{-1}(0)| = |g^{-1}(1)| + 1$). Already at $n = 4$,
  $P_4$ is product cordial with $3 > 2 = \text{prodCordialPaperBound}(4)$ edges; the exact
  maximum for $n \ge 2$ is $\lceil n/2 \rceil(\lceil n/2 \rceil - 1) + 1$ (`prodCordialMaxEdges`).
- **Erratum 3 (Section 3.3.2, `main.tex:270-271`, Eq. (1))**: For $n \ge 6$, Eq. (1) states a
  maximum edge bound of $B(n) + \lceil B(n)/2 \rceil$ where
  $B(n) = \lfloor n/2 \rfloor \lceil n/2 \rceil$, omitting the $+1$ slack when $B(n)$ is even.
  At $n = 7$, $B(7) = 12$ gives `twoThreePaperBound 7 = 18`, whereas a $(2,3)$-orientable graph on
  $7$ vertices exists with $19$ edges (`exists_isTwoThreeOrientable_fin7_gt_paperBound`).
  The exact maximum for $n \ge 6$ is $B(n) + \lfloor B(n)/2 \rfloor + 1$ (`twoThreeMaxEdges`).
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function

variable {V : Type*}

/-! ### 1. Counting and Partition Infrastructure -/

section CountingInfrastructure

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma mul_le_half_mul_ceil_half {a b n : ℕ} (h : a + b ≤ n) :
    a * b ≤ (n / 2) * ((n + 1) / 2) := by
  have hsq : 4 * (a * b) ≤ (a + b) * (a + b) := by
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have heq : 4 * (a * (a + d)) + d * d = (a + (a + d)) * (a + (a + d)) := by ring
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have heq : 4 * ((b + d) * b) + d * d = ((b + d) + b) * ((b + d) + b) := by ring
      omega
  have hle : (a + b) * (a + b) ≤ n * n := Nat.mul_le_mul h h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h4 : 2 * k * (2 * k) = 4 * (k * k) := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h4 : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2]; omega

private lemma add_choose_two_of_diff_le_one {a b : ℕ} (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    a * b = a.choose 2 + b.choose 2 + (a + b) / 2 := by
  rcases (by omega : a = b ∨ a = b + 1 ∨ b = a + 1) with rfl | rfl | rfl
  · have h2a := two_mul_choose_two a
    have hhalf : (a + a) / 2 = a := by omega
    have ha : a * a = a * (a - 1) + a := by
      rcases a with _ | a
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega
  · have hsucc : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, Nat.add_comm]
    have hhalf : (b + 1 + b) / 2 = b := by omega
    have hb : (b + 1) * b = b * b + b := by ring
    have h2b := two_mul_choose_two b
    have hsq : b * b = b * (b - 1) + b := by
      rcases b with _ | b
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega
  · have hsucc : (a + 1).choose 2 = a.choose 2 + a := by
      rw [Nat.choose_succ_succ a 1, Nat.choose_one_right, Nat.add_comm]
    have hhalf : (a + (a + 1)) / 2 = a := by omega
    have ha : a * (a + 1) = a * a + a := by ring
    have h2a := two_mul_choose_two a
    have hsq : a * a = a * (a - 1) + a := by
      rcases a with _ | a
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega

private lemma half_mul_ceil_half_eq_add_choose_two (n : ℕ) :
    ((n + 1) / 2) * (n / 2) = ((n + 1) / 2).choose 2 + (n / 2).choose 2 + n / 2 := by
  have h := add_choose_two_of_diff_le_one (a := (n + 1) / 2) (b := n / 2) (by omega) (by omega)
  rwa [show (n + 1) / 2 + n / 2 = n by omega] at h

private lemma card_subset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (E : Finset (Sym2 V))
    (hEG : E ⊆ G.edgeFinset) (hES : ∀ e ∈ E, ∀ v ∈ e, v ∈ S) :
    #E ≤ (#S).choose 2 := by
  classical
  have hsub : E ⊆ ((G.induce (S : Set V)).edgeFinset).image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp (hEG he)
      have hu : u ∈ S := hES s(u, v) he u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hES s(u, v) he v (Sym2.mem_mk_right u v)
      exact Finset.mem_image.mpr
        ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (G.induce (S : Set V)).mem_edgeFinset.mpr hadj, rfl⟩
  have hcard : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  calc
    #E ≤ #(((G.induce (S : Set V)).edgeFinset).image (Sym2.map Subtype.val)) :=
      Finset.card_le_card hsub
    _ ≤ #(G.induce (S : Set V)).edgeFinset := Finset.card_image_le
    _ ≤ (Fintype.card (S : Set V)).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = (#S).choose 2 := by rw [hcard]

private lemma card_cross_subset_le {V : Type*}
    (S₀ S₁ : Finset V) (E : Finset (Sym2 V))
    (hES : ∀ e ∈ E, ∀ u v : V, e = s(u, v) → (u ∈ S₀ ∧ v ∈ S₁) ∨ (u ∈ S₁ ∧ v ∈ S₀)) :
    #E ≤ #S₀ * #S₁ := by
  classical
  have hsub : E ⊆ (S₀ ×ˢ S₁).image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rcases hES s(u, v) he u v rfl with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩
  calc
    #E ≤ #((S₀ ×ˢ S₁).image (fun p : V × V ↦ s(p.1, p.2))) := Finset.card_le_card hsub
    _ ≤ #(S₀ ×ˢ S₁) := Finset.card_image_le
    _ = #S₀ * #S₁ := Finset.card_product S₀ S₁

private lemma support_partition_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ZMod 2)
    (hf : IsFriendly (fun v : G.support ↦ f v.1)) :
    let S₀ := G.support.toFinset.filter fun v ↦ f v = 0
    let S₁ := G.support.toFinset.filter fun v ↦ f v = 1
    #S₀ + #S₁ = #G.support.toFinset ∧
      #G.support.toFinset ≤ Fintype.card V ∧
      #S₀ ≤ #S₁ + 1 ∧ #S₁ ≤ #S₀ + 1 ∧
      #S₀ ≤ (Fintype.card V + 1) / 2 ∧ #S₁ ≤ (Fintype.card V + 1) / 2 ∧
      #S₀ * #S₁ ≤ (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) ∧
      #G.edgeFinset ≤ (#G.support.toFinset).choose 2 := by
  classical
  intro S₀ S₁
  have hlabel (c : ZMod 2) :
      labelCount (fun v : G.support ↦ f v.1) c =
        #(G.support.toFinset.filter fun v ↦ f v = c) := by
    rw [labelCount_eq_card_filter]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Set.mem_toFinset.mpr v.2, hv.2⟩
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact ⟨⟨v, Set.mem_toFinset.mp hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
  have hsum : #S₀ + #S₁ = #G.support.toFinset := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      rw [Finset.mem_filter] at hv0 hv1
      exact absurd (hv0.2.symm.trans hv1.2) (by decide)
    have hunion : S₀ ∪ S₁ = G.support.toFinset := by
      ext v
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv, fun hv ↦ ?_⟩
      rcases zmod2_eq_zero_or_one (f v) with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard : #G.support.toFinset ≤ Fintype.card V := Finset.card_le_univ _
  have hfr := (isFriendly_zmod2_iff _).mp hf
  rw [hlabel 0, hlabel 1] at hfr
  change #S₀ ≤ #S₁ + 1 ∧ #S₁ ≤ #S₀ + 1 at hfr
  have hmul := mul_le_half_mul_ceil_half (a := #S₀) (b := #S₁) (n := Fintype.card V) (by omega)
  have hedge : #G.edgeFinset ≤ (#G.support.toFinset).choose 2 := by
    refine card_subset_induce_le G G.support.toFinset G.edgeFinset (Subset.refl _) ?_
    intro e he w hw
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rw [Set.mem_toFinset]
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hadj.mem_support_left
      · exact hadj.mem_support_right
  refine ⟨hsum, hcard, hfr.1, hfr.2, by omega, by omega, hmul, hedge⟩

private lemma isFriendly_restrict_univ {V : Type*} {G : SimpleGraph V}
    (hsup : G.support = Set.univ) {f : V → ZMod 2} (hf : IsFriendly f) :
    IsFriendly (fun v : G.support ↦ f v.1) := by
  let eS : G.support ≃ V :=
    ⟨fun v ↦ v.1, fun v ↦ ⟨v, hsup.symm ▸ Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (isFriendly_comp_equiv_iff eS f).mpr hf

private lemma isFriendly_fin_support_top {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ZMod 2)
    (hf : IsFriendly f) :
    IsFriendly (fun v : (⊤ : SimpleGraph (Fin n)).support ↦ f v.1) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact isFriendly_restrict_univ SimpleGraph.support_top_of_nontrivial hf

private lemma exists_two_distinct_edges_top {n : ℕ} (hn : 4 ≤ n) :
    ∃ e f : Sym2 (Fin n),
      e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
      f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet ∧ e ≠ f := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [Fin.ext_iff, v0, v1]
  have h02 : v0 ≠ v2 := by simp [Fin.ext_iff, v0, v2]
  refine ⟨s(v0, v1), s(v0, v2), h01, h02, fun h ↦ ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨h02', _⟩
  · exact absurd h12 (by simp [Fin.ext_iff, v1, v2])
  · exact h02 h02'

private lemma exists_balanced_subset_avoiding {V : Type*} [Fintype V]
    (req : Finset V) (w : V) (hw : w ∉ req)
    (hreq : #req ≤ (Fintype.card V + 1) / 2)
    (havail : (Fintype.card V + 1) / 2 ≤ Fintype.card V - 1) :
    ∃ S₁ : Finset V, #S₁ = (Fintype.card V + 1) / 2 ∧ req ⊆ S₁ ∧ w ∉ S₁ := by
  classical
  let R : Finset V := Finset.univ.erase w \ req
  have hreq_sub : req ⊆ Finset.univ.erase w := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxw ↦ hw (hxw ▸ hx), Finset.mem_univ x⟩
  have hR : #R = Fintype.card V - 1 - #req := by
    rw [Finset.card_sdiff_of_subset hreq_sub, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ]
  obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq
    (by omega : (Fintype.card V + 1) / 2 - #req ≤ #R)
  refine ⟨req ∪ T, ?_, Finset.subset_union_left, ?_⟩
  · have hdisj : Disjoint req T :=
      Finset.disjoint_left.mpr fun x hxr hxT ↦ (Finset.mem_sdiff.mp (hTR hxT)).2 hxr
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  · intro hwU
    rcases Finset.mem_union.mp hwU with hwr | hwT
    · exact hw hwr
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hwT)).1).1 rfl

private lemma fromEdgeSet_coe_edgeSet {V : Type*}
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet = (E : Set (Sym2 V)) ∧
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet.ncard = #E := by
  have hedge : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet = (E : Set (Sym2 V)) := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, and_iff_left_iff_imp]
    exact hE e
  refine ⟨hedge, ?_⟩
  rw [hedge, Set.ncard_coe_finset]

private lemma fromEdgeSet_support_univ {V : Type*}
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag)
    (hcov : ∀ v : V, ∃ w : V, s(v, w) ∈ E) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support = Set.univ := by
  ext v; simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]
  obtain ⟨w, hw⟩ := hcov v
  refine ⟨w, ?_⟩
  rw [← SimpleGraph.mem_edgeSet, (fromEdgeSet_coe_edgeSet E hE).1, Finset.mem_coe]
  exact hw

private lemma fromEdgeSet_exists_witness {V : Type*}
    {P : SimpleGraph V → Prop} {k : ℕ}
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag) (hcard : #E = k)
    (e f : Sym2 V) (he : e ∈ E) (hf : f ∉ E)
    (hP : P (SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))) :
    ∃ G : SimpleGraph V, P G ∧ G.edgeSet.ncard = k ∧ e ∈ G.edgeSet ∧ f ∉ G.edgeSet := by
  have hGe := fromEdgeSet_coe_edgeSet E hE
  exact ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), hP, hGe.2.trans hcard,
    by rw [hGe.1, Finset.mem_coe]; exact he, by rw [hGe.1, Finset.mem_coe]; exact hf⟩

private lemma fromEdgeSet_card_filter_eq {V : Type*}
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag)
    (P : Sym2 V → Prop) (K : Finset (Sym2 V)) (hKE : K ⊆ E)
    (hKP : ∀ e ∈ E, e ∈ K ↔ P e)
    {instP : DecidablePred P}
    {instF : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet} :
    #((SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset.filter P) = #K := by
  have hGe := fromEdgeSet_coe_edgeSet E hE
  refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro x hx
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, hGe.1, Finset.mem_coe] at hx
    exact (hKP x hx.1).mpr hx.2
  · intro x hxK
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, (hKP x (hKE hxK)).mp hxK⟩, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, hGe.1, Finset.mem_coe]
    exact hKE hxK

private lemma fromEdgeSet_edgeFinset_card {V : Type*}
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag)
    {instF : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet} :
    #(SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset = #E := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, (fromEdgeSet_coe_edgeSet E hE).2]

private lemma isFriendly_indicator_partition {V : Type*} [Fintype V] [DecidableEq V]
    (S₁ : Finset V) (hS₁ : #S₁ = (Fintype.card V + 1) / 2) :
    IsFriendly (fun v : V ↦ if v ∈ S₁ then (1 : ZMod 2) else 0) := by
  let g : V → ZMod 2 := fun v ↦ if v ∈ S₁ then 1 else 0
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]
  have hf1 : (Finset.univ.filter fun z : V ↦ g z = 1) = S₁ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs with hv <;> [exact iff_of_true rfl hv; exact iff_of_false (by decide) hv]
  have hf0 : (Finset.univ.filter fun z : V ↦ g z = 0) = Finset.univ \ S₁ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, g]
    split_ifs with hv <;>
      [exact iff_of_false (by decide) (not_not.mpr hv); exact iff_of_true rfl hv]
  rw [hf1, hf0, Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ, hS₁]
  omega

private def topInducedEdges {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset (Sym2 V) :=
  ((⊤ : SimpleGraph S).edgeFinset).image (Sym2.map Subtype.val)

private lemma card_sdiff_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (S₁ : Finset V) (hS₁ : #S₁ = (Fintype.card V + 1) / 2) :
    #(Finset.univ \ S₁) = Fintype.card V / 2 := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
  rw [Finset.card_univ, hS₁] at this
  omega

private lemma partition_edge_sets {V : Type*} [Fintype V] [DecidableEq V] (S₁ : Finset V) :
    let S₀ := Finset.univ \ S₁
    let g : V → ZMod 2 := fun v ↦ if v ∈ S₁ then 1 else 0
    let E_top := (⊤ : SimpleGraph V).edgeFinset
    let E_S₁ := topInducedEdges S₁
    let E_S₀ := topInducedEdges S₀
    let E_mono := E_S₁ ∪ E_S₀
    let E_cross := E_top \ E_mono
    E_S₁ ⊆ E_top ∧ E_S₀ ⊆ E_top ∧ Disjoint E_S₁ E_S₀ ∧
      #E_S₁ = (#S₁).choose 2 ∧ #E_S₀ = (#S₀).choose 2 ∧
      #E_mono = (#S₁).choose 2 + (#S₀).choose 2 ∧
      #E_cross = #S₁ * #S₀ ∧
      (∀ e ∈ E_top, (e ∈ E_S₁ ↔ Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map g) = 1)) ∧
      (∀ e ∈ E_top, (e ∈ E_mono ↔ Sym2.lift ⟨(· + ·), add_comm⟩ (e.map g) = 0)) ∧
      (∀ e ∈ E_top,
        (e ∈ E_mono ↔ Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map g) = true)) := by
  intro S₀ g E_top E_S₁ E_S₀ E_mono E_cross
  have hS₁sub : E_S₁ ⊆ E_top := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with
    | _ u v =>
      have huv' : (⊤ : SimpleGraph S₁).Adj u v := (⊤ : SimpleGraph S₁).mem_edgeFinset.mp he'
      exact (⊤ : SimpleGraph V).mem_edgeFinset.mpr fun h ↦ huv' (Subtype.ext h)
  have hS₀sub : E_S₀ ⊆ E_top := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with
    | _ u v =>
      have huv' : (⊤ : SimpleGraph S₀).Adj u v := (⊤ : SimpleGraph S₀).mem_edgeFinset.mp he'
      exact (⊤ : SimpleGraph V).mem_edgeFinset.mpr fun h ↦ huv' (Subtype.ext h)
  have hdisj : Disjoint E_S₁ E_S₀ := by
    rw [Finset.disjoint_left]
    intro e h1 h0
    rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp h0 with ⟨e₀, _, heq⟩
    induction e₁ using Sym2.inductionOn with
    | _ u₁ v₁ =>
      induction e₀ using Sym2.inductionOn with
      | _ u₀ v₀ =>
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact (Finset.mem_sdiff.mp (hu ▸ u₀.2)).2 u₁.2
        · exact (Finset.mem_sdiff.mp (hu ▸ u₀.2)).2 v₁.2
  have hc1 : #E_S₁ = (#S₁).choose 2 := by
    dsimp only [E_S₁, topInducedEdges]
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  have hc0 : #E_S₀ = (#S₀).choose 2 := by
    dsimp only [E_S₀, topInducedEdges]
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  have hcmono : #E_mono = (#S₁).choose 2 + (#S₀).choose 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc0]
  have hccross : #E_cross = #S₁ * #S₀ := by
    have hsum : #E_cross + #E_mono = #E_top :=
      Finset.card_sdiff_add_card_eq_card (Finset.union_subset hS₁sub hS₀sub)
    have hn : Fintype.card V = #S₁ + #S₀ := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
      rw [Finset.card_univ] at this
      change #S₀ + #S₁ = Fintype.card V at this
      omega
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hn, Nat.add_choose_two] at hsum
    omega
  have hmemS₁ : ∀ e ∈ E_top, (e ∈ E_S₁ ↔ Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map g) = 1) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeFinset.mp he
      simp only [Sym2.map_mk, Sym2.lift_mk, g]
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨e', _, heq⟩
        induction e' using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [a.2, b.2]
      · intro hmul
        by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
        · refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
          exact (⊤ : SimpleGraph S₁).mem_edgeFinset.mpr fun h ↦ huv (congrArg Subtype.val h)
        · simp [hu, hv] at hmul
        · simp [hu, hv] at hmul
        · simp [hu, hv] at hmul
  have hmemMonoAdd :
      ∀ e ∈ E_top, (e ∈ E_mono ↔ Sym2.lift ⟨(· + ·), add_comm⟩ (e.map g) = 0) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeFinset.mp he
      simp only [E_mono, Finset.mem_union, Sym2.map_mk, Sym2.lift_mk, g]
      constructor
      · rintro (h | h)
        · rcases Finset.mem_image.mp h with ⟨e', _, heq⟩
          induction e' using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp only [SetLike.coe_mem, ↓reduceIte] <;> decide
        · rcases Finset.mem_image.mp h with ⟨e', _, heq⟩
          induction e' using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.map_mk] at heq
            have ha := (Finset.mem_sdiff.mp a.2).2
            have hb := (Finset.mem_sdiff.mp b.2).2
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
      · intro hadd
        by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
        · left
          refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
          exact (⊤ : SimpleGraph S₁).mem_edgeFinset.mpr fun h ↦ huv (congrArg Subtype.val h)
        · simp [hu, hv] at hadd
        · simp [hu, hv] at hadd
        · right
          have hu0 : u ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          have hv0 : v ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          refine Finset.mem_image.mpr ⟨s(⟨u, hu0⟩, ⟨v, hv0⟩), ?_, rfl⟩
          exact (⊤ : SimpleGraph S₀).mem_edgeFinset.mpr fun h ↦ huv (congrArg Subtype.val h)
  have hmemMonoBeq :
      ∀ e ∈ E_top,
        (e ∈ E_mono ↔ Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map g) = true) := by
    intro e he
    rw [hmemMonoAdd e he]
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.lift_mk]
      rcases zmod2_eq_zero_or_one (g u) with hu0 | hu1
      · rcases zmod2_eq_zero_or_one (g v) with hv0 | hv1
        · simp only [hu0, hv0, beq_iff_eq]; decide
        · simp only [hu0, hv1, beq_iff_eq]; decide
      · rcases zmod2_eq_zero_or_one (g v) with hv0 | hv1
        · simp only [hu1, hv0, beq_iff_eq]; decide
        · simp only [hu1, hv1, beq_iff_eq]; decide
  exact ⟨hS₁sub, hS₀sub, hdisj, hc1, hc0, hcmono, hccross, hmemS₁, hmemMonoAdd, hmemMonoBeq⟩

end CountingInfrastructure

/-! ### 2. Section 3.1.2: Largest `(ZMod 2, +)`-Cordial Graphs -/

section AddCordialExtremes

/-- Maximum number of edges in a `(ZMod 2, +)`-cordial graph on `n` vertices
(`n.choose 2 - (n / 2 - 1)`). -/
@[expose] def addCordialMaxEdges (n : ℕ) : ℕ := n.choose 2 - (n / 2 - 1)

/-- Definitional unfolding of `addCordialMaxEdges`. -/
theorem addCordialMaxEdges_def (n : ℕ) :
    addCordialMaxEdges n = n.choose 2 - (n / 2 - 1) := by rfl

/-- Even-order formula `2 * k ^ 2 - 2 * k + 1` for `addCordialMaxEdges (2 * k)` (`k ≥ 1`). -/
theorem addCordialMaxEdges_even {k : ℕ} (hk : 1 ≤ k) :
    addCordialMaxEdges (2 * k) = 2 * k ^ 2 - 2 * k + 1 := by
  rw [addCordialMaxEdges_def, Nat.choose_two_right]
  have hdiv : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [hdiv, show 2 * k / 2 = k by omega]
  have h1 : k * (2 * k - 1) + k = 2 * k ^ 2 := by
    calc
      k * (2 * k - 1) + k = k * ((2 * k - 1) + 1) := by ring
      _ = k * (2 * k) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 * k ^ 2 := by ring
  have h2 : 2 * k ≤ 2 * k ^ 2 := by
    calc
      2 * k = 2 * (k * 1) := by ring
      _ ≤ 2 * (k * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hk)
      _ = 2 * k ^ 2 := by ring
  omega

/-- Odd-order formula `2 * k ^ 2 + 1` for `addCordialMaxEdges (2 * k + 1)` (`k ≥ 1`). -/
theorem addCordialMaxEdges_odd {k : ℕ} (hk : 1 ≤ k) :
    addCordialMaxEdges (2 * k + 1) = 2 * k ^ 2 + 1 := by
  rw [addCordialMaxEdges_def, Nat.choose_two_right]
  have hdiv : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
    have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      rw [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [hdiv, show (2 * k + 1) / 2 = k by omega]
  have h1 : (2 * k + 1) * k = 2 * k ^ 2 + k := by ring
  omega

/-- Monotonicity of `addCordialMaxEdges`. -/
theorem addCordialMaxEdges_mono : Monotone addCordialMaxEdges := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [addCordialMaxEdges_def, addCordialMaxEdges_def]
  have hsucc : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.add_comm]
  rw [hsucc]; omega

/-- Any `(ZMod 2, +)`-cordial graph on `V` has at most `addCordialMaxEdges (Fintype.card V)`
edges (`edgeFinset` version). -/
theorem card_edgeFinset_le_of_isAddCordial [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsAddCordial G) :
    #G.edgeFinset ≤ addCordialMaxEdges (Fintype.card V) := by
  classical
  rw [isAddCordial_iff_counts] at h
  rcases h with ⟨f, hfv, hc⟩
  dsimp only at hc
  have hsb := support_partition_bounds G f hfv
  dsimp only at hsb
  rcases hsb with ⟨hsum, hcard, ha, hb, _, _, _, hedge⟩
  set S₀ := G.support.toFinset.filter fun v ↦ f v = 0
  set S₁ := G.support.toFinset.filter fun v ↦ f v = 1
  set E₀ := G.edgeFinset.filter fun e ↦ Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0
  have hE₀_sub : ∀ e ∈ E₀, (∀ v ∈ e, v ∈ S₀) ∨ (∀ v ∈ e, v ∈ S₁) := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he.1
      have hu_sup : u ∈ G.support.toFinset := Set.mem_toFinset.mpr hadj.mem_support_left
      have hv_sup : v ∈ G.support.toFinset := Set.mem_toFinset.mpr hadj.mem_support_right
      have hadd : f u + f v = 0 := he.2
      have hfeq : f u = f v := by
        rcases zmod2_eq_zero_or_one (f u) with hu0 | hu1 <;>
          rcases zmod2_eq_zero_or_one (f v) with hv0 | hv1 <;>
          simp [*] at hadd ⊢
      rcases zmod2_eq_zero_or_one (f u) with h0 | h1
      · left; intro w hw; rw [Finset.mem_filter]
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨hu_sup, h0⟩
        · exact ⟨hv_sup, hfeq.symm.trans h0⟩
      · right; intro w hw; rw [Finset.mem_filter]
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨hu_sup, h1⟩
        · exact ⟨hv_sup, hfeq.symm.trans h1⟩
  let E₀₀ := E₀.filter fun e ↦ ∀ v ∈ e, v ∈ S₀
  let E₁₁ := E₀.filter fun e ↦ ∀ v ∈ e, v ∈ S₁
  have hc₀_le : #E₀ ≤ #E₀₀ + #E₁₁ := by
    have hunion : E₀ ⊆ E₀₀ ∪ E₁₁ := by
      intro e he
      rcases hE₀_sub e he with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
    exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  have hc₀_choose : #E₀ ≤ (#S₀).choose 2 + (#S₁).choose 2 :=
    hc₀_le.trans (Nat.add_le_add
      (card_subset_induce_le G S₀ E₀₀
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun _ he ↦ (Finset.mem_filter.mp he).2))
      (card_subset_induce_le G S₁ E₁₁
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun _ he ↦ (Finset.mem_filter.mp he).2)))
  have hm := add_choose_two_of_diff_le_one ha hb
  have hm_choose :
      (#G.support.toFinset).choose 2 = (#S₀).choose 2 + (#S₁).choose 2 + #S₀ * #S₁ := by
    rw [← hsum, Nat.add_choose_two]
  have hm_bound : #G.edgeFinset ≤ addCordialMaxEdges (#G.support.toFinset) := by
    rw [addCordialMaxEdges_def]
    rcases Nat.lt_or_ge (#G.support.toFinset) 2 with hm2 | hm2
    · have hc2 : (#G.support.toFinset).choose 2 = 0 := Nat.choose_eq_zero_of_lt hm2
      omega
    · have hhalf : 1 ≤ #G.support.toFinset / 2 := Nat.div_pos hm2 (by decide)
      omega
  exact hm_bound.trans (addCordialMaxEdges_mono hcard)

/-- Any `(ZMod 2, +)`-cordial graph on `V` has at most `addCordialMaxEdges (Fintype.card V)`
edges (`edgeSet.ncard` version). -/
theorem ncard_edgeSet_le_of_isAddCordial [Fintype V] (G : SimpleGraph V) (h : IsAddCordial G) :
    G.edgeSet.ncard ≤ addCordialMaxEdges (Fintype.card V) := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_of_isAddCordial G h

/-- Even-order specialization of `card_edgeFinset_le_of_isAddCordial`
(`2 * k ^ 2 - 2 * k + 1`). -/
theorem card_edgeFinset_le_of_isAddCordial_even [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsAddCordial G) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 * k) :
    #G.edgeFinset ≤ 2 * k ^ 2 - 2 * k + 1 := by
  have hle := card_edgeFinset_le_of_isAddCordial G h
  rwa [hcard, addCordialMaxEdges_even hk] at hle

/-- Odd-order specialization of `card_edgeFinset_le_of_isAddCordial` (`2 * k ^ 2 + 1`). -/
theorem card_edgeFinset_le_of_isAddCordial_odd [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsAddCordial G) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 * k + 1) :
    #G.edgeFinset ≤ 2 * k ^ 2 + 1 := by
  have hle := card_edgeFinset_le_of_isAddCordial G h
  rwa [hcard, addCordialMaxEdges_odd hk] at hle

/-- Section 3.1.2: The complete graph on `V` is `(ZMod 2, +)`-cordial iff `Fintype.card V ≤ 3`. -/
theorem isAddCordial_completeGraph_iff [Fintype V] :
    IsAddCordial (⊤ : SimpleGraph V) ↔ Fintype.card V ≤ 3 := by
  classical
  constructor
  · intro h
    by_contra hn
    have h4 : 4 ≤ Fintype.card V := by omega
    have hle := card_edgeFinset_le_of_isAddCordial (⊤ : SimpleGraph V) h
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, addCordialMaxEdges_def] at hle
    have hpos : 1 ≤ Fintype.card V / 2 - 1 := by omega
    have hchoose : 6 ≤ (Fintype.card V).choose 2 :=
      (by decide : 6 = (4 : ℕ).choose 2) ▸ Nat.choose_le_choose 2 h4
    omega
  · intro hn
    rcases (by omega : Fintype.card V ≤ 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3) with
        h1 | h2 | h3
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      rw [Subsingleton.elim (⊤ : SimpleGraph V) ⊥]; exact isAddCordial_bot
    · let φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h2]))
      refine (iso_isAddCordial_iff φ).mp
        ((isAddCordial_iff_counts _).mpr ⟨![0, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)
    · let φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h3]))
      refine (iso_isAddCordial_iff φ).mp
        ((isAddCordial_iff_counts _).mpr ⟨![0, 0, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 0, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)

/-- Edge-avoiding extremal `(ZMod 2, +)`-cordial witness for `4 ≤ Fintype.card V`: for any two
distinct edges `e ≠ f` of `⊤`, there exists a `(ZMod 2, +)`-cordial graph on `V` with
`addCordialMaxEdges (Fintype.card V)` edges containing `e` and avoiding `f`. -/
theorem exists_isAddCordial_maxEdges_edge_avoiding [Fintype V] (hn : 4 ≤ Fintype.card V)
    (e f : Sym2 V) (he : e ∈ (⊤ : SimpleGraph V).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph V).edgeSet) (hne : e ≠ f) :
    ∃ G : SimpleGraph V,
      IsAddCordial G ∧
      G.edgeSet.ncard = addCordialMaxEdges (Fintype.card V) ∧
      e ∈ G.edgeSet ∧ f ∉ G.edgeSet := by
  classical
  induction f using Sym2.inductionOn with
  | _ c d =>
    have hcd : c ≠ d := hf
    obtain ⟨S₁, hS₁card, hreq, hdS₁⟩ := exists_balanced_subset_avoiding {c} d
      (by simp [hcd.symm]) (by simp; omega) (by omega)
    have hcS₁ : c ∈ S₁ := hreq (Finset.mem_singleton_self c)
    let S₀ := Finset.univ \ S₁
    have hS₀card : #S₀ = Fintype.card V / 2 := card_sdiff_balanced S₁ hS₁card
    have hpe := partition_edge_sets S₁
    dsimp only at hpe
    rcases hpe with ⟨hS₁sub, hS₀sub, _, _, _, hcmono, hccross, _, hmemMono, _⟩
    let g : V → ZMod 2 := fun v ↦ if v ∈ S₁ then 1 else 0
    let E_top := (⊤ : SimpleGraph V).edgeFinset
    let E_mono := topInducedEdges S₁ ∪ topInducedEdges S₀
    let E_cross := E_top \ E_mono
    have hf_top : s(c, d) ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr hcd
    have he_top : e ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr he
    have hf_not_mono : s(c, d) ∉ E_mono := by
      rw [hmemMono s(c, d) hf_top]
      simp only [Sym2.map_mk, Sym2.lift_mk, hcS₁, ↓reduceIte, hdS₁]
      decide
    have hf_cross : s(c, d) ∈ E_cross := Finset.mem_sdiff.mpr ⟨hf_top, hf_not_mono⟩
    have hdiff_eq : #E_cross = #E_mono + Fintype.card V / 2 := by
      rw [hccross, hcmono, hS₁card, hS₀card, half_mul_ceil_half_eq_add_choose_two]
    have hneed : #E_mono + 1 ≤ #(E_cross.erase s(c, d)) := by
      rw [Finset.card_erase_of_mem hf_cross]; omega
    obtain ⟨K_cross, hK_sub, hK_card, heK⟩ :
        ∃ K_cross ⊆ E_cross.erase s(c, d),
          #K_cross = #E_mono + 1 ∧ (e ∈ E_cross → e ∈ K_cross) := by
      by_cases hec : e ∈ E_cross
      · have he_er : e ∈ E_cross.erase s(c, d) := Finset.mem_erase.mpr ⟨hne, hec⟩
        obtain ⟨K₀, hK₀sub, hK₀card⟩ := Finset.exists_subset_card_eq
          (by rw [Finset.card_erase_of_mem he_er]; omega :
            #E_mono ≤ #((E_cross.erase s(c, d)).erase e))
        refine ⟨insert e K₀,
          Finset.insert_subset_iff.mpr ⟨he_er, hK₀sub.trans (Finset.erase_subset _ _)⟩,
          ?_, fun _ ↦ Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem
          (fun h ↦ (Finset.mem_erase.mp (hK₀sub h)).1 rfl), hK₀card]
      · obtain ⟨K_cross, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hneed
        exact ⟨K_cross, hKsub, hKcard, fun h ↦ absurd h hec⟩
    let E := E_mono ∪ K_cross
    have hEsub : E ⊆ E_top := Finset.union_subset (Finset.union_subset hS₁sub hS₀sub)
      (hK_sub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset))
    have hEdiag : ∀ x ∈ E, ¬x.IsDiag := fun x hx ↦
      (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
        ((⊤ : SimpleGraph V).mem_edgeFinset.mp (hEsub hx))
    have hdisjEK : Disjoint E_mono K_cross := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hK_sub hx2))).2 hx1
    have hEcard : #E = addCordialMaxEdges (Fintype.card V) := by
      rw [Finset.card_union_of_disjoint hdisjEK, hK_card, hcmono, hS₁card, hS₀card,
        addCordialMaxEdges_def]
      have htotal : (Fintype.card V).choose 2 =
          ((Fintype.card V + 1) / 2).choose 2 + (Fintype.card V / 2).choose 2 +
            ((Fintype.card V + 1) / 2) * (Fintype.card V / 2) := by
        rw [← Nat.add_choose_two,
          show (Fintype.card V + 1) / 2 + Fintype.card V / 2 = Fintype.card V by omega]
      rw [htotal, half_mul_ceil_half_eq_add_choose_two]; omega
    refine fromEdgeSet_exists_witness E hEdiag hEcard e s(c, d) ?_ ?_ ?_
    · rw [Finset.mem_union]
      by_cases hec : e ∈ E_cross
      · exact Or.inr (heK hec)
      · left; by_contra heM; exact hec (Finset.mem_sdiff.mpr ⟨he_top, heM⟩)
    · rw [Finset.mem_union]
      rintro (h | h)
      · exact hf_not_mono h
      · exact (Finset.mem_erase.mp (hK_sub h)).1 rfl
    · rw [isAddCordial_iff_counts]
      have hsup : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support = Set.univ :=
        fromEdgeSet_support_univ E hEdiag fun v ↦ by
          by_cases hv : v ∈ S₁
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hv]; omega : 0 < #(S₁.erase v))
            rcases Finset.mem_erase.mp hw with ⟨hwv, hwS₁⟩
            refine ⟨w, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨s(⟨v, hv⟩, ⟨w, hwS₁⟩), ?_, rfl⟩))⟩
            exact (⊤ : SimpleGraph S₁).mem_edgeFinset.mpr
              fun h ↦ hwv (congrArg Subtype.val h).symm
          · have hv0 : v ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
            obtain ⟨w, hw⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hv0]; omega : 0 < #(S₀.erase v))
            rcases Finset.mem_erase.mp hw with ⟨hwv, hwS₀⟩
            refine ⟨w, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨s(⟨v, hv0⟩, ⟨w, hwS₀⟩), ?_, rfl⟩))⟩
            exact (⊤ : SimpleGraph S₀).mem_edgeFinset.mpr
              fun h ↦ hwv (congrArg Subtype.val h).symm
      refine ⟨g, isFriendly_restrict_univ hsup (isFriendly_indicator_partition S₁ hS₁card), ?_⟩
      dsimp only [g]
      rw [fromEdgeSet_card_filter_eq E hEdiag
          (fun x ↦ Sym2.lift ⟨(· + ·), add_comm⟩ (x.map fun v ↦ if v ∈ S₁ then 1 else 0) = 0)
          E_mono Finset.subset_union_left (fun x hxE ↦ hmemMono x (hEsub hxE)),
        fromEdgeSet_edgeFinset_card E hEdiag, Finset.card_union_of_disjoint hdisjEK, hK_card]
      omega

/-- Tightness of `addCordialMaxEdges` for every `n : ℕ`. -/
theorem exists_isAddCordial_card_edgeSet_eq (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsAddCordial G ∧ G.edgeSet.ncard = addCordialMaxEdges n := by
  by_cases hn : n ≤ 3
  · refine ⟨⊤, isAddCordial_completeGraph_iff.mpr (by simpa using hn), ?_⟩
    rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      addCordialMaxEdges_def]
    omega
  · obtain ⟨e, f, he, hf, hne⟩ := exists_two_distinct_edges_top (by omega : 4 ≤ n)
    obtain ⟨G, hG, hcard, _⟩ := exists_isAddCordial_maxEdges_edge_avoiding
      (by rw [Fintype.card_fin]; omega) e f he hf hne
    exact ⟨G, hG, by rwa [Fintype.card_fin] at hcard⟩

end AddCordialExtremes

/-! ### 3. Section 3.2.2: Largest `(ZMod 2, ×)`-Cordial Graphs and Erratum 2 -/

section ProdCordialExtremes

/-- The edge bound claimed in Section 3.2.2 (`main.tex:181`), which omits the `+1` slack for
`c₀ = c₁ + 1` (Erratum 2). -/
@[expose] def prodCordialPaperBound (n : ℕ) : ℕ := ((n + 1) / 2) * ((n + 1) / 2 - 1)

/-- Definitional unfolding of `prodCordialPaperBound`. -/
theorem prodCordialPaperBound_def (n : ℕ) :
    prodCordialPaperBound n = ((n + 1) / 2) * ((n + 1) / 2 - 1) := by rfl

/-- Exact maximum number of edges in a `(ZMod 2, ×)`-cordial graph on `n` vertices. -/
@[expose] def prodCordialMaxEdges (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ((n + 1) / 2) * ((n + 1) / 2 - 1) + 1

/-- Definitional unfolding of `prodCordialMaxEdges`. -/
theorem prodCordialMaxEdges_def (n : ℕ) :
    prodCordialMaxEdges n =
      if n ≤ 1 then 0 else ((n + 1) / 2) * ((n + 1) / 2 - 1) + 1 := by rfl

private lemma pathGraph_four_support : (SimpleGraph.pathGraph 4).support = Set.univ := by
  ext i; simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]
  fin_cases i
  · exact ⟨1, by rw [SimpleGraph.pathGraph_adj]; decide⟩
  · exact ⟨0, by rw [SimpleGraph.pathGraph_adj]; decide⟩
  · exact ⟨1, by rw [SimpleGraph.pathGraph_adj]; decide⟩
  · exact ⟨2, by rw [SimpleGraph.pathGraph_adj]; decide⟩

/-- Erratum 2 witness: `P₄` is `(ZMod 2, ×)`-cordial (via `![1, 1, 0, 0]`). -/
theorem isProdCordial_pathGraph_four : IsProdCordial (SimpleGraph.pathGraph 4) := by
  rw [isProdCordial_iff_counts]
  refine ⟨![1, 1, 0, 0], isFriendly_restrict_univ pathGraph_four_support ?_, by decide⟩
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide

/-- Erratum 2: `P₄` has `3` edges, strictly exceeding `prodCordialPaperBound 4 = 2`. -/
theorem card_edgeFinset_pathGraph_four_gt_paperBound :
    prodCordialPaperBound 4 < #(SimpleGraph.pathGraph 4).edgeFinset := by decide

/-- Any `(ZMod 2, ×)`-cordial graph on `V` has at most `prodCordialMaxEdges (Fintype.card V)`
edges (`edgeFinset` version). -/
theorem card_edgeFinset_le_of_isProdCordial [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsProdCordial G) :
    #G.edgeFinset ≤ prodCordialMaxEdges (Fintype.card V) := by
  classical
  rw [prodCordialMaxEdges_def]
  split_ifs with hn
  · have hle : #G.edgeFinset ≤ (Fintype.card V).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have h0 : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  · rw [isProdCordial_iff_counts] at h
    rcases h with ⟨f, hfv, hc⟩
    dsimp only at hc
    have hsb := support_partition_bounds G f hfv
    dsimp only at hsb
    rcases hsb with ⟨_, _, _, _, _, hS₁_le, _, _⟩
    set S₁ := G.support.toFinset.filter fun v ↦ f v = 1
    set E₁ := G.edgeFinset.filter fun e ↦ Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1
    have hE₁_sub : ∀ e ∈ E₁, ∀ v ∈ e, v ∈ S₁ := by
      intro e he w hw
      rw [Finset.mem_filter] at he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he.1
        have hmul : f u * f v = 1 := he.2
        have huv1 : f u = 1 ∧ f v = 1 := by
          rcases zmod2_eq_zero_or_one (f u) with hu0 | hu1 <;>
            rcases zmod2_eq_zero_or_one (f v) with hv0 | hv1 <;>
            simp [*] at hmul ⊢
        rw [Finset.mem_filter]
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨Set.mem_toFinset.mpr hadj.mem_support_left, huv1.1⟩
        · exact ⟨Set.mem_toFinset.mpr hadj.mem_support_right, huv1.2⟩
    have hc₁_ceil : #E₁ ≤ ((Fintype.card V + 1) / 2).choose 2 :=
      (card_subset_induce_le G S₁ E₁ (Finset.filter_subset _ _) hE₁_sub).trans
        (Nat.choose_le_choose 2 hS₁_le)
    have h2c := two_mul_choose_two ((Fintype.card V + 1) / 2)
    omega

/-- Any `(ZMod 2, ×)`-cordial graph on `V` has at most `prodCordialMaxEdges (Fintype.card V)`
edges (`edgeSet.ncard` version). -/
theorem ncard_edgeSet_le_of_isProdCordial [Fintype V] (G : SimpleGraph V) (h : IsProdCordial G) :
    G.edgeSet.ncard ≤ prodCordialMaxEdges (Fintype.card V) := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_of_isProdCordial G h

private lemma prodCordialMaxEdges_lt_choose_two {n : ℕ} (hn : 4 ≤ n) :
    prodCordialMaxEdges n < n.choose 2 := by
  rw [prodCordialMaxEdges_def]; split_ifs; · omega
  set k := (n + 1) / 2
  set m := n / 2
  have h2k := two_mul_choose_two k
  have htotal : n.choose 2 = k.choose 2 + m.choose 2 + k * m := by
    rw [← (by omega : k + m = n), Nat.add_choose_two]
  have hcm : k.choose 2 ≤ m.choose 2 + m := by
    calc
      k.choose 2 ≤ (m + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      _ = m.choose 2 + m := by
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.add_comm]
  have hmul : m + 2 ≤ k * m := by
    calc
      m + 2 ≤ 2 * m := by omega
      _ ≤ k * m := Nat.mul_le_mul_right m (by omega)
  omega

/-- Section 3.2.2: The complete graph on `V` is `(ZMod 2, ×)`-cordial iff `Fintype.card V ≤ 3`. -/
theorem isProdCordial_completeGraph_iff [Fintype V] :
    IsProdCordial (⊤ : SimpleGraph V) ↔ Fintype.card V ≤ 3 := by
  classical
  constructor
  · intro h
    by_contra hn
    have hle := card_edgeFinset_le_of_isProdCordial (⊤ : SimpleGraph V) h
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hle
    exact absurd hle (not_le_of_gt (prodCordialMaxEdges_lt_choose_two (by omega)))
  · intro hn
    rcases (by omega : Fintype.card V ≤ 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3) with
        h1 | h2 | h3
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      rw [Subsingleton.elim (⊤ : SimpleGraph V) ⊥]; exact isProdCordial_bot
    · let φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h2]))
      refine (iso_isProdCordial_iff φ).mp
        ((isProdCordial_iff_counts _).mpr ⟨![0, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)
    · let φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h3]))
      refine (iso_isProdCordial_iff φ).mp
        ((isProdCordial_iff_counts _).mpr ⟨![0, 1, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 1, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)

/-- Edge-avoiding extremal `(ZMod 2, ×)`-cordial witness for `4 ≤ Fintype.card V`: for any two
distinct edges `e ≠ f` of `⊤`, there exists a `(ZMod 2, ×)`-cordial graph on `V` with
`prodCordialMaxEdges (Fintype.card V)` edges containing `e` and avoiding `f`. -/
theorem exists_isProdCordial_maxEdges_edge_avoiding [Fintype V] (hn : 4 ≤ Fintype.card V)
    (e f : Sym2 V) (he : e ∈ (⊤ : SimpleGraph V).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph V).edgeSet) (hne : e ≠ f) :
    ∃ G : SimpleGraph V,
      IsProdCordial G ∧
      G.edgeSet.ncard = prodCordialMaxEdges (Fintype.card V) ∧
      e ∈ G.edgeSet ∧ f ∉ G.edgeSet := by
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      have hab : a ≠ b := he
      have hcd : c ≠ d := hf
      have hw : ∃ w : V, (w = c ∨ w = d) ∧ w ≠ a ∧ w ≠ b := by
        by_cases hc : c = a ∨ c = b
        · refine ⟨d, Or.inr rfl, fun hda ↦ ?_, fun hdb ↦ ?_⟩
          · rcases hc with hca | hcb
            · exact hcd (hca.trans hda.symm)
            · exact hne (by rw [hcb, hda, Sym2.eq_swap])
          · rcases hc with hca | hcb
            · exact hne (by rw [hca, hdb, Sym2.eq_swap])
            · exact hcd (hcb.trans hdb.symm)
        · push Not at hc; exact ⟨c, Or.inl rfl, hc.1, hc.2⟩
      rcases hw with ⟨w, hwcd, hwa, hwb⟩
      have hwab : w ∉ ({a, b} : Finset V) := by simp [hwa, hwb]
      have hab_card : #({a, b} : Finset V) = 2 := Finset.card_pair hab
      obtain ⟨S₁, hS₁card, hreq, hwS₁⟩ := exists_balanced_subset_avoiding {a, b} w hwab
        (by rw [hab_card]; omega) (by omega)
      have haS₁ : a ∈ S₁ := hreq (by simp)
      have hbS₁ : b ∈ S₁ := hreq (by simp)
      let S₀ := Finset.univ \ S₁
      have hS₀card : #S₀ = Fintype.card V / 2 := card_sdiff_balanced S₁ hS₁card
      have hpe := partition_edge_sets S₁
      dsimp only at hpe
      rcases hpe with ⟨hS₁sub, _, _, hc1, _, _, _, hmemS₁, _, _⟩
      let g : V → ZMod 2 := fun v ↦ if v ∈ S₁ then 1 else 0
      let E_top := (⊤ : SimpleGraph V).edgeFinset
      let E_S₁ := topInducedEdges S₁
      let E_out := E_top \ E_S₁
      have he_top : s(a, b) ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr hab
      have hf_top : s(c, d) ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr hcd
      have he_S₁ : s(a, b) ∈ E_S₁ := by
        dsimp only [E_S₁]
        rw [hmemS₁ s(a, b) he_top]
        simp only [Sym2.map_mk, Sym2.lift_mk, haS₁, ↓reduceIte, hbS₁, mul_one]
      have hf_not_S₁ : s(c, d) ∉ E_S₁ := by
        dsimp only [E_S₁]
        rw [hmemS₁ s(c, d) hf_top]
        rcases hwcd with rfl | rfl <;> simp [hwS₁]
      have hf_out : s(c, d) ∈ E_out := Finset.mem_sdiff.mpr ⟨hf_top, hf_not_S₁⟩
      have hpick : ∀ y ∈ S₀, ∃ x ∈ S₁, s(y, x) ≠ s(c, d) := by
        intro y _
        obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < #S₁)
        by_cases h1 : s(y, x₁) = s(c, d)
        · refine ⟨x₂, hx₂, fun h2 ↦ ?_⟩
          rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨_, hx12⟩ | ⟨rfl, rfl⟩
          · exact hxne hx12
          · exact hxne rfl
        · exact ⟨x₁, hx₁, h1⟩
      let coverMap : S₀ → Sym2 V := fun y ↦ s(y.1, (hpick y.1 y.2).choose)
      let C : Finset (Sym2 V) := Finset.univ.image coverMap
      have hcov_inj : Function.Injective coverMap := by
        intro y₁ y₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨hy, _⟩ | ⟨hyx, _⟩
        · exact Subtype.ext hy
        · exact absurd (hyx ▸ (hpick y₂.1 y₂.2).choose_spec.1) (Finset.mem_sdiff.mp y₁.2).2
      have hC_card : #C = #S₀ := by
        rw [Finset.card_image_of_injective _ hcov_inj, Finset.card_univ, Fintype.card_coe]
      have hC_sub : C ⊆ E_out.erase s(c, d) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        have hy0 := y.2
        have hx1 := (hpick y.1 hy0).choose_spec.1
        have hne_yx : y.1 ≠ (hpick y.1 hy0).choose := fun h ↦
          (Finset.mem_sdiff.mp hy0).2 (h ▸ hx1)
        refine Finset.mem_erase.mpr ⟨(hpick y.1 hy0).choose_spec.2,
          Finset.mem_sdiff.mpr ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_yx, ?_⟩⟩
        dsimp only [E_S₁]
        rw [hmemS₁ _ ((⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_yx)]
        have hyS₁ : y.1 ∉ S₁ := (Finset.mem_sdiff.mp hy0).2
        dsimp only [coverMap]
        simp only [Sym2.map_mk, Sym2.lift_mk]
        simp [hyS₁]
      have hC_le : #C ≤ (#S₁).choose 2 + 1 := by
        rw [hC_card, hS₀card, hS₁card]
        have h2c := two_mul_choose_two ((Fintype.card V + 1) / 2)
        have hk2 : 2 ≤ (Fintype.card V + 1) / 2 := by omega
        have hmul : 2 * ((Fintype.card V + 1) / 2) ≤
            ((Fintype.card V + 1) / 2) * ((Fintype.card V + 1) / 2 - 1) + 2 := by
          rcases Nat.exists_eq_add_of_le hk2 with ⟨t, ht⟩
          rw [ht]
          have hsub1 : 2 + t - 1 = t + 1 := by omega
          rw [hsub1]; nlinarith
        omega
      have hlt := prodCordialMaxEdges_lt_choose_two hn
      rw [prodCordialMaxEdges_def] at hlt
      split_ifs at hlt with h1
      · omega
      rw [← hS₁card] at hlt
      have h2c := two_mul_choose_two (#S₁)
      have hneed_out : (#S₁).choose 2 + 1 ≤ #(E_out.erase s(c, d)) := by
        rw [Finset.card_erase_of_mem hf_out, Finset.card_sdiff_of_subset hS₁sub,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hc1]
        omega
      obtain ⟨K_extra, hKe_sub, hKe_card⟩ := Finset.exists_subset_card_eq
        (by rw [Finset.card_sdiff_of_subset hC_sub]; omega :
          (#S₁).choose 2 + 1 - #C ≤ #((E_out.erase s(c, d)) \ C))
      let K_out := C ∪ K_extra
      have hK_sub : K_out ⊆ E_out.erase s(c, d) :=
        Finset.union_subset hC_sub (hKe_sub.trans Finset.sdiff_subset)
      have hdisjCK : Disjoint C K_extra :=
        Finset.disjoint_left.mpr fun _ hxC hxKe ↦ (Finset.mem_sdiff.mp (hKe_sub hxKe)).2 hxC
      have hK_card : #K_out = (#S₁).choose 2 + 1 := by
        rw [Finset.card_union_of_disjoint hdisjCK, hKe_card]; omega
      let E := E_S₁ ∪ K_out
      have hEsub : E ⊆ E_top := Finset.union_subset hS₁sub
        (hK_sub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset))
      have hEdiag : ∀ x ∈ E, ¬x.IsDiag := fun x hx ↦
        (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
          ((⊤ : SimpleGraph V).mem_edgeFinset.mp (hEsub hx))
      have hdisjEK : Disjoint E_S₁ K_out := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hK_sub hx2))).2 hx1
      have hEcard : #E = prodCordialMaxEdges (Fintype.card V) := by
        rw [Finset.card_union_of_disjoint hdisjEK, hK_card, hc1, hS₁card, prodCordialMaxEdges_def]
        split_ifs
        have h2c' := two_mul_choose_two ((Fintype.card V + 1) / 2)
        omega
      refine fromEdgeSet_exists_witness E hEdiag hEcard s(a, b) s(c, d)
        (Finset.mem_union_left _ he_S₁) ?_ ?_
      · rw [Finset.mem_union]
        rintro (h | h)
        · exact hf_not_S₁ h
        · exact (Finset.mem_erase.mp (hK_sub h)).1 rfl
      · rw [isProdCordial_iff_counts]
        have hsup : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support = Set.univ :=
          fromEdgeSet_support_univ E hEdiag fun v ↦ by
            by_cases hv : v ∈ S₁
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp
                (by rw [Finset.card_erase_of_mem hv]; omega : 0 < #(S₁.erase v))
              rcases Finset.mem_erase.mp hu with ⟨huv, huS₁⟩
              refine ⟨u, Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s(⟨v, hv⟩, ⟨u, huS₁⟩), ?_, rfl⟩)⟩
              exact (⊤ : SimpleGraph S₁).mem_edgeFinset.mpr
                fun h ↦ huv (congrArg Subtype.val h).symm
            · have hv0 : v ∈ S₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
              exact ⟨(hpick v hv0).choose, Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨v, hv0⟩, Finset.mem_univ _, rfl⟩))⟩
        refine ⟨g, isFriendly_restrict_univ hsup (isFriendly_indicator_partition S₁ hS₁card), ?_⟩
        dsimp only [g]
        rw [fromEdgeSet_card_filter_eq E hEdiag
            (fun x ↦ Sym2.lift ⟨(· * ·), mul_comm⟩ (x.map fun v ↦ if v ∈ S₁ then 1 else 0) = 1)
            E_S₁ Finset.subset_union_left (fun x hxE ↦ hmemS₁ x (hEsub hxE)),
          fromEdgeSet_edgeFinset_card E hEdiag,
          Finset.card_union_of_disjoint hdisjEK, hK_card, hc1]
        omega

/-- Tightness of `prodCordialMaxEdges` for every `n : ℕ`. -/
theorem exists_isProdCordial_card_edgeSet_eq (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsProdCordial G ∧ G.edgeSet.ncard = prodCordialMaxEdges n := by
  by_cases hn1 : n ≤ 1
  · refine ⟨⊥, isProdCordial_bot, ?_⟩
    rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, prodCordialMaxEdges_def]
    split_ifs; rfl
  · by_cases hn3 : n ≤ 3
    · refine ⟨⊤, isProdCordial_completeGraph_iff.mpr (by simpa using hn3), ?_⟩
      rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
        prodCordialMaxEdges_def]
      split_ifs; rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> decide
    · obtain ⟨e, f, he, hf, hne⟩ := exists_two_distinct_edges_top (by omega : 4 ≤ n)
      obtain ⟨G, hG, hcard, _⟩ := exists_isProdCordial_maxEdges_edge_avoiding
        (by rw [Fintype.card_fin]; omega) e f he hf hne
      exact ⟨G, hG, by rwa [Fintype.card_fin] at hcard⟩

end ProdCordialExtremes

/-! ### 4. Section 3.3.2: Largest `(2,3)`-Orientable Graphs and Erratum 3 -/

section TwoThreeExtremes

/-- Maximum number of edges in a bipartite graph on `n` vertices
(`n.choose 2 - (((n + 1) / 2).choose 2 + (n / 2).choose 2)`). -/
@[expose] def bipartiteMaxEdges (n : ℕ) : ℕ :=
  n.choose 2 - (((n + 1) / 2).choose 2 + (n / 2).choose 2)

/-- Definitional unfolding of `bipartiteMaxEdges`. -/
theorem bipartiteMaxEdges_def (n : ℕ) :
    bipartiteMaxEdges n = n.choose 2 - (((n + 1) / 2).choose 2 + (n / 2).choose 2) := by rfl

/-- Product form `((n + 1) / 2) * (n / 2)` for `bipartiteMaxEdges n`. -/
theorem bipartiteMaxEdges_eq (n : ℕ) : bipartiteMaxEdges n = ((n + 1) / 2) * (n / 2) := by
  rw [bipartiteMaxEdges_def]
  have hadd := Nat.add_choose_two ((n + 1) / 2) (n / 2)
  rw [show (n + 1) / 2 + n / 2 = n by omega] at hadd
  omega

/-- Monotonicity of `bipartiteMaxEdges`. -/
theorem bipartiteMaxEdges_mono : Monotone bipartiteMaxEdges := by
  intro m n hmn
  rw [bipartiteMaxEdges_eq, bipartiteMaxEdges_eq]
  exact Nat.mul_le_mul (Nat.div_le_div_right (Nat.add_le_add_right hmn 1))
    (Nat.div_le_div_right hmn)

/-- Eq. (1) edge bound from Section 3.3.2 (`main.tex:270-271`), which omits `+1` when
`bipartiteMaxEdges n` is even (Erratum 3). -/
@[expose] def twoThreePaperBound (n : ℕ) : ℕ :=
  bipartiteMaxEdges n + (bipartiteMaxEdges n + 1) / 2

/-- Definitional unfolding of `twoThreePaperBound`. -/
theorem twoThreePaperBound_def (n : ℕ) :
    twoThreePaperBound n = bipartiteMaxEdges n + (bipartiteMaxEdges n + 1) / 2 := by rfl

/-- Exact maximum number of edges in a `(2,3)`-orientable graph on `n` vertices. -/
@[expose] def twoThreeMaxEdges (n : ℕ) : ℕ :=
  if n ≤ 5 then n.choose 2 else bipartiteMaxEdges n + bipartiteMaxEdges n / 2 + 1

/-- Definitional unfolding of `twoThreeMaxEdges`. -/
theorem twoThreeMaxEdges_def (n : ℕ) :
    twoThreeMaxEdges n =
      if n ≤ 5 then n.choose 2 else bipartiteMaxEdges n + bipartiteMaxEdges n / 2 + 1 := by rfl

private def erratum3Graph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val < (3 : ℕ) ∧ (3 : ℕ) ≤ v.val) ∨
    ((3 : ℕ) ≤ u.val ∧ v.val < (3 : ℕ)) ∨ ((3 : ℕ) ≤ u.val ∧ (3 : ℕ) ≤ v.val) ∨
    (u.val = (0 : ℕ) ∧ v.val = (1 : ℕ)) ∨ (u.val = (1 : ℕ) ∧ v.val = (0 : ℕ)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 | h4 | h5 <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelErratum3GraphAdj : DecidableRel erratum3Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma erratum3Graph_support : erratum3Graph.support = Set.univ := by
  ext i; simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]
  fin_cases i <;> first | exact ⟨3, by decide⟩ | exact ⟨0, by decide⟩

/-- Erratum 3: On `7` vertices, `twoThreePaperBound 7 = 18` whereas a `(2,3)`-orientable graph
exists with `19` edges. -/
theorem exists_isTwoThreeOrientable_fin7_gt_paperBound :
    ∃ G : SimpleGraph (Fin 7),
      IsTwoThreeOrientable G ∧ twoThreePaperBound 7 < G.edgeSet.ncard := by
  refine ⟨erratum3Graph, ?_, ?_⟩
  · rw [isTwoThreeOrientable_iff_counts]
    refine ⟨![0, 0, 0, 1, 1, 1, 1], isFriendly_restrict_univ erratum3Graph_support ?_, by decide⟩
    rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide
  · rw [← erratum3Graph.coe_edgeFinset, Set.ncard_coe_finset]; decide

/-- Any `(2,3)`-orientable graph on `V` has at most `twoThreeMaxEdges (Fintype.card V)` edges
(`edgeFinset` version). -/
theorem card_edgeFinset_le_of_isTwoThreeOrientable [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : IsTwoThreeOrientable G) :
    #G.edgeFinset ≤ twoThreeMaxEdges (Fintype.card V) := by
  classical
  rw [twoThreeMaxEdges_def]
  split_ifs with hn
  · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  · rw [isTwoThreeOrientable_iff_counts] at h
    rcases h with ⟨f, hfv, hc⟩
    dsimp only at hc
    have hsb := support_partition_bounds G f hfv
    dsimp only at hsb
    rcases hsb with ⟨_, _, _, _, _, _, hmul, _⟩
    set S₀ := G.support.toFinset.filter fun v ↦ f v = 0
    set S₁ := G.support.toFinset.filter fun v ↦ f v = 1
    set E_mono := G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)
    set E_diff := G.edgeFinset.filter fun e ↦
      !Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)
    have hpart : #E_mono + #E_diff = #G.edgeFinset := by
      have hp := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
        (p := fun e ↦ Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = true)
      have heq : E_diff = G.edgeFinset.filter
          (fun e ↦ ¬(Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = true)) := by
        ext e; simp [E_diff]
      rw [heq]; exact hp
    have hdiff_sub : ∀ e ∈ E_diff, ∀ u v : V, e = s(u, v) →
        (u ∈ S₀ ∧ v ∈ S₁) ∨ (u ∈ S₁ ∧ v ∈ S₀) := by
      intro e he u v huv
      subst huv
      rw [Finset.mem_filter] at he
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he.1
      have hu_sup : u ∈ G.support.toFinset := Set.mem_toFinset.mpr hadj.mem_support_left
      have hv_sup : v ∈ G.support.toFinset := Set.mem_toFinset.mpr hadj.mem_support_right
      have hne : f u ≠ f v := by
        have hb : (f u == f v) = false := by simpa using he.2
        intro heq; simp [heq] at hb
      rcases zmod2_eq_zero_or_one (f u) with hu0 | hu1 <;>
        rcases zmod2_eq_zero_or_one (f v) with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) hne
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hu_sup, hu0⟩, Finset.mem_filter.mpr ⟨hv_sup, hv1⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hu_sup, hu1⟩, Finset.mem_filter.mpr ⟨hv_sup, hv0⟩⟩
      · exact absurd (hu1.trans hv1.symm) hne
    have hd_bipart : #E_diff ≤ bipartiteMaxEdges (Fintype.card V) := by
      rw [bipartiteMaxEdges_eq, Nat.mul_comm ((Fintype.card V + 1) / 2)]
      exact (card_cross_subset_le S₀ S₁ E_diff hdiff_sub).trans hmul
    have hsle : #E_mono ≤ #G.edgeFinset := Finset.card_filter_le _ _
    omega

/-- Any `(2,3)`-orientable graph on `V` has at most `twoThreeMaxEdges (Fintype.card V)` edges
(`edgeSet.ncard` version). -/
theorem ncard_edgeSet_le_of_isTwoThreeOrientable [Fintype V] (G : SimpleGraph V)
    (h : IsTwoThreeOrientable G) :
    G.edgeSet.ncard ≤ twoThreeMaxEdges (Fintype.card V) := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_of_isTwoThreeOrientable G h

private lemma twoThreeMaxEdges_lt_choose_two {n : ℕ} (hn : 6 ≤ n) :
    twoThreeMaxEdges n < n.choose 2 := by
  rw [twoThreeMaxEdges_def]; split_ifs; · omega
  rw [bipartiteMaxEdges_eq]
  set p := (n + 1) / 2
  set q := n / 2
  have h2p := two_mul_choose_two p
  have h2q := two_mul_choose_two q
  have htotal : n.choose 2 = p.choose 2 + q.choose 2 + p * q := by
    rw [← (by omega : p + q = n), Nat.add_choose_two]
  have hgap : p * q + 3 ≤ p * (p - 1) + q * (q - 1) := by
    have hq3 : 3 ≤ q := by change 3 ≤ n / 2; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq3
    have hsub1 : 3 + t - 1 = t + 2 := by omega
    rcases (by omega : p = q ∨ p = q + 1) with hpq | hpq
    · rw [hpq, ht, hsub1]; nlinarith
    · rw [hpq, ht, hsub1]
      have hsub2 : 3 + t + 1 - 1 = 3 + t := by omega
      rw [hsub2]; nlinarith
  have h2tot : 2 * n.choose 2 = p * (p - 1) + q * (q - 1) + 2 * (p * q) := by
    linarith [htotal, h2p, h2q]
  have hdiv2 : 2 * (p * q / 2) ≤ p * q := Nat.mul_div_le (p * q) 2
  linarith

/-- Section 3.3.2: The complete graph on `V` is `(2,3)`-orientable iff `Fintype.card V ≤ 5`. -/
theorem isTwoThreeOrientable_completeGraph_iff [Fintype V] :
    IsTwoThreeOrientable (⊤ : SimpleGraph V) ↔ Fintype.card V ≤ 5 := by
  classical
  constructor
  · intro h
    by_contra hn
    have hle := card_edgeFinset_le_of_isTwoThreeOrientable (⊤ : SimpleGraph V) h
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hle
    exact absurd hle (not_le_of_gt (twoThreeMaxEdges_lt_choose_two (by omega)))
  · intro hn
    rcases (by omega : Fintype.card V ≤ 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
        Fintype.card V = 4 ∨ Fintype.card V = 5) with h1 | h2 | h3 | h4 | h5
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      rw [Subsingleton.elim (⊤ : SimpleGraph V) ⊥]; exact isTwoThreeOrientable_bot
    · let φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h2]))
      refine (iso_isTwoThreeOrientable_iff φ).mp
        ((isTwoThreeOrientable_iff_counts _).mpr ⟨![0, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)
    · let φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h3]))
      refine (iso_isTwoThreeOrientable_iff φ).mp
        ((isTwoThreeOrientable_iff_counts _).mpr ⟨![0, 0, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 0, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)
    · let φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h4]))
      refine (iso_isTwoThreeOrientable_iff φ).mp
        ((isTwoThreeOrientable_iff_counts _).mpr ⟨![0, 0, 1, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 0, 1, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)
    · let φ : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph V) := by
        simpa [SimpleGraph.completeGraph_eq_top] using
          SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq (by simp [h5]))
      refine (iso_isTwoThreeOrientable_iff φ).mp
        ((isTwoThreeOrientable_iff_counts _).mpr ⟨![0, 0, 0, 1, 1], ?_, by decide⟩)
      exact isFriendly_fin_support_top (by decide) ![0, 0, 0, 1, 1] (by
        rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]; decide)

/-- Edge-avoiding extremal `(2,3)`-orientable witness for `6 ≤ Fintype.card V`: for any two
distinct edges `e ≠ f` of `⊤`, there exists a `(2,3)`-orientable graph on `V` with
`twoThreeMaxEdges (Fintype.card V)` edges containing `e` and avoiding `f`. -/
theorem exists_isTwoThreeOrientable_maxEdges_edge_avoiding [Fintype V] (hn : 6 ≤ Fintype.card V)
    (e f : Sym2 V) (he : e ∈ (⊤ : SimpleGraph V).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph V).edgeSet) (hne : e ≠ f) :
    ∃ G : SimpleGraph V,
      IsTwoThreeOrientable G ∧
      G.edgeSet.ncard = twoThreeMaxEdges (Fintype.card V) ∧
      e ∈ G.edgeSet ∧ f ∉ G.edgeSet := by
  classical
  induction f using Sym2.inductionOn with
  | _ c d =>
    have hcd : c ≠ d := hf
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ ({c, d} : Finset V)),
        Finset.card_univ, Finset.card_pair hcd]; omega : 0 < #(Finset.univ \ ({c, d} : Finset V)))
    have hwcd : w ∉ ({c, d} : Finset V) := (Finset.mem_sdiff.mp hw).2
    have hcd_card : #({c, d} : Finset V) = 2 := Finset.card_pair hcd
    obtain ⟨S₁, hS₁card, hreq, _⟩ := exists_balanced_subset_avoiding {c, d} w hwcd
      (by rw [hcd_card]; omega) (by omega)
    have hcS₁ : c ∈ S₁ := hreq (by simp)
    have hdS₁ : d ∈ S₁ := hreq (by simp)
    let S₀ := Finset.univ \ S₁
    have hS₀card : #S₀ = Fintype.card V / 2 := card_sdiff_balanced S₁ hS₁card
    have hpe := partition_edge_sets S₁
    dsimp only at hpe
    rcases hpe with ⟨hS₁sub, hS₀sub, _, _, _, hcmono, hccross, _, _, hmemMono⟩
    let g : V → ZMod 2 := fun v ↦ if v ∈ S₁ then 1 else 0
    let E_top := (⊤ : SimpleGraph V).edgeFinset
    let E_mono := topInducedEdges S₁ ∪ topInducedEdges S₀
    let E_cross := E_top \ E_mono
    have hf_top : s(c, d) ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr hcd
    have he_top : e ∈ E_top := (⊤ : SimpleGraph V).mem_edgeFinset.mpr he
    have hf_mono : s(c, d) ∈ E_mono := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨s(⟨c, hcS₁⟩, ⟨d, hdS₁⟩),
        (⊤ : SimpleGraph S₁).mem_edgeFinset.mpr fun h ↦ hcd (congrArg Subtype.val h), rfl⟩)
    have hB_eq : #E_cross = bipartiteMaxEdges (Fintype.card V) := by
      rw [hccross, hS₁card, hS₀card, bipartiteMaxEdges_eq]
    have hlt := twoThreeMaxEdges_lt_choose_two hn
    rw [twoThreeMaxEdges_def] at hlt
    split_ifs at hlt with h1
    · omega
    have hmono_need : bipartiteMaxEdges (Fintype.card V) / 2 + 1 ≤ #(E_mono.erase s(c, d)) := by
      rw [Finset.card_erase_of_mem hf_mono, hcmono, hS₁card, hS₀card]
      have htotal : (Fintype.card V).choose 2 =
          ((Fintype.card V + 1) / 2).choose 2 + (Fintype.card V / 2).choose 2 +
            bipartiteMaxEdges (Fintype.card V) := by
        rw [bipartiteMaxEdges_eq, ← Nat.add_choose_two,
          show (Fintype.card V + 1) / 2 + Fintype.card V / 2 = Fintype.card V by omega]
      omega
    obtain ⟨K_mono, hK_sub, hK_card, heK⟩ :
        ∃ K_mono ⊆ E_mono.erase s(c, d),
          #K_mono = bipartiteMaxEdges (Fintype.card V) / 2 + 1 ∧ (e ∈ E_mono → e ∈ K_mono) := by
      by_cases hem : e ∈ E_mono
      · have he_er : e ∈ E_mono.erase s(c, d) := Finset.mem_erase.mpr ⟨hne, hem⟩
        obtain ⟨K₀, hK₀sub, hK₀card⟩ := Finset.exists_subset_card_eq
          (by rw [Finset.card_erase_of_mem he_er]; omega :
            bipartiteMaxEdges (Fintype.card V) / 2 ≤ #((E_mono.erase s(c, d)).erase e))
        refine ⟨insert e K₀,
          Finset.insert_subset_iff.mpr ⟨he_er, hK₀sub.trans (Finset.erase_subset _ _)⟩,
          ?_, fun _ ↦ Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem
          (fun h ↦ (Finset.mem_erase.mp (hK₀sub h)).1 rfl), hK₀card]
      · obtain ⟨K_mono, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hmono_need
        exact ⟨K_mono, hKsub, hKcard, fun h ↦ absurd h hem⟩
    let E := E_cross ∪ K_mono
    have hEsub : E ⊆ E_top := Finset.union_subset Finset.sdiff_subset
      (hK_sub.trans ((Finset.erase_subset _ _).trans (Finset.union_subset hS₁sub hS₀sub)))
    have hEdiag : ∀ x ∈ E, ¬x.IsDiag := fun x hx ↦
      (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet
        ((⊤ : SimpleGraph V).mem_edgeFinset.mp (hEsub hx))
    have hdisjEK : Disjoint E_cross K_mono := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_of_mem_erase (hK_sub hx2))
    have hEcard : #E = twoThreeMaxEdges (Fintype.card V) := by
      rw [Finset.card_union_of_disjoint hdisjEK, hB_eq, hK_card, twoThreeMaxEdges_def]
      split_ifs
      omega
    refine fromEdgeSet_exists_witness E hEdiag hEcard e s(c, d) ?_ ?_ ?_
    · rw [Finset.mem_union]
      by_cases hem : e ∈ E_mono
      · exact Or.inr (heK hem)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨he_top, hem⟩)
    · rw [Finset.mem_union]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp h).2 hf_mono
      · exact (Finset.mem_erase.mp (hK_sub h)).1 rfl
    · rw [isTwoThreeOrientable_iff_counts]
      have hsup : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).support = Set.univ :=
        fromEdgeSet_support_univ E hEdiag fun v ↦ by
          by_cases hv : v ∈ S₁
          · obtain ⟨u, hu0⟩ := Finset.card_pos.mp (by omega : 0 < #S₀)
            have hu1 : u ∉ S₁ := (Finset.mem_sdiff.mp hu0).2
            have hne_vu : v ≠ u := fun h ↦ hu1 (h ▸ hv)
            refine ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_vu, ?_⟩)⟩
            rw [hmemMono _ ((⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_vu)]
            simp [hv, hu1]
          · have hne_vc : v ≠ c := fun h ↦ hv (h ▸ hcS₁)
            refine ⟨c, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_vc, ?_⟩)⟩
            rw [hmemMono _ ((⊤ : SimpleGraph V).mem_edgeFinset.mpr hne_vc)]
            simp [hv, hcS₁]
      refine ⟨g, isFriendly_restrict_univ hsup (isFriendly_indicator_partition S₁ hS₁card), ?_⟩
      dsimp only [g]
      rw [fromEdgeSet_card_filter_eq E hEdiag
          (fun x ↦ Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩
            (x.map fun v ↦ if v ∈ S₁ then 1 else 0) = true)
          K_mono Finset.subset_union_right (fun x hxE ↦ by
            constructor
            · intro hxK
              have hxM : x ∈ E_mono := Finset.mem_of_mem_erase (hK_sub hxK)
              exact (hmemMono x ((Finset.union_subset hS₁sub hS₀sub) hxM)).mp hxM
            · intro hxP
              have hxM : x ∈ E_mono := (hmemMono x (hEsub hxE)).mpr hxP
              rcases Finset.mem_union.mp hxE with hxC | hxK
              · exact absurd hxM (Finset.mem_sdiff.mp hxC).2
              · exact hxK),
        fromEdgeSet_edgeFinset_card E hEdiag,
        Finset.card_union_of_disjoint hdisjEK, hK_card, hB_eq]
      omega

/-- Tightness of `twoThreeMaxEdges` for every `n : ℕ`. -/
theorem exists_isTwoThreeOrientable_card_edgeSet_eq (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      IsTwoThreeOrientable G ∧ G.edgeSet.ncard = twoThreeMaxEdges n := by
  by_cases hn : n ≤ 5
  · refine ⟨⊤, isTwoThreeOrientable_completeGraph_iff.mpr (by simpa using hn), ?_⟩
    rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      twoThreeMaxEdges_def]
    split_ifs; rfl
  · obtain ⟨e, f, he, hf, hne⟩ := exists_two_distinct_edges_top (by omega : 4 ≤ n)
    obtain ⟨G, hG, hcard, _⟩ := exists_isTwoThreeOrientable_maxEdges_edge_avoiding
      (by rw [Fintype.card_fin]; omega) e f he hf hne
    exact ⟨G, hG, by rwa [Fintype.card_fin] at hcard⟩

end TwoThreeExtremes

end Papers.arxiv_2408_13853
