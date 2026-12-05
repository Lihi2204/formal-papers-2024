module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.EdgeTripleCounts

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Five-Vertex Edge Triples (Proposition 4, Part 2)

This module completes Proposition 4 of Reimbay Reimbayev, *"The Lower Bound for Number of Hexagons
in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`),
computing the exact number $e_5$ of 3-edge subsets spanning $5$ vertices under standard Lean
axioms.

## Main declarations

- `IsUniqueTriangleQuad.eight_mul_card_edgeTriplesOnFive_real`: exact polynomial formula
  $8 e_5 = n k (k - 2)(k^3 + k^2 - 8 k + 2)$.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 4 (`e_5`, lines 217 and 228--236):
    `IsUniqueTriangleQuad.eight_mul_card_edgeTriplesOnFive_real`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

section Proposition4Part2

variable {V : Type*}

private def degInFiveTriple [DecidableEq V] (T : Finset (Sym2 V)) (x : V) : ℕ :=
  (T.filter fun e ↦ x ∈ e).card

private lemma sum_degInFiveTriple_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset (Sym2 V)} (hT_sub : T ⊆ G.edgeFinset) :
    ∑ x ∈ T.biUnion Sym2.toFinset, degInFiveTriple T x = 2 * T.card := by
  simp only [degInFiveTriple, Finset.card_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ T, (∑ x ∈ T.biUnion Sym2.toFinset, if x ∈ e then 1 else 0) = 2 := by
    intro e heT
    have heE := hT_sub heT
    induction e using Sym2.ind with | _ a b =>
    rw [G.mem_edgeFinset, G.mem_edgeSet] at heE
    have ha : a ∈ T.biUnion Sym2.toFinset :=
      Finset.mem_biUnion.mpr ⟨s(a, b), heT, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hb : b ∈ T.biUnion Sym2.toFinset :=
      Finset.mem_biUnion.mpr ⟨s(a, b), heT, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)⟩
    have hsplit : (∑ x ∈ T.biUnion Sym2.toFinset, if x ∈ s(a, b) then 1 else 0) =
        ∑ x ∈ ({a, b} : Finset V), if x ∈ s(a, b) then 1 else 0 := by
      refine (Finset.sum_subset (fun x hx ↦ ?_) (fun x _ hx_not ↦ ?_)).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
        simp [Sym2.mem_iff, hx_not.1, hx_not.2]
    rw [hsplit, Finset.sum_pair heE.ne]
    simp [Sym2.mem_iff]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Any 3-edge subset spanning 5 vertices decomposes uniquely into two edges sharing a degree-2
center `v` and a third edge disjoint from those two edges. -/
private lemma exists_unique_wedge_disjoint_of_card_five [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hT_sub : T ⊆ G.edgeFinset) (hT_card : T.card = 3)
    (hsupp5 : (T.biUnion Sym2.toFinset).card = 5) :
    ∃ (v : V) (P : Finset V) (e₃ : Sym2 V),
      P ∈ (G.neighborFinset v).powersetCard 2 ∧
      e₃ ∈ G.edgeFinset ∧ v ∉ e₃ ∧ (∀ x ∈ P, x ∉ e₃) ∧
      T = insert e₃ (P.image fun u ↦ s(v, u)) := by
  let S := T.biUnion Sym2.toFinset
  have h1_le : ∀ x ∈ S, 1 ≤ degInFiveTriple T x := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, heT, hxe⟩ := hx
    rw [Sym2.mem_toFinset] at hxe
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, hxe⟩⟩
  have hsum_excess : ∑ x ∈ S, (degInFiveTriple T x - 1) = 1 := by
    have h1 : ∀ x ∈ S, (degInFiveTriple T x - 1) + 1 = degInFiveTriple T x := fun x hx ↦
      Nat.sub_add_cancel (h1_le x hx)
    have h2 : (∑ x ∈ S, (degInFiveTriple T x - 1)) + S.card = ∑ x ∈ S, degInFiveTriple T x := by
      have hcard_sum : S.card = ∑ _x ∈ S, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [sum_degInFiveTriple_eq hT_sub, hT_card, hsupp5] at h2
    omega
  have hex_pos : ∃ v ∈ S, degInFiveTriple T v - 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x ∈ S, (degInFiveTriple T x - 1) = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨v, hvS, hv_pos⟩ := hex_pos
  have hv_split := Finset.add_sum_erase S (fun x ↦ degInFiveTriple T x - 1) hvS
  rw [hsum_excess] at hv_split
  have hv_deg : degInFiveTriple T v - 1 = 1 := by omega
  have herase_zero : ∑ x ∈ S.erase v, (degInFiveTriple T x - 1) = 0 := by omega
  have hrest_deg : ∀ x ∈ S, x ≠ v → degInFiveTriple T x - 1 = 0 := by
    intro x hxS hxv
    have hle := Finset.single_le_sum (f := fun y ↦ degInFiveTriple T y - 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hxv, hxS⟩)
    omega
  have hv2 : degInFiveTriple T v = 2 := by
    have := h1_le v hvS; omega
  obtain ⟨e₁, e₂, he12, hfilt_v⟩ := Finset.card_eq_two.mp hv2
  have he₁_mem : e₁ ∈ T.filter fun e ↦ v ∈ e := hfilt_v ▸ by simp
  have he₂_mem : e₂ ∈ T.filter fun e ↦ v ∈ e := hfilt_v ▸ by simp
  have he₁T : e₁ ∈ T := (Finset.mem_filter.mp he₁_mem).1
  have hv_e₁ : v ∈ e₁ := (Finset.mem_filter.mp he₁_mem).2
  have he₂T : e₂ ∈ T := (Finset.mem_filter.mp he₂_mem).1
  have hv_e₂ : v ∈ e₂ := (Finset.mem_filter.mp he₂_mem).2
  obtain ⟨a, ha_eq⟩ : ∃ a, e₁ = s(v, a) := by
    induction e₁ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at hv_e₁
    rcases hv_e₁ with hx | hy
    · rw [hx]; exact ⟨y, rfl⟩
    · rw [hy]; exact ⟨x, Sym2.eq_swap⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, e₂ = s(v, b) := by
    induction e₂ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at hv_e₂
    rcases hv_e₂ with hx | hy
    · rw [hx]; exact ⟨y, rfl⟩
    · rw [hy]; exact ⟨x, Sym2.eq_swap⟩
  subst ha_eq; subst hb_eq
  have hab_ne : a ≠ b := fun h ↦ he12 (congrArg (fun x ↦ s(v, x)) h)
  have hva : G.Adj v a := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hT_sub he₁T))
  have hvb : G.Adj v b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hT_sub he₂T))
  have hsub12 : ({s(v, a), s(v, b)} : Finset (Sym2 V)) ⊆ T := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hc12 : ({s(v, a), s(v, b)} : Finset (Sym2 V)).card = 2 := Finset.card_pair he12
  have hsdiff_card : (T \ {s(v, a), s(v, b)}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub12, hT_card, hc12]
  obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have he₃_mem : e₃ ∈ T \ {s(v, a), s(v, b)} := he₃_eq ▸ Finset.mem_singleton_self e₃
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he₃_mem
  obtain ⟨he₃T, he₃_ne1, he₃_ne2⟩ := he₃_mem
  have hv_not_e₃ : v ∉ e₃ := by
    intro hv3
    have hmem3 : e₃ ∈ T.filter fun e ↦ v ∈ e := Finset.mem_filter.mpr ⟨he₃T, hv3⟩
    rw [hfilt_v, Finset.mem_insert, Finset.mem_singleton] at hmem3
    rcases hmem3 with rfl | rfl
    · exact he₃_ne1 rfl
    · exact he₃_ne2 rfl
  have haS : a ∈ S :=
    Finset.mem_biUnion.mpr ⟨s(v, a), he₁T, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v a)⟩
  have hbS : b ∈ S :=
    Finset.mem_biUnion.mpr ⟨s(v, b), he₂T, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v b)⟩
  have ha_deg1 : degInFiveTriple T a = 1 := by
    have h0 := hrest_deg a haS hva.ne.symm
    have h1 := h1_le a haS
    omega
  have hb_deg1 : degInFiveTriple T b = 1 := by
    have h0 := hrest_deg b hbS hvb.ne.symm
    have h1 := h1_le b hbS
    omega
  have ha_not_e₃ : a ∉ e₃ := by
    intro ha3
    have hsub_a : ({s(v, a), e₃} : Finset (Sym2 V)) ⊆ T.filter fun e ↦ a ∈ e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₁T, Sym2.mem_mk_right v a⟩
      · exact Finset.mem_filter.mpr ⟨he₃T, ha3⟩
    have hle := Finset.card_le_card hsub_a
    rw [Finset.card_pair (Ne.symm he₃_ne1)] at hle
    change 2 ≤ degInFiveTriple T a at hle
    omega
  have hb_not_e₃ : b ∉ e₃ := by
    intro hb3
    have hsub_b : ({s(v, b), e₃} : Finset (Sym2 V)) ⊆ T.filter fun e ↦ b ∈ e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he₂T, Sym2.mem_mk_right v b⟩
      · exact Finset.mem_filter.mpr ⟨he₃T, hb3⟩
    have hle := Finset.card_le_card hsub_b
    rw [Finset.card_pair (Ne.symm he₃_ne2)] at hle
    change 2 ≤ degInFiveTriple T b at hle
    omega
  refine ⟨v, {a, b}, e₃, ?_, hT_sub he₃T, hv_not_e₃, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, Finset.card_pair hab_ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · have hT_eq : insert e₃ ({s(v, a), s(v, b)} : Finset (Sym2 V)) = T := by
      refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [he₃_ne1, he₃_ne2]), hc12, hT_card]
    rw [← hT_eq]; ext e; simp

/-- Counting edges of a `k`-regular graph disjoint from `{v, a, b}` where `v ~ a` and `v ~ b`:
`3 * k - 3` edges touch `{v, a, b}` if `a ~ b`, and `3 * k - 2` if `¬ a ~ b`. -/
private lemma card_edges_disjoint_wedge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk2 : 2 ≤ k) {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab_ne : a ≠ b) :
    (G.edgeFinset.filter fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e).card =
      if G.Adj a b then G.edgeFinset.card - (3 * k - 3)
      else G.edgeFinset.card - (3 * k - 2) := by
  set Disj := G.edgeFinset.filter fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e
  let Inc := G.edgeFinset.filter fun e ↦ v ∈ e ∨ a ∈ e ∨ b ∈ e
  have hsum_all : Disj.card + Inc.card = G.edgeFinset.card := by
    have hunion : Disj ∪ Inc = G.edgeFinset := by
      ext e; simp only [Disj, Inc, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Disj Inc := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Disj, Inc, Finset.mem_filter] at h1 h2; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let Iv := G.edgeFinset.filter fun e ↦ v ∈ e
  let Ia := G.edgeFinset.filter fun e ↦ a ∈ e ∧ v ∉ e
  let Ib := G.edgeFinset.filter fun e ↦ b ∈ e ∧ v ∉ e ∧ a ∉ e
  have hInc_part : Inc.card = Iv.card + Ia.card + Ib.card := by
    have hunion : Iv ∪ Ia ∪ Ib = Inc := by
      ext e; simp only [Iv, Ia, Ib, Inc, Finset.mem_union, Finset.mem_filter]; tauto
    have hd1 : Disjoint Iv Ia := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Iv, Ia, Finset.mem_filter] at h1 h2; tauto
    have hd2 : Disjoint (Iv ∪ Ia) Ib := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Iv, Ia, Ib, Finset.mem_union, Finset.mem_filter] at h1 h2; tauto
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hIv : Iv.card = k := by
    rw [← hreg v, ← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun (u : V) _ ↦ s(v, u)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Iv, Finset.mem_filter, G.mem_edgeFinset, G.mem_edgeSet]
      exact ⟨(G.mem_neighborFinset v u).mp hu, Sym2.mem_mk_left v u⟩
    · intro u₁ _ u₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      simp only [Iv, Finset.mem_filter, G.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
      rw [G.mem_edgeSet] at he
      rcases Sym2.mem_iff.mp he.2 with hx | hy
      · rw [← hx] at he ⊢
        exact ⟨y, (G.mem_neighborFinset v y).mpr he.1, rfl⟩
      · rw [← hy] at he ⊢
        exact ⟨x, (G.mem_neighborFinset v x).mpr he.1.symm, Sym2.eq_swap⟩
  have hIa : Ia.card = k - 1 := by
    have hsub : ({v} : Finset V) ⊆ G.neighborFinset a :=
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset a v).mpr hva.symm)
    have hc : (G.neighborFinset a \ {v}).card = k - 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton,
        G.card_neighborFinset_eq_degree, hreg a]
    rw [← hc]
    refine (Finset.card_bij (fun (u : V) _ ↦ s(a, u)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hu
      simp only [Ia, Finset.mem_filter, G.mem_edgeFinset, G.mem_edgeSet]
      refine ⟨hu.1, Sym2.mem_mk_left a u, fun hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with h1 | h2
      · exact hva.ne h1
      · exact hu.2 h2.symm
    · intro u₁ _ u₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      simp only [Ia, Finset.mem_filter, G.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
      rw [G.mem_edgeSet] at he
      rcases Sym2.mem_iff.mp he.2.1 with hx | hy
      · rw [← hx] at he ⊢
        refine ⟨y, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a y).mpr he.1, ?_⟩, rfl⟩
        exact Finset.notMem_singleton.mpr fun hyv ↦
          he.2.2 (Sym2.mem_iff.mpr (Or.inr hyv.symm))
      · rw [← hy] at he ⊢
        refine ⟨x, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a x).mpr he.1.symm, ?_⟩,
          Sym2.eq_swap⟩
        exact Finset.notMem_singleton.mpr fun hxv ↦
          he.2.2 (Sym2.mem_iff.mpr (Or.inl hxv.symm))
  have hIb_bij : Ib.card = (G.neighborFinset b \ {v, a}).card := by
    refine (Finset.card_bij (fun (u : V) _ ↦ s(b, u)) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hu
      simp only [Ib, Finset.mem_filter, G.mem_edgeFinset, G.mem_edgeSet]
      refine ⟨hu.1, Sym2.mem_mk_left b u, fun hv ↦ ?_, fun ha ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hv with h1 | h2
        · exact hvb.ne h1
        · exact hu.2.1 h2.symm
      · rcases Sym2.mem_iff.mp ha with h1 | h2
        · exact hab_ne h1
        · exact hu.2.2 h2.symm
    · intro u₁ _ u₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      simp only [Ib, Finset.mem_filter, G.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
      rw [G.mem_edgeSet] at he
      rcases Sym2.mem_iff.mp he.2.1 with hx | hy
      · rw [← hx] at he ⊢
        refine ⟨y, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b y).mpr he.1, ?_⟩, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hyv ↦ he.2.2.1 (Sym2.mem_iff.mpr (Or.inr hyv.symm)),
          fun hya ↦ he.2.2.2 (Sym2.mem_iff.mpr (Or.inr hya.symm))⟩
      · rw [← hy] at he ⊢
        refine ⟨x, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b x).mpr he.1.symm, ?_⟩,
          Sym2.eq_swap⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hxv ↦ he.2.2.1 (Sym2.mem_iff.mpr (Or.inl hxv.symm)),
          fun hxa ↦ he.2.2.2 (Sym2.mem_iff.mpr (Or.inl hxa.symm))⟩
  split_ifs with hab
  · have hsub : ({v, a} : Finset V) ⊆ G.neighborFinset b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxv | hxa
      · rw [hxv]; exact (G.mem_neighborFinset b v).mpr hvb.symm
      · rw [hxa]; exact (G.mem_neighborFinset b a).mpr hab.symm
    have hIb : Ib.card = k - 2 := by
      rw [hIb_bij, Finset.card_sdiff_of_subset hsub, Finset.card_pair hva.ne,
        G.card_neighborFinset_eq_degree, hreg b]
    omega
  · have hsdiff : G.neighborFinset b \ {v, a} = G.neighborFinset b \ {v} := by
      ext x; simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hxa ↦ hab (hxa ▸ h1.symm)⟩⟩
    have hsub : ({v} : Finset V) ⊆ G.neighborFinset b :=
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset b v).mpr hvb.symm)
    have hIb : Ib.card = k - 1 := by
      rw [hIb_bij, hsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_singleton,
        G.card_neighborFinset_eq_degree, hreg b]
    omega

private lemma two_mul_choose_two' (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, Nat.mul_add]
      change 2 * (m + 1) + 2 * Nat.choose (m + 1) 2 = (m + 2) * (m + 1)
      rw [ih]
      change 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1)
      ring

/-- For any nonempty finite `k`-regular graph `G` satisfying `IsUniqueTriangleQuad`, eight times
the number of 3-edge subsets spanning `5` vertices equals
`n * k * (k - 2) * (k ^ 3 + k ^ 2 - 8 * k + 2)`. -/
theorem IsUniqueTriangleQuad.eight_mul_card_edgeTriplesOnFive_real [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    8 * ((edgeTriplesOnFive G).card : ℝ) =
      (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
        ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 8 * (k : ℝ) + 2) := by
  classical
  have h2n : 2 * Fintype.card V = k ^ 2 + 2 := hG.two_mul_card_eq_sq_add_two hreg
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hc1 : Fintype.card V = 1 := by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have := Fintype.card_pos (α := V); omega
    rw [hc1] at h2n
    have hk0 : k = 0 := by nlinarith
    have he0 : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp [Subsingleton.elim a b]
    simp [edgeTriplesOnFive_def, he0, hk0]
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  have hedges2 : 2 * G.edgeFinset.card = Fintype.card V * k := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * k := by simp [hreg.degree_eq]
    linarith
  let DisjE (v : V) (P : Finset V) : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ v ∉ e ∧ ∀ x ∈ P, x ∉ e
  let Wedges := Finset.univ.biUnion fun v : V ↦
    ((G.neighborFinset v).powersetCard 2).biUnion fun P ↦
      (DisjE v P).image fun e₃ ↦ (v, P, e₃)
  have hbij : (edgeTriplesOnFive G).card = Wedges.card := by
    refine (Finset.card_bij
      (fun (x : V × Finset V × Sym2 V) _ ↦ insert x.2.2 (x.2.1.image fun u ↦ s(x.1, u)))
      ?_ ?_ ?_).symm
    · intro ⟨v₀, P₀, e₃₀⟩ hx
      simp only [Wedges, DisjE, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hx
      obtain ⟨v, P, ⟨hP_sub, hP_card⟩, e₃, ⟨he₃E, hv_not, hP_not⟩, rfl, rfl, rfl⟩ := hx
      obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hP_card
      have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hP_sub (by simp))
      have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (hP_sub (by simp))
      have himg : (({a, b} : Finset V).image fun u ↦ s(v, u)) = {s(v, a), s(v, b)} := by
        ext e; simp
      rw [himg]
      have ha_not : a ∉ e₃ := hP_not a (by simp)
      have hb_not : b ∉ e₃ := hP_not b (by simp)
      have he12 : s(v, a) ≠ s(v, b) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, hab⟩ | ⟨hvb_eq, _⟩
        · exact hab_ne hab
        · exact hvb.ne hvb_eq
      have he3_not : e₃ ∉ ({s(v, a), s(v, b)} : Finset (Sym2 V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hv_not (Sym2.mem_mk_left v a)
        · exact hv_not (Sym2.mem_mk_left v b)
      have hcard3 : (insert e₃ ({s(v, a), s(v, b)} : Finset (Sym2 V))).card = 3 := by
        rw [Finset.card_insert_of_notMem he3_not, Finset.card_pair he12]
      have he₃E' := he₃E
      induction e₃ using Sym2.ind with | _ x y =>
      rw [G.mem_edgeFinset, G.mem_edgeSet] at he₃E'
      simp only [Sym2.mem_iff, not_or] at hv_not ha_not hb_not
      have hsupp :
          (insert s(x, y) ({s(v, a), s(v, b)} : Finset (Sym2 V))).biUnion Sym2.toFinset =
            {v, a, b, x, y} := by
        ext z; simp [Sym2.mem_toFinset, Sym2.mem_iff]; tauto
      have hsupp5 : ({v, a, b, x, y} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hva.ne, hvb.ne, hv_not.1, hv_not.2]),
          Finset.card_insert_of_notMem (by simp [hab_ne, ha_not.1, ha_not.2]),
          Finset.card_insert_of_notMem (by simp [hb_not.1, hb_not.2]),
          Finset.card_pair he₃E'.ne]
      simp only [edgeTriplesOnFive_def, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e he ↦ ?_, hcard3⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact he₃E
        · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hva)
        · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvb)
      · rw [hsupp, hsupp5]
    · intro ⟨v₁', P₁', e₃₁'⟩ hx₁ ⟨v₂', P₂', e₃₂'⟩ hx₂ hEq
      simp only [Wedges, DisjE, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hx₁ hx₂
      obtain ⟨v₁, P₁, ⟨hP₁, hP₁c⟩, e₃₁, ⟨he₃₁E, hv₁_not, hP₁_not⟩, rfl, rfl, rfl⟩ := hx₁
      obtain ⟨v₂, P₂, ⟨hP₂, hP₂c⟩, e₃₂, ⟨he₃₂E, hv₂_not, hP₂_not⟩, rfl, rfl, rfl⟩ := hx₂
      dsimp only at hEq
      let T₁ := insert e₃₁ (P₁.image fun u ↦ s(v₁, u))
      change T₁ = insert e₃₂ (P₂.image fun u ↦ s(v₂, u)) at hEq
      have hdeg_v1 : ∀ z : V, degInFiveTriple T₁ z = 2 ↔ z = v₁ := by
        intro z
        by_cases hzv : z = v₁
        · rw [hzv]; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
          have hfilt : T₁.filter (fun e ↦ v₁ ∈ e) = P₁.image fun u ↦ s(v₁, u) := by
            ext e; simp only [T₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨(rfl | ⟨u, hu, rfl⟩), hv_in⟩
              · exact absurd hv_in hv₁_not
              · exact ⟨u, hu, rfl⟩
            · rintro ⟨u, hu, rfl⟩
              exact ⟨Or.inr ⟨u, hu, rfl⟩, Sym2.mem_mk_left v₁ u⟩
          have hinj : Set.InjOn (fun u ↦ s(v₁, u)) (P₁ : Set V) := by
            intro u₁ _ u₂ _ h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact h2
            · exact h2.trans h1
          change (T₁.filter fun e ↦ v₁ ∈ e).card = 2
          rw [hfilt, Finset.card_image_of_injOn hinj, hP₁c]
        · refine ⟨fun hd2 ↦ ?_, fun h ↦ absurd h hzv⟩
          have hle1 : (T₁.filter fun e ↦ z ∈ e).card ≤ 1 := by
            by_cases hzP : z ∈ P₁
            · have hsub1 : T₁.filter (fun e ↦ z ∈ e) ⊆ {s(v₁, z)} := by
                intro e he; simp only [T₁, Finset.mem_filter, Finset.mem_insert,
                  Finset.mem_image, Finset.mem_singleton] at he ⊢
                rcases he.1 with rfl | ⟨u, _, rfl⟩
                · exact absurd he.2 (hP₁_not z hzP)
                · rcases Sym2.mem_iff.mp he.2 with rfl | rfl
                  · exact absurd rfl hzv
                  · rfl
              exact (Finset.card_le_card hsub1).trans (by simp)
            · have hsub1 : T₁.filter (fun e ↦ z ∈ e) ⊆ {e₃₁} := by
                intro e he; simp only [T₁, Finset.mem_filter, Finset.mem_insert,
                  Finset.mem_image, Finset.mem_singleton] at he ⊢
                rcases he.1 with rfl | ⟨u, hu, rfl⟩
                · rfl
                · rcases Sym2.mem_iff.mp he.2 with rfl | rfl
                  · exact absurd rfl hzv
                  · exact absurd hu hzP
              exact (Finset.card_le_card hsub1).trans (by simp)
          change (T₁.filter fun e ↦ z ∈ e).card = 2 at hd2
          omega
      have hv_eq : v₂ = v₁ := by
        have hv2_2 : degInFiveTriple T₁ v₂ = 2 := by
          rw [hEq]
          have hfilt : (insert e₃₂ (P₂.image fun u ↦ s(v₂, u))).filter (fun e ↦ v₂ ∈ e) =
              P₂.image fun u ↦ s(v₂, u) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨(rfl | ⟨u, hu, rfl⟩), hv_in⟩
              · exact absurd hv_in hv₂_not
              · exact ⟨u, hu, rfl⟩
            · rintro ⟨u, hu, rfl⟩
              exact ⟨Or.inr ⟨u, hu, rfl⟩, Sym2.mem_mk_left v₂ u⟩
          have hinj : Set.InjOn (fun u ↦ s(v₂, u)) (P₂ : Set V) := by
            intro u₁ _ u₂ _ h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact h2
            · exact h2.trans h1
          change ((insert e₃₂ (P₂.image fun u ↦ s(v₂, u))).filter fun e ↦ v₂ ∈ e).card = 2
          rw [hfilt, Finset.card_image_of_injOn hinj, hP₂c]
        exact (hdeg_v1 v₂).mp hv2_2
      rw [hv_eq] at hEq hv₂_not ⊢
      have he₃_eq : e₃₂ = e₃₁ := by
        have hmem : e₃₂ ∈ T₁ := by
          rw [hEq]; exact Finset.mem_insert_self _ _
        simp only [T₁, Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with rfl | ⟨u, _, rfl⟩
        · rfl
        · exact absurd (Sym2.mem_mk_left v₁ u) hv₂_not
      rw [he₃_eq] at hEq ⊢
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext u
      constructor
      · intro hu
        have hmem : s(v₁, u) ∈ insert e₃₁ (P₂.image fun w ↦ s(v₁, w)) := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        simp only [Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with h | ⟨w, hw, hsw⟩
        · exact absurd (h ▸ Sym2.mem_mk_left v₁ u) hv₁_not
        · rcases Sym2.eq_iff.mp hsw with ⟨_, hwu⟩ | ⟨hvu, hwv⟩
          · exact hwu ▸ hw
          · exact (hwv.trans hvu) ▸ hw
      · intro hu
        have hmem : s(v₁, u) ∈ T₁ := by
          rw [hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        simp only [T₁, Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with h | ⟨w, hw, hsw⟩
        · exact absurd (h ▸ Sym2.mem_mk_left v₁ u) hv₁_not
        · rcases Sym2.eq_iff.mp hsw with ⟨_, hwu⟩ | ⟨hvu, hwv⟩
          · exact hwu ▸ hw
          · exact (hwv.trans hvu) ▸ hw
    · intro T hT
      simp only [edgeTriplesOnFive_def, Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨⟨hsub, hcard3⟩, hsupp5⟩ := hT
      obtain ⟨v, P, e₃, hP, he₃E, hv_not, hP_not, hTeq⟩ :=
        exists_unique_wedge_disjoint_of_card_five hsub hcard3 hsupp5
      refine ⟨(v, P, e₃), ?_, hTeq.symm⟩
      simp only [Wedges, DisjE, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
      exact ⟨v, P, hP, e₃, ⟨he₃E, hv_not, hP_not⟩, rfl, rfl, rfl⟩
  -- Compute `Wedges.card` by decomposing `(G.neighborFinset v).powersetCard 2` into triangle
  -- pairs (`k / 2` pairs) and non-triangle pairs (`Nat.choose k 2 - k / 2` pairs):
  have hWedges_card : Wedges.card =
      Fintype.card V * ((k / 2) * (G.edgeFinset.card - (3 * k - 3)) +
        (Nat.choose k 2 - k / 2) * (G.edgeFinset.card - (3 * k - 2))) := by
    rw [Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h12⟩ := h2
      exact hne (Prod.mk.inj h12).1.symm)]
    have heach_v : ∀ v ∈ (Finset.univ : Finset V),
        (((G.neighborFinset v).powersetCard 2).biUnion fun P ↦
          (DisjE v P).image fun e₃ ↦ (v, P, e₃)).card =
        (k / 2) * (G.edgeFinset.card - (3 * k - 3)) +
          (Nat.choose k 2 - k / 2) * (G.edgeFinset.card - (3 * k - 2)) := by
      intro v _
      rw [Finset.card_biUnion (fun P₁ _ P₂ _ hne ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h12⟩ := h2
        exact hne (Prod.mk.inj (Prod.mk.inj h12).2).1.symm)]
      let Pairs := (G.neighborFinset v).powersetCard 2
      let TriP := Pairs.filter fun P ↦ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b
      let NonTriP := Pairs.filter fun P ↦ ¬ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b
      have hTriP_card : TriP.card = k / 2 := by
        have h2tri : 2 * TriP.card = k := by
          rw [← hreg v, ← G.card_neighborFinset_eq_degree]
          have hfib : (G.neighborFinset v).card =
              ∑ P ∈ TriP, ((G.neighborFinset v).filter fun u ↦ u ∈ P).card := by
            have hunion : G.neighborFinset v =
                TriP.biUnion fun P ↦ (G.neighborFinset v).filter fun u ↦ u ∈ P := by
              ext u
              simp only [TriP, Pairs, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_powersetCard]
              constructor
              · intro hu
                have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
                let w := hG.uniqueTrianglePartner hvu
                have hvw : G.Adj v w := hG.adj_left_uniqueTrianglePartner hvu
                have huw : G.Adj u w := hG.adj_right_uniqueTrianglePartner hvu
                refine ⟨{u, w}, ⟨⟨fun x hx ↦ ?_, Finset.card_pair huw.ne⟩, ?_⟩, hu, by simp⟩
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
                · intro a ha b hb hab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact absurd rfl hab
                  · exact huw
                  · exact huw.symm
                  · exact absurd rfl hab
              · rintro ⟨_, _, hu, _⟩; exact hu
            have hunion_card : (G.neighborFinset v).card =
                (TriP.biUnion fun P ↦ (G.neighborFinset v).filter fun u ↦ u ∈ P).card :=
              congrArg Finset.card hunion
            rw [hunion_card, Finset.card_biUnion]
            intro P₁ hP₁ P₂ hP₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [TriP, Pairs, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_powersetCard] at hP₁ hP₂
            simp only [Finset.mem_filter] at hu1 hu2
            obtain ⟨a₁, b₁, hab₁, hP₁_eq⟩ := Finset.card_eq_two.mp hP₁.1.2
            obtain ⟨a₂, b₂, hab₂, hP₂_eq⟩ := Finset.card_eq_two.mp hP₂.1.2
            have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu1.1
            have h1_other : ∃ w₁ ∈ P₁, w₁ ≠ u ∧ G.Adj u w₁ := by
              rw [hP₁_eq] at hu1 ⊢
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
              rcases hu1.2 with hua | hub
              · rw [hua]
                exact ⟨b₁, by simp, hab₁.symm,
                  hP₁.2 a₁ (by rw [hP₁_eq]; simp) b₁ (by rw [hP₁_eq]; simp) hab₁⟩
              · rw [hub]
                exact ⟨a₁, by simp, hab₁,
                  hP₁.2 b₁ (by rw [hP₁_eq]; simp) a₁ (by rw [hP₁_eq]; simp) hab₁.symm⟩
            have h2_other : ∃ w₂ ∈ P₂, w₂ ≠ u ∧ G.Adj u w₂ := by
              rw [hP₂_eq] at hu2 ⊢
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
              rcases hu2.2 with hua | hub
              · rw [hua]
                exact ⟨b₂, by simp, hab₂.symm,
                  hP₂.2 a₂ (by rw [hP₂_eq]; simp) b₂ (by rw [hP₂_eq]; simp) hab₂⟩
              · rw [hub]
                exact ⟨a₂, by simp, hab₂,
                  hP₂.2 b₂ (by rw [hP₂_eq]; simp) a₂ (by rw [hP₂_eq]; simp) hab₂.symm⟩
            obtain ⟨w₁, hw₁P, hw₁u, huw₁⟩ := h1_other
            obtain ⟨w₂, hw₂P, hw₂u, huw₂⟩ := h2_other
            have hvw₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp (hP₁.1.1 hw₁P)
            have hvw₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (hP₂.1.1 hw₂P)
            have hw12 : w₁ = w₂ :=
              (hG.uniqueTrianglePartner_eq hvu hvw₁ huw₁).trans
                (hG.uniqueTrianglePartner_eq hvu hvw₂ huw₂).symm
            rw [← hw12] at hw₂P
            apply hne
            have hP₁_sub : ({u, w₁} : Finset V) ⊆ P₁ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hu1.2
              · exact hw₁P
            have hP₂_sub : ({u, w₁} : Finset V) ⊆ P₂ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hu2.2
              · exact hw₂P
            exact (Finset.eq_of_subset_of_card_le hP₁_sub (by
              rw [Finset.card_pair hw₁u.symm, hP₁.1.2])).symm.trans
              (Finset.eq_of_subset_of_card_le hP₂_sub (by
                rw [Finset.card_pair hw₁u.symm, hP₂.1.2]))
          have heach_P : ∀ P ∈ TriP, ((G.neighborFinset v).filter fun u ↦ u ∈ P).card = 2 := by
            intro P hP
            simp only [TriP, Pairs, Finset.mem_filter, Finset.mem_powersetCard] at hP
            have hfilt_eq : ((G.neighborFinset v).filter fun u ↦ u ∈ P) = P := by
              ext u; simp only [Finset.mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hP.1.1 h, h⟩⟩
            rw [hfilt_eq, hP.1.2]
          rw [hfib, Finset.sum_congr rfl heach_P, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hNonTriP_card : NonTriP.card = Nat.choose k 2 - k / 2 := by
        have hsum : TriP.card + NonTriP.card = Pairs.card := by
          have hunion : TriP ∪ NonTriP = Pairs := by
            ext P; simp only [TriP, NonTriP, Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint TriP NonTriP := by
            rw [Finset.disjoint_left]; intro P h1 h2
            simp only [TriP, NonTriP, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hPairs : Pairs.card = Nat.choose k 2 := by
          rw [Finset.card_powersetCard, G.card_neighborFinset_eq_degree, hreg v]
        omega
      rw [← Finset.sum_filter_add_sum_filter_not Pairs
        (fun P ↦ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b)]
      have hsum_tri : ∑ P ∈ TriP, ((DisjE v P).image fun e₃ ↦ (v, P, e₃)).card =
          TriP.card * (G.edgeFinset.card - (3 * k - 3)) := by
        have heach : ∀ P ∈ TriP,
            ((DisjE v P).image fun e₃ ↦ (v, P, e₃)).card = G.edgeFinset.card - (3 * k - 3) := by
          intro P hP
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
          simp only [TriP, Pairs, Finset.mem_filter, Finset.mem_powersetCard] at hP
          obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hP.1.2
          have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hP.1.1 (by simp))
          have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (hP.1.1 (by simp))
          have hab : G.Adj a b := hP.2 a (by simp) b (by simp) hab_ne
          have hDisj_eq : DisjE v {a, b} =
              G.edgeFinset.filter fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e := by
            ext e; simp [DisjE]
          rw [hDisj_eq, card_edges_disjoint_wedge hreg hk2 hva hvb hab_ne,
            ite_eq_left_iff.mpr fun h ↦ absurd hab h]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      have hsum_nontri : ∑ P ∈ NonTriP, ((DisjE v P).image fun e₃ ↦ (v, P, e₃)).card =
          NonTriP.card * (G.edgeFinset.card - (3 * k - 2)) := by
        have heach : ∀ P ∈ NonTriP,
            ((DisjE v P).image fun e₃ ↦ (v, P, e₃)).card = G.edgeFinset.card - (3 * k - 2) := by
          intro P hP
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
          simp only [NonTriP, Pairs, Finset.mem_filter, Finset.mem_powersetCard] at hP
          obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hP.1.2
          have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hP.1.1 (by simp))
          have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp (hP.1.1 (by simp))
          have hna_ab : ¬ G.Adj a b := by
            intro hab
            apply hP.2
            intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy
            · exact hab
            · exact hab.symm
            · exact absurd rfl hxy
          have hDisj_eq : DisjE v {a, b} =
              G.edgeFinset.filter fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e := by
            ext e; simp [DisjE]
          rw [hDisj_eq, card_edges_disjoint_wedge hreg hk2 hva hvb hab_ne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hna_ab]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      change (∑ P ∈ TriP, _) + (∑ P ∈ NonTriP, _) = _
      rw [hsum_tri, hsum_nontri, hTriP_card, hNonTriP_card]
    rw [Finset.sum_congr rfl heach_v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · -- Base case `k = 2`: both sides vanish (`k - 2 = 0` and `G.edgeFinset.card = 3`).
    have hE3 : G.edgeFinset.card = 3 := by omega
    have hW0 : Wedges.card = 0 := by rw [hWedges_card, hE3]; simp
    have hc0 : (edgeTriplesOnFive G).card = 0 := hbij.trans hW0
    simp [hc0]
  · -- General case `3 ≤ k`:
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hk_even : Even k := hreg v₀ ▸ hG.even_degree v₀
    have hk_div2 : 2 * (k / 2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp hk_even)
    have hk_choose2 : 2 * Nat.choose k 2 = k * (k - 1) := two_mul_choose_two' k
    have h11 : 11 ≤ k ^ 2 + 2 := by
      have hk3' : 3 ≤ k := hk3
      nlinarith
    have hn6 : 6 ≤ Fintype.card V := by omega
    have h6k_le : 6 * k ≤ 2 * G.edgeFinset.card := by
      rw [hedges2]
      exact Nat.mul_le_mul_right k hn6
    have hnat_eq : 4 * (edgeTriplesOnFive G).card =
        Fintype.card V * (k * (2 * G.edgeFinset.card - 6 * k + 6) +
          (k * (k - 1) - k) * (2 * G.edgeFinset.card - 6 * k + 4)) := by
      have h1 : 2 * ((k / 2) * (G.edgeFinset.card - (3 * k - 3))) =
          k * (G.edgeFinset.card - (3 * k - 3)) := by
        rw [← mul_assoc, hk_div2]
      have h2 : 2 * ((Nat.choose k 2 - k / 2) * (G.edgeFinset.card - (3 * k - 2))) =
          (k * (k - 1) - k) * (G.edgeFinset.card - (3 * k - 2)) := by
        rw [← mul_assoc, Nat.mul_sub 2 (Nat.choose k 2) (k / 2), hk_choose2, hk_div2]
      have he1 : 2 * (G.edgeFinset.card - (3 * k - 3)) = 2 * G.edgeFinset.card - 6 * k + 6 := by
        omega
      have he2 : 2 * (G.edgeFinset.card - (3 * k - 2)) = 2 * G.edgeFinset.card - 6 * k + 4 := by
        omega
      calc
        4 * (edgeTriplesOnFive G).card
          = Fintype.card V * (2 * (2 * ((k / 2) * (G.edgeFinset.card - (3 * k - 3)))) +
              2 * (2 * ((Nat.choose k 2 - k / 2) * (G.edgeFinset.card - (3 * k - 2))))) := by
              rw [hbij, hWedges_card]; ring
        _ = Fintype.card V * (2 * (k * (G.edgeFinset.card - (3 * k - 3))) +
              2 * ((k * (k - 1) - k) * (G.edgeFinset.card - (3 * k - 2)))) := by
              rw [h1, h2]
        _ = Fintype.card V * (k * (2 * (G.edgeFinset.card - (3 * k - 3))) +
              (k * (k - 1) - k) * (2 * (G.edgeFinset.card - (3 * k - 2)))) := by ring
        _ = Fintype.card V * (k * (2 * G.edgeFinset.card - 6 * k + 6) +
              (k * (k - 1) - k) * (2 * G.edgeFinset.card - 6 * k + 4)) := by
              rw [he1, he2]
    have hedges2_real : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      exact_mod_cast hedges2
    have h2n_real : 2 * (Fintype.card V : ℝ) = (k : ℝ) ^ 2 + 2 := by
      exact_mod_cast h2n
    have hsub_6k_real : ((2 * G.edgeFinset.card - 6 * k : ℕ) : ℝ) =
        (Fintype.card V : ℝ) * (k : ℝ) - 6 * (k : ℝ) := by
      rw [Nat.cast_sub h6k_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
        hedges2_real]
    have hk_sub_real : ((k * (k - 1) - k : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) - (k : ℝ) := by
      have hge : k ≤ k * (k - 1) := by
        calc
          k = k * 1 := (mul_one k).symm
          _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hreal : 4 * ((edgeTriplesOnFive G).card : ℝ) =
        (Fintype.card V : ℝ) *
          ((k : ℝ) * ((Fintype.card V : ℝ) * (k : ℝ) - 6 * (k : ℝ) + 6) +
            ((k : ℝ) * ((k : ℝ) - 1) - (k : ℝ)) *
              ((Fintype.card V : ℝ) * (k : ℝ) - 6 * (k : ℝ) + 4)) := by
      have hcast : ((4 * (edgeTriplesOnFive G).card : ℕ) : ℝ) =
          ((Fintype.card V * (k * (2 * G.edgeFinset.card - 6 * k + 6) +
            (k * (k - 1) - k) * (2 * G.edgeFinset.card - 6 * k + 4)) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat_eq
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub_6k_real, hk_sub_real] at hcast
      exact hcast
    calc
      8 * ((edgeTriplesOnFive G).card : ℝ)
        = 2 * (4 * ((edgeTriplesOnFive G).card : ℝ)) := by ring
      _ = 2 * ((Fintype.card V : ℝ) *
            ((k : ℝ) * ((Fintype.card V : ℝ) * (k : ℝ) - 6 * (k : ℝ) + 6) +
              ((k : ℝ) * ((k : ℝ) - 1) - (k : ℝ)) *
                ((Fintype.card V : ℝ) * (k : ℝ) - 6 * (k : ℝ) + 4))) := by rw [hreal]
      _ = (Fintype.card V : ℝ) * (k : ℝ) *
            (((k : ℝ) - 1) * (k : ℝ) * (2 * (Fintype.card V : ℝ) - 12) + 8 * (k : ℝ) - 4) := by
          ring
      _ = (Fintype.card V : ℝ) * (k : ℝ) *
            (((k : ℝ) - 1) * (k : ℝ) * (((k : ℝ) ^ 2 + 2) - 12) + 8 * (k : ℝ) - 4) := by
          rw [h2n_real]
      _ = (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
            ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 8 * (k : ℝ) + 2) := by ring

end Proposition4Part2

end Papers.arxiv_2409_10620
