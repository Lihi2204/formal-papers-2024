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

public import Papers.arxiv_2409_10620.EdgeTriples

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Four-Vertex Edge Triples (Proposition 4, Part 1)

This module formalizes the first part of Proposition 4 of Reimbay Reimbayev, *"The Lower Bound
for Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"*
(`arXiv:2409.10620v1`), computing the exact count $e_4$ of 3-edge subsets spanning at most $4$
vertices under standard Lean axioms.

## Main declarations

- `IsUniqueTriangleQuad.six_mul_card_edgeTriplesOnLeFour_real`: exact polynomial formula
  $6 e_4 = n k (4 k^2 - 9 k + 3)$.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 4 (`e_4`, lines 212--227):
    `IsUniqueTriangleQuad.six_mul_card_edgeTriplesOnLeFour_real`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

section Proposition4

variable {V : Type*}

private lemma twice_card_edgeFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * G.edgeFinset.card = Fintype.card V * k := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * k := by
    simp [hreg.degree_eq]
  linarith

private def degInTriple [DecidableEq V] (T : Finset (Sym2 V)) (x : V) : ℕ :=
  (T.filter fun e ↦ x ∈ e).card

private lemma degInTriple_le_card [DecidableEq V] (T : Finset (Sym2 V)) (x : V) :
    degInTriple T x ≤ T.card :=
  Finset.card_filter_le _ _

private lemma one_le_degInTriple_of_mem [DecidableEq V] {T : Finset (Sym2 V)} {x : V}
    (hx : x ∈ T.biUnion Sym2.toFinset) :
    1 ≤ degInTriple T x := by
  rw [Finset.mem_biUnion] at hx
  obtain ⟨e, heT, hxe⟩ := hx
  rw [Sym2.mem_toFinset] at hxe
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, hxe⟩⟩

private lemma sum_degInTriple_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset (Sym2 V)} (hT_sub : T ⊆ G.edgeFinset) :
    ∑ x ∈ T.biUnion Sym2.toFinset, degInTriple T x = 2 * T.card := by
  simp only [degInTriple, Finset.card_filter]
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

private lemma three_le_card_biUnion_toFinset_of_card_three [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hT_sub : T ⊆ G.edgeFinset) (hT_card : T.card = 3) :
    3 ≤ (T.biUnion Sym2.toFinset).card := by
  set S := T.biUnion Sym2.toFinset
  have hsum := sum_degInTriple_eq hT_sub
  have hle : ∑ x ∈ S, degInTriple T x ≤ ∑ _x ∈ S, 3 :=
    Finset.sum_le_sum fun x _ ↦ hT_card ▸ degInTriple_le_card T x
  rw [hsum, hT_card, Finset.sum_const, smul_eq_mul] at hle
  by_contra hlt
  have hSc : S.card = 2 := by omega
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hSc
  have hsub2 : T ⊆ {s(a, b)} := by
    intro e he
    have heE := hT_sub he
    induction e using Sym2.ind with | _ u v =>
    rw [G.mem_edgeFinset, G.mem_edgeSet] at heE
    have hu : u ∈ S :=
      Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
    have hv : v ∈ S :=
      Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)⟩
    rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hu hv
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact absurd heE G.irrefl | tauto
  have hle1 := Finset.card_le_card hsub2
  rw [Finset.card_singleton, hT_card] at hle1
  omega

/-- Classify a 3-edge set spanning 4 vertices with no common vertex into a 4-vertex path `P_4`. -/
private lemma exists_path4_of_card_four_no_star [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hT_sub : T ⊆ G.edgeFinset) (hT_card : T.card = 3)
    (hsupp4 : (T.biUnion Sym2.toFinset).card = 4)
    (hno_star : ¬ ∃ v : V, ∀ e ∈ T, v ∈ e) :
    ∃ (e : Sym2 V) (u w : V), e ∈ T ∧
      let p := Quot.out e
      u ∈ G.neighborFinset p.1 \ {p.2} ∧ w ∈ G.neighborFinset p.2 \ {p.1} ∧ u ≠ w ∧
      ({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)) = T := by
  set S := T.biUnion Sym2.toFinset
  have hdeg_le2 : ∀ x ∈ S, degInTriple T x ≤ 2 := by
    intro x _
    by_contra hgt
    have hdeg3 : degInTriple T x = 3 := by
      have := degInTriple_le_card T x; omega
    have hfilt_eq : T.filter (fun e ↦ x ∈ e) = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by change T.card ≤ degInTriple T x; omega)
    exact hno_star ⟨x, fun e he ↦ by
      rw [← hfilt_eq, Finset.mem_filter] at he
      exact he.2⟩
  let M := S.filter fun x ↦ degInTriple T x = 2
  have hsum_excess : ∑ x ∈ S, (degInTriple T x - 1) = 2 := by
    have h1 : ∀ x ∈ S, (degInTriple T x - 1) + 1 = degInTriple T x := fun x hx ↦
      Nat.sub_add_cancel (one_le_degInTriple_of_mem hx)
    have h2 : (∑ x ∈ S, (degInTriple T x - 1)) + S.card = ∑ x ∈ S, degInTriple T x := by
      have hcard_sum : S.card = ∑ _x ∈ S, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [sum_degInTriple_eq hT_sub, hT_card, hsupp4] at h2
    omega
  have hM_card : M.card = 2 := by
    have hsumM : ∑ x ∈ S, (degInTriple T x - 1) = ∑ _x ∈ M, 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 := one_le_degInTriple_of_mem hx
      have hx2 := hdeg_le2 x hx
      by_cases h : degInTriple T x = 2
      · simp [h]
      · simp [h]; omega
    rw [hsumM, Finset.sum_const, smul_eq_mul, mul_one] at hsum_excess
    exact hsum_excess
  obtain ⟨a, b, hab_ne, hM_eq⟩ := Finset.card_eq_two.mp hM_card
  have haM : a ∈ M := hM_eq ▸ by simp
  have hbM : b ∈ M := hM_eq ▸ by simp
  have haS : a ∈ S := (Finset.mem_filter.mp haM).1
  have hbS : b ∈ S := (Finset.mem_filter.mp hbM).1
  have hdega : degInTriple T a = 2 := (Finset.mem_filter.mp haM).2
  have hdegb : degInTriple T b = 2 := (Finset.mem_filter.mp hbM).2
  have hab_mem : s(a, b) ∈ T := by
    by_contra hnot_ab
    have hdisj_ab : Disjoint (T.filter fun e ↦ a ∈ e) (T.filter fun e ↦ b ∈ e) := by
      rw [Finset.disjoint_left]; intro e hea heb
      simp only [Finset.mem_filter] at hea heb
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.mem_iff] at hea heb
      rcases hea.2 with rfl | rfl <;> rcases heb.2 with rfl | rfl
      · exact hab_ne rfl
      · exact hnot_ab hea.1
      · exact hnot_ab (Sym2.eq_swap ▸ hea.1)
      · exact hab_ne rfl
    have hle3 : ((T.filter fun e ↦ a ∈ e) ∪ (T.filter fun e ↦ b ∈ e)).card ≤ T.card :=
      Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj_ab] at hle3
    change degInTriple T a + degInTriple T b ≤ T.card at hle3
    omega
  obtain ⟨e₁, he₁_filt⟩ := Finset.exists_mem_ne (by omega : 1 < degInTriple T a) s(a, b)
  obtain ⟨e₂, he₂_filt⟩ := Finset.exists_mem_ne (by omega : 1 < degInTriple T b) s(a, b)
  have he₁T : e₁ ∈ T := (Finset.mem_filter.mp he₁_filt.1).1
  have ha_e₁ : a ∈ e₁ := (Finset.mem_filter.mp he₁_filt.1).2
  have he₂T : e₂ ∈ T := (Finset.mem_filter.mp he₂_filt.1).1
  have hb_e₂ : b ∈ e₂ := (Finset.mem_filter.mp he₂_filt.1).2
  have hb_not_e₁ : b ∉ e₁ := by
    intro hb1
    induction e₁ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha_e₁ hb1
    rcases ha_e₁ with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact hab_ne rfl
    · exact he₁_filt.2 rfl
    · exact he₁_filt.2 Sym2.eq_swap
    · exact hab_ne rfl
  have ha_not_e₂ : a ∉ e₂ := by
    intro ha2
    induction e₂ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at hb_e₂ ha2
    rcases hb_e₂ with rfl | rfl <;> rcases ha2 with rfl | rfl
    · exact hab_ne rfl
    · exact he₂_filt.2 Sym2.eq_swap
    · exact he₂_filt.2 rfl
    · exact hab_ne rfl
  have he12_ne : e₁ ≠ e₂ := fun h ↦ hb_not_e₁ (h ▸ hb_e₂)
  have hT_eq3 : ({e₁, s(a, b), e₂} : Finset (Sym2 V)) = T := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [he₁_filt.2, he12_ne]),
        Finset.card_pair he₂_filt.2.symm, hT_card]
  obtain ⟨u, hu_eq⟩ : ∃ u, e₁ = s(u, a) := by
    induction e₁ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha_e₁
    rcases ha_e₁ with rfl | rfl
    · exact ⟨y, Sym2.eq_swap⟩
    · exact ⟨x, rfl⟩
  obtain ⟨w, hw_eq⟩ : ∃ w, e₂ = s(b, w) := by
    induction e₂ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at hb_e₂
    rcases hb_e₂ with rfl | rfl
    · exact ⟨y, rfl⟩
    · exact ⟨x, Sym2.eq_swap⟩
  subst hu_eq; subst hw_eq
  have hua : G.Adj u a := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hT_sub he₁T))
  have hbw : G.Adj b w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hT_sub he₂T))
  have hub_ne : u ≠ b := fun h ↦ hb_not_e₁ (h ▸ Sym2.mem_mk_left u a)
  have hwa_ne : w ≠ a := fun h ↦ ha_not_e₂ (h ▸ Sym2.mem_mk_right b w)
  have huw_ne : u ≠ w := by
    intro h
    subst h
    have hSsub : S ⊆ {u, a, b} := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨e, he, hze⟩ := hz
      rw [Sym2.mem_toFinset] at hze
      rw [← hT_eq3] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
      · simp only [Sym2.mem_iff] at hze
        rcases hze with rfl | rfl <;> simp
    have hle3 : S.card ≤ ({u, a, b} : Finset V).card := Finset.card_le_card hSsub
    have hc3 : ({u, a, b} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_pair hab_ne).le 1)
    omega
  let p := Quot.out s(a, b)
  have hp_eq : s(p.1, p.2) = s(a, b) := Quot.out_eq s(a, b)
  rcases Sym2.eq_iff.mp hp_eq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · refine ⟨s(a, b), u, w, hab_mem, ?_⟩
    dsimp only; rw [hp1, hp2]
    exact ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a u).mpr hua.symm,
        Finset.notMem_singleton.mpr hub_ne⟩,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b w).mpr hbw,
        Finset.notMem_singleton.mpr hwa_ne⟩,
      huw_ne, hT_eq3⟩
  · refine ⟨s(a, b), w, u, hab_mem, ?_⟩
    dsimp only; rw [hp1, hp2]
    refine ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b w).mpr hbw,
        Finset.notMem_singleton.mpr hwa_ne⟩,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a u).mpr hua.symm,
        Finset.notMem_singleton.mpr hub_ne⟩,
      huw_ne.symm, ?_⟩
    rw [← hT_eq3, Sym2.eq_swap (a := w) (b := b), Sym2.eq_swap (a := a) (b := u)]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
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

private lemma six_mul_choose_three (m : ℕ) : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [Nat.choose_succ_succ (m + 2) 2, Nat.mul_add]
        have hc2 := two_mul_choose_two (m + 2)
        have h3c2 : 6 * Nat.choose (m + 2) 2 = 3 * ((m + 2) * (m + 1)) := by
          calc
            6 * Nat.choose (m + 2) 2 = 3 * (2 * Nat.choose (m + 2) 2) := by ring
            _ = 3 * ((m + 2) * (m + 1)) := by rw [hc2]; rfl
        rw [h3c2, ih]
        change 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m = (m + 3) * (m + 2) * (m + 1)
        ring

/-- For any nonempty finite `k`-regular graph `G` satisfying `IsUniqueTriangleQuad`, six times the
number of 3-edge subsets spanning at most `4` vertices equals `n * k * (4 * k ^ 2 - 9 * k + 3)`. -/
theorem IsUniqueTriangleQuad.six_mul_card_edgeTriplesOnLeFour_real [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    6 * ((edgeTriplesOnLeFour G).card : ℝ) =
      (Fintype.card V : ℝ) * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 3) := by
  classical
  have hprop2 := hG.two_mul_card_eq_sq_add_two hreg
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hc1 : Fintype.card V = 1 := by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have := Fintype.card_pos (α := V); omega
    rw [hc1] at hprop2
    have hk0 : k = 0 := by nlinarith
    have he0 : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp [Subsingleton.elim a b]
    simp [edgeTriplesOnLeFour_def, he0, hk0]
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  have hedges2 := twice_card_edgeFinset_eq hreg
  let T_tri := (G.edgeFinset.powersetCard 3).filter fun T ↦
    (T.biUnion Sym2.toFinset).card = 3
  let T_star := (G.edgeFinset.powersetCard 3).filter fun T ↦
    (T.biUnion Sym2.toFinset).card = 4 ∧ ∃ v : V, ∀ e ∈ T, v ∈ e
  let T_path := (G.edgeFinset.powersetCard 3).filter fun T ↦
    (T.biUnion Sym2.toFinset).card = 4 ∧ ¬ ∃ v : V, ∀ e ∈ T, v ∈ e
  have hpart : (edgeTriplesOnLeFour G).card = T_tri.card + T_star.card + T_path.card := by
    have hunion : T_tri ∪ T_star ∪ T_path = edgeTriplesOnLeFour G := by
      ext T
      simp only [edgeTriplesOnLeFour_def, T_tri, T_star, T_path, Finset.mem_union,
        Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨⟨hsub, hcard⟩, hle4⟩
        have hge3 := three_le_card_biUnion_toFinset_of_card_three hsub hcard
        rcases eq_or_lt_of_le hge3 with h3 | hgt3
        · exact Or.inl (Or.inl ⟨⟨hsub, hcard⟩, h3.symm⟩)
        · have h4 : (T.biUnion Sym2.toFinset).card = 4 := by omega
          by_cases hex : ∃ v : V, ∀ e ∈ T, v ∈ e
          · exact Or.inl (Or.inr ⟨⟨hsub, hcard⟩, h4, hex⟩)
          · exact Or.inr ⟨⟨hsub, hcard⟩, h4, hex⟩
    have hd1 : Disjoint T_tri T_star := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [T_tri, T_star, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (T_tri ∪ T_star) T_path := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [T_tri, T_star, T_path, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, _, hex⟩
      · omega
      · exact h2.2.2 hex
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hT_tri_card : T_tri.card = polyCount G 3 := by
    rw [polyCount_three_eq_card_cliqueFinset]
    refine (Finset.card_bij
      (fun (A : Finset V) _ ↦ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ A) ?_ ?_ ?_).symm
    · intro A hA
      rw [mem_cliqueFinset_iff, is3Clique_iff] at hA
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hA
      have hfilt : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) =
          {s(a, b), s(a, c), s(b, c)} := by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Finset.mem_filter, G.mem_edgeFinset, G.mem_edgeSet, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨huv, hu, hv⟩
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact absurd huv G.irrefl | simp
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact ⟨hab, by simp, by simp⟩
          · exact ⟨hab.symm, by simp, by simp⟩
          · exact ⟨hac, by simp, by simp⟩
          · exact ⟨hac.symm, by simp, by simp⟩
          · exact ⟨hbc, by simp, by simp⟩
          · exact ⟨hbc.symm, by simp, by simp⟩
      have hcard3 : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, hbc.ne]),
          Finset.card_pair (by simp [hab.ne, hac.ne])]
      have hsupp : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).biUnion Sym2.toFinset =
          {a, b, c} := by
        ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]; tauto
      simp only [T_tri, Finset.mem_filter, Finset.mem_powersetCard, hfilt]
      refine ⟨⟨fun e he ↦ ?_, hcard3⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [G.mem_edgeFinset, G.mem_edgeSet] <;> assumption
      · rw [hsupp, Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
          Finset.card_pair hbc.ne]
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [mem_cliqueFinset_iff, is3Clique_iff] at hA₁ hA₂
      obtain ⟨a₁, b₁, c₁, hab₁, hac₁, hbc₁, rfl⟩ := hA₁
      obtain ⟨a₂, b₂, c₂, hab₂, hac₂, hbc₂, rfl⟩ := hA₂
      have hsupp1 : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ ({a₁, b₁, c₁} : Finset V)).biUnion
          Sym2.toFinset = {a₁, b₁, c₁} := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, G.mem_edgeFinset, Sym2.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨_, heA⟩, hx⟩; exact heA x hx
        · rintro (hx | hx | hx) <;> rw [hx]
          · exact ⟨s(a₁, b₁), ⟨G.mem_edgeSet.mpr hab₁,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_left a₁ b₁⟩
          · exact ⟨s(a₁, b₁), ⟨G.mem_edgeSet.mpr hab₁,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_right a₁ b₁⟩
          · exact ⟨s(a₁, c₁), ⟨G.mem_edgeSet.mpr hac₁,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_right a₁ c₁⟩
      have hsupp2 : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ ({a₂, b₂, c₂} : Finset V)).biUnion
          Sym2.toFinset = {a₂, b₂, c₂} := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, G.mem_edgeFinset, Sym2.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨_, heA⟩, hx⟩; exact heA x hx
        · rintro (hx | hx | hx) <;> rw [hx]
          · exact ⟨s(a₂, b₂), ⟨G.mem_edgeSet.mpr hab₂,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_left a₂ b₂⟩
          · exact ⟨s(a₂, b₂), ⟨G.mem_edgeSet.mpr hab₂,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_right a₂ b₂⟩
          · exact ⟨s(a₂, c₂), ⟨G.mem_edgeSet.mpr hac₂,
              fun y hy ↦ by rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> simp⟩,
              Sym2.mem_mk_right a₂ c₂⟩
      rw [← hsupp1, hEq, hsupp2]
    · intro T hT
      simp only [T_tri, Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨⟨hsub, hcard3⟩, hsupp3⟩ := hT
      obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hsupp_eq⟩ := Finset.card_eq_three.mp hsupp3
      let A : Finset V := {a, b, c}
      have hsub_edges : T ⊆ {s(a, b), s(a, c), s(b, c)} := by
        intro e he
        have heE := hsub he
        induction e using Sym2.ind with | _ u v =>
        rw [G.mem_edgeFinset, G.mem_edgeSet] at heE
        have hu : u ∈ A := by
          change u ∈ ({a, b, c} : Finset V)
          rw [← hsupp_eq]
          exact Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
        have hv : v ∈ A := by
          change v ∈ ({a, b, c} : Finset V)
          rw [← hsupp_eq]
          exact Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hu hv ⊢
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd heE G.irrefl | simp
      have hcard_edges : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, hbc_ne]),
          Finset.card_pair (by simp [hab_ne, hac_ne])]
      have hTeq : T = {s(a, b), s(a, c), s(b, c)} :=
        Finset.eq_of_subset_of_card_le hsub_edges (by omega)
      have hab : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub (hTeq ▸ by simp)))
      have hac : G.Adj a c := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub (hTeq ▸ by simp)))
      have hbc : G.Adj b c := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub (hTeq ▸ by simp)))
      refine ⟨A, ?_, ?_⟩
      · rw [mem_cliqueFinset_iff, is3Clique_iff]; exact ⟨a, b, c, hab, hac, hbc, rfl⟩
      · rw [hTeq]; ext e; induction e using Sym2.ind with | _ u v =>
        simp only [A, Finset.mem_filter, G.mem_edgeFinset, G.mem_edgeSet, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨huv, hu, hv⟩
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact absurd huv G.irrefl | simp
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact ⟨hab, by simp, by simp⟩
          · exact ⟨hab.symm, by simp, by simp⟩
          · exact ⟨hac, by simp, by simp⟩
          · exact ⟨hac.symm, by simp, by simp⟩
          · exact ⟨hbc, by simp, by simp⟩
          · exact ⟨hbc.symm, by simp, by simp⟩
  let Stars : Finset (V × Finset V) :=
    Finset.univ.biUnion fun v : V ↦ ((G.neighborFinset v).powersetCard 3).image fun N ↦ (v, N)
  have hStars_card : Stars.card = Fintype.card V * Nat.choose k 3 := by
    rw [Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h12⟩ := h2
        exact hne (Prod.mk.inj h12).1.symm)]
    have heach_v : ∀ v ∈ (Finset.univ : Finset V),
        (((G.neighborFinset v).powersetCard 3).image fun N ↦ (v, N)).card = Nat.choose k 3 := by
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_powersetCard, G.card_neighborFinset_eq_degree, hreg v]
    rw [Finset.sum_congr rfl heach_v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hT_star_card : T_star.card = Fintype.card V * Nat.choose k 3 := by
    rw [← hStars_card]
    refine (Finset.card_bij
      (fun (p : V × Finset V) _ ↦ p.2.image fun u ↦ s(p.1, u)) ?_ ?_ ?_).symm
    · intro ⟨v₀, N₀⟩ hp
      simp only [Stars, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard, Prod.mk.injEq] at hp
      obtain ⟨v, N, ⟨hN_sub, hN_card⟩, rfl, rfl⟩ := hp
      have hinj_s : Set.InjOn (fun u ↦ s(v, u)) (N : Set V) := by
        intro u₁ _ u₂ _ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hv_not_N : v ∉ N := fun hvN ↦ G.irrefl ((G.mem_neighborFinset v v).mp (hN_sub hvN))
      have hsupp : (N.image fun u ↦ s(v, u)).biUnion Sym2.toFinset = insert v N := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨_, ⟨u, huN, rfl⟩, hxv⟩
          rcases Sym2.mem_iff.mp hxv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr huN
        · rintro (hx | hxN)
          · rw [hx]
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
            exact ⟨s(v, u₀), ⟨u₀, hu₀, rfl⟩, Sym2.mem_mk_left v u₀⟩
          · exact ⟨s(v, x), ⟨x, hxN, rfl⟩, Sym2.mem_mk_right v x⟩
      simp only [T_star, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e he ↦ ?_, by rw [Finset.card_image_of_injOn hinj_s, hN_card]⟩, ?_,
        ⟨v, fun e he ↦ ?_⟩⟩
      · simp only [Finset.mem_image] at he
        obtain ⟨u, huN, rfl⟩ := he
        exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr ((G.mem_neighborFinset v u).mp (hN_sub huN)))
      · rw [hsupp, Finset.card_insert_of_notMem hv_not_N, hN_card]
      · simp only [Finset.mem_image] at he
        obtain ⟨u, _, rfl⟩ := he
        exact Sym2.mem_mk_left v u
    · intro ⟨v₁', N₁'⟩ hp₁ ⟨v₂', N₂'⟩ hp₂ hEq
      simp only [Stars, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard, Prod.mk.injEq] at hp₁ hp₂
      obtain ⟨v₁, N₁, ⟨hN₁, hN₁c⟩, rfl, rfl⟩ := hp₁
      obtain ⟨v₂, N₂, ⟨hN₂, hN₂c⟩, rfl, rfl⟩ := hp₂
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < N₁.card)
        have hmem1 : s(v₁, u₁) ∈ N₂.image fun u ↦ s(v₂, u) :=
          hEq ▸ Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩
        obtain ⟨u₂, _, hu12⟩ := Finset.mem_image.mp hmem1
        have hu1_eq_v2 : u₁ = v₂ := by
          rcases Sym2.eq_iff.mp hu12 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1.symm hne
          · exact h1.symm
        obtain ⟨u₁', hu₁'⟩ := Finset.exists_mem_ne (by omega : 1 < N₁.card) u₁
        have hmem2 : s(v₁, u₁') ∈ N₂.image fun u ↦ s(v₂, u) :=
          hEq ▸ Finset.mem_image.mpr ⟨u₁', hu₁'.1, rfl⟩
        obtain ⟨u₂', _, hu12'⟩ := Finset.mem_image.mp hmem2
        have hu1'_eq_v2 : u₁' = v₂ := by
          rcases Sym2.eq_iff.mp hu12' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1.symm hne
          · exact h1.symm
        exact hu₁'.2 (hu1'_eq_v2.trans hu1_eq_v2.symm)
      subst hv_eq
      refine Prod.ext rfl ?_
      ext u
      constructor
      · intro hu
        obtain ⟨u', hu', hsu⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        rcases Sym2.eq_iff.mp hsu with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hu'
        · exact False.elim (G.irrefl ((G.mem_neighborFinset _ _).mp (hN₁ hu)))
      · intro hu
        obtain ⟨u', hu', hsu⟩ :=
          Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        rcases Sym2.eq_iff.mp hsu with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hu'
        · exact False.elim (G.irrefl ((G.mem_neighborFinset _ _).mp (hN₂ hu)))
    · intro T hT
      simp only [T_star, Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨⟨hsub, hcard3⟩, _, v, hv_all⟩ := hT
      let N : Finset V := (T.biUnion Sym2.toFinset).erase v
      have hT_eq : T = N.image fun u ↦ s(v, u) := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp only [N, Finset.mem_image, Finset.mem_erase, Finset.mem_biUnion, Sym2.mem_toFinset]
        constructor
        · intro he
          rcases Sym2.mem_iff.mp (hv_all s(a, b) he) with hva_eq | hvb_eq
          · rw [hva_eq]
            have hab : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub he))
            exact ⟨b, ⟨hab.ne.symm, s(a, b), he, Sym2.mem_mk_right a b⟩, rfl⟩
          · rw [hvb_eq]
            have hab : G.Adj a b := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub he))
            exact ⟨a, ⟨hab.ne, s(a, b), he, Sym2.mem_mk_left a b⟩, Sym2.eq_swap⟩
        · rintro ⟨u, ⟨huv, e', he', hu_e'⟩, hse⟩
          have hv_e' := hv_all e' he'
          induction e' using Sym2.ind with | _ x y =>
          simp only [Sym2.mem_iff] at hu_e' hv_e'
          have he'_eq : s(x, y) = s(v, u) := by
            rcases hu_e' with rfl | rfl <;> rcases hv_e' with rfl | rfl
            · exact absurd rfl huv
            · exact Sym2.eq_swap
            · rfl
            · exact absurd rfl huv
          rw [← hse, ← he'_eq]
          exact he'
      have hinj_s : Set.InjOn (fun u ↦ s(v, u)) (N : Set V) := by
        intro u₁ _ u₂ _ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hN_card : N.card = 3 := by
        rw [← hcard3, hT_eq, Finset.card_image_of_injOn hinj_s]
      have hN_sub : N ⊆ G.neighborFinset v := by
        intro u hu
        have he_mem : s(v, u) ∈ T := hT_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
        exact (G.mem_neighborFinset v u).mpr (G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hsub he_mem)))
      refine ⟨(v, N), ?_, hT_eq.symm⟩
      simp only [Stars, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard]
      exact ⟨v, N, ⟨hN_sub, hN_card⟩, rfl⟩
  let ValidUW (e : Sym2 V) : Finset (V × V) :=
    let p := Quot.out e
    ((G.neighborFinset p.1 \ {p.2}) ×ˢ (G.neighborFinset p.2 \ {p.1})).filter fun q ↦ q.1 ≠ q.2
  let Paths := G.edgeFinset.biUnion fun e ↦ (ValidUW e).image fun q ↦ (e, q)
  have hPaths_card : Paths.card = G.edgeFinset.card * ((k - 1) ^ 2 - 1) := by
    rw [Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h12⟩ := h2
        exact hne (Prod.mk.inj h12).1.symm)]
    have heach_e : ∀ e ∈ G.edgeFinset,
        ((ValidUW e).image fun q ↦ (e, q)).card = (k - 1) ^ 2 - 1 := by
      intro e he
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      dsimp only [ValidUW]
      set p := Quot.out e
      have he_eq : s(p.1, p.2) = e := Quot.out_eq e
      have hp_adj : G.Adj p.1 p.2 := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (he_eq ▸ he))
      let c := hG.uniqueTrianglePartner hp_adj
      let ProdSet := (G.neighborFinset p.1 \ {p.2}) ×ˢ (G.neighborFinset p.2 \ {p.1})
      have hc_mem : (c, c) ∈ ProdSet := by
        simp only [ProdSet, Finset.mem_product, Finset.mem_sdiff, mem_neighborFinset,
          Finset.mem_singleton]
        exact ⟨⟨hG.adj_left_uniqueTrianglePartner hp_adj,
          (hG.adj_right_uniqueTrianglePartner hp_adj).ne.symm⟩,
          ⟨hG.adj_right_uniqueTrianglePartner hp_adj,
          (hG.adj_left_uniqueTrianglePartner hp_adj).ne.symm⟩⟩
      have hfilt_eq : (ProdSet.filter fun q ↦ q.1 ≠ q.2) = ProdSet.erase (c, c) := by
        ext ⟨u, w⟩
        simp only [ProdSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_product,
          Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hne⟩
          exact ⟨fun hEq ↦ hne ((Prod.mk.inj hEq).1.trans (Prod.mk.inj hEq).2.symm), hmem⟩
        · rintro ⟨hne_cc, hmem⟩
          refine ⟨hmem, fun huw ↦ ?_⟩
          subst huw
          have hu_c : u = c := hG.uniqueTrianglePartner_eq hp_adj hmem.1.1 hmem.2.1
          exact hne_cc (Prod.ext hu_c hu_c)
      have hprod_card : ProdSet.card = (k - 1) ^ 2 := by
        rw [Finset.card_product,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            ((G.mem_neighborFinset p.1 p.2).mpr hp_adj)),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            ((G.mem_neighborFinset p.2 p.1).mpr hp_adj.symm)),
          Finset.card_singleton, Finset.card_singleton, G.card_neighborFinset_eq_degree,
          G.card_neighborFinset_eq_degree, hreg p.1, hreg p.2, sq]
      rw [hfilt_eq, Finset.card_erase_of_mem hc_mem, hprod_card]
    rw [Finset.sum_congr rfl heach_e, Finset.sum_const, smul_eq_mul]
  have hT_path_card : T_path.card = G.edgeFinset.card * ((k - 1) ^ 2 - 1) := by
    rw [← hPaths_card]
    refine (Finset.card_bij
      (fun (x : Sym2 V × V × V) _ ↦ ({s(x.2.1, (Quot.out x.1).1), x.1,
        s((Quot.out x.1).2, x.2.2)} : Finset (Sym2 V))) ?_ ?_ ?_).symm
    · intro ⟨e, u, w⟩ hx
      simp only [Paths, ValidUW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx
      obtain ⟨e', heE, ⟨u', w'⟩, ⟨⟨⟨hua, hub⟩, ⟨hwb, hwa⟩⟩, huw⟩, heq⟩ := hx
      have he_eq' : e' = e := (Prod.mk.inj heq).1
      have hu_eq' : u' = u := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hw_eq' : w' = w := (Prod.mk.inj (Prod.mk.inj heq).2).2
      subst e'; subst u'; subst w'
      dsimp only at hua hub hwb hwa huw
      set p := Quot.out e
      have he_eq : s(p.1, p.2) = e := Quot.out_eq e
      have hp_adj : G.Adj p.1 p.2 := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (he_eq ▸ heE))
      have hne_edges : ({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).card = 3 := by
        rw [← he_eq,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
            · exact hua.ne.symm h
            · exact hub h
            · exact hub h
            · exact huw h),
          Finset.card_pair (by
            simp only [ne_eq, Sym2.eq_iff]
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hp_adj.ne h
            · exact hwa h.symm)]
      have hsupp : ({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).biUnion Sym2.toFinset =
          {u, p.1, p.2, w} := by
        rw [← he_eq]; ext y; simp [Sym2.mem_toFinset, Sym2.mem_iff]; tauto
      have hwap1 : p.1 ≠ w := fun h ↦ hwa h.symm
      have hsupp4 : ({u, p.1, p.2, w} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hua.ne.symm, hub, huw]),
          Finset.card_insert_of_notMem (by simp [hp_adj.ne, hwap1]),
          Finset.card_pair hwb.ne]
      simp only [T_path, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e' he' ↦ ?_, hne_edges⟩, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl
        · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hua.symm)
        · exact heE
        · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwb)
      · rw [hsupp, hsupp4]
      · rintro ⟨v, hv⟩
        have hv1 := hv s(u, p.1) (by simp)
        have hv2 := hv e (by simp)
        have hv3 := hv s(p.2, w) (by simp)
        rw [← he_eq] at hv2
        simp only [Sym2.mem_iff] at hv1 hv2 hv3
        rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2 <;> rcases hv3 with h3 | h3 <;>
          first | exact hua.ne h2.symm | exact hub h2 | exact hp_adj.ne h2 |
            exact hp_adj.ne h3 | exact hwa h3.symm
    · intro ⟨e₁, u₁, w₁⟩ hx₁ ⟨e₂, u₂, w₂⟩ hx₂ hEq
      simp only [Paths, ValidUW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx₁ hx₂
      obtain ⟨e₁', he₁E, ⟨u₁', w₁'⟩, ⟨⟨⟨hu₁a, hu₁b⟩, ⟨hw₁b, hw₁a⟩⟩, huw₁⟩, heq₁⟩ := hx₁
      obtain ⟨e₂', he₂E, ⟨u₂', w₂'⟩, ⟨⟨⟨hu₂a, hu₂b⟩, ⟨hw₂b, hw₂a⟩⟩, huw₂⟩, heq₂⟩ := hx₂
      have he₁_id : e₁' = e₁ := (Prod.mk.inj heq₁).1
      have hu₁_id : u₁' = u₁ := (Prod.mk.inj (Prod.mk.inj heq₁).2).1
      have hw₁_id : w₁' = w₁ := (Prod.mk.inj (Prod.mk.inj heq₁).2).2
      have he₂_id : e₂' = e₂ := (Prod.mk.inj heq₂).1
      have hu₂_id : u₂' = u₂ := (Prod.mk.inj (Prod.mk.inj heq₂).2).1
      have hw₂_id : w₂' = w₂ := (Prod.mk.inj (Prod.mk.inj heq₂).2).2
      subst e₁'; subst u₁'; subst w₁'; subst e₂'; subst u₂'; subst w₂'
      dsimp only at hu₁a hu₁b hw₁b hw₁a huw₁ hu₂a hu₂b hw₂b hw₂a huw₂
      set p₁ := Quot.out e₁
      set p₂ := Quot.out e₂
      have he₁_eq : s(p₁.1, p₁.2) = e₁ := Quot.out_eq e₁
      have he₂_eq : s(p₂.1, p₂.2) = e₂ := Quot.out_eq e₂
      have hp₁_adj : G.Adj p₁.1 p₁.2 := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (he₁_eq ▸ he₁E))
      have hp₂_adj : G.Adj p₂.1 p₂.2 := G.mem_edgeSet.mp (G.mem_edgeFinset.mp (he₂_eq ▸ he₂E))
      have hdeg_mid : ∀ (u w : V) (e : Sym2 V) (p : V × V),
          s(p.1, p.2) = e → p.1 ≠ p.2 → u ≠ p.1 → u ≠ p.2 → w ≠ p.2 → w ≠ p.1 → u ≠ w →
          ∀ x ∈ ({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)),
            (∀ y ∈ x, degInTriple {s(u, p.1), e, s(p.2, w)} y = 2) ↔ x = e := by
        intro u w e p hep hp12 hu1 hu2 hw2 hw1 huw x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | hxe | rfl
        · refine ⟨fun hall ↦ ?_, fun h ↦ absurd h (by
            rw [← hep, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hu1 h1
            · exact hu2 h1)⟩
          have hu_deg := hall u (Sym2.mem_mk_left u p.1)
          have hfu : (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ u ∈ e') =
              {s(u, p.1)} := by
            ext e'; rw [← hep]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl), hu⟩
              · rfl
              · rcases Sym2.mem_iff.mp hu with hu' | hu'
                · exact absurd hu' hu1
                · exact absurd hu' hu2
              · rcases Sym2.mem_iff.mp hu with hu' | hu'
                · exact absurd hu' hu2
                · exact absurd hu' huw
            · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left u p.1⟩
          change (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ u ∈ e').card = 2
            at hu_deg
          rw [hfu, Finset.card_singleton] at hu_deg
          omega
        · subst x
          refine ⟨fun _ ↦ rfl, fun _ y hy ↦ ?_⟩
          rw [← hep, Sym2.mem_iff] at hy
          rcases hy with hy1 | hy2
          · subst y
            have hf1 : (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ p.1 ∈ e') =
                {s(u, p.1), e} := by
              ext e'; rw [← hep]
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl), ha⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · rcases Sym2.mem_iff.mp ha with ha' | ha'
                  · exact absurd ha' hp12
                  · exact absurd ha' hw1.symm
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Sym2.mem_mk_right u p.1⟩
                · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left p.1 p.2⟩
            change
              (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ p.1 ∈ e').card = 2
            rw [hf1, Finset.card_pair (by
              rw [← hep, ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hu1 h1
              · exact hu2 h1)]
          · subst y
            have hf2 : (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ p.2 ∈ e') =
                {e, s(p.2, w)} := by
              ext e'; rw [← hep]
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl), hb⟩
                · rcases Sym2.mem_iff.mp hb with hb' | hb'
                  · exact absurd hb' hu2.symm
                  · exact absurd hb' hp12.symm
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right p.1 p.2⟩
                · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left p.2 w⟩
            change
              (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ p.2 ∈ e').card = 2
            rw [hf2, Finset.card_pair (by
              rw [← hep, ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hp12 h1
              · exact hw1 h1.symm)]
        · refine ⟨fun hall ↦ ?_, fun h ↦ absurd h (by
            rw [← hep, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hp12 h1.symm
            · exact hw1 h2)⟩
          have hw_deg := hall w (Sym2.mem_mk_right p.2 w)
          have hfw : (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ w ∈ e') =
              {s(p.2, w)} := by
            ext e'; rw [← hep]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl), hw⟩
              · rcases Sym2.mem_iff.mp hw with hw' | hw'
                · exact absurd hw' huw.symm
                · exact absurd hw' hw1
              · rcases Sym2.mem_iff.mp hw with hw' | hw'
                · exact absurd hw' hw1
                · exact absurd hw' hw2
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right p.2 w⟩
          change (({s(u, p.1), e, s(p.2, w)} : Finset (Sym2 V)).filter fun e' ↦ w ∈ e').card = 2
            at hw_deg
          rw [hfw, Finset.card_singleton] at hw_deg
          omega
      have he_eq : e₂ = e₁ := by
        have h2_in : e₂ ∈ ({s(u₁, p₁.1), e₁, s(p₁.2, w₁)} : Finset (Sym2 V)) := by
          rw [hEq]; simp
        refine (hdeg_mid u₁ w₁ e₁ p₁ he₁_eq hp₁_adj.ne hu₁a.ne.symm hu₁b hw₁b.ne.symm hw₁a huw₁
          e₂ h2_in).mp fun y hy ↦ ?_
        rw [hEq]
        exact ((hdeg_mid u₂ w₂ e₂ p₂ he₂_eq hp₂_adj.ne hu₂a.ne.symm hu₂b hw₂b.ne.symm hw₂a huw₂
          e₂ (by simp)).mpr rfl) y hy
      have hp₂_eq : p₂ = p₁ := congrArg Quot.out he_eq
      dsimp only at hEq
      rw [he_eq, hp₂_eq] at hEq
      rw [hp₂_eq] at hu₂a hu₂b hw₂a hw₂b
      have hu_eq : u₂ = u₁ := by
        have hmem : s(u₂, p₁.1) ∈ ({s(u₁, p₁.1), e₁, s(p₁.2, w₁)} : Finset (Sym2 V)) := by
          rw [hEq]; simp
        rw [← he₁_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h1
        · exact absurd h1 hu₂a.ne.symm
        · exact absurd h1 hu₂a.ne.symm
        · exact absurd h1 hu₂b
        · exact absurd h1 hu₂b
        · exact absurd h2 hp₁_adj.ne
      have hw_eq : w₂ = w₁ := by
        have hmem : s(p₁.2, w₂) ∈ ({s(u₁, p₁.1), e₁, s(p₁.2, w₁)} : Finset (Sym2 V)) := by
          rw [hEq]; simp
        rw [← he₁_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact absurd h1.symm hu₁b
        · exact absurd h1.symm hp₁_adj.ne
        · exact absurd h1 hp₁_adj.ne.symm
        · exact absurd h2 hw₂a
        · exact h2
        · exact absurd h2.symm hw₂b.ne
      exact Prod.ext he_eq.symm (Prod.ext hu_eq.symm hw_eq.symm)
    · intro T hT
      simp only [T_path, Finset.mem_filter, Finset.mem_powersetCard] at hT
      obtain ⟨⟨hsub, hcard3⟩, hsupp4, hno_star⟩ := hT
      obtain ⟨e, u, w, heT, hu, hw, huw, hTeq⟩ :=
        exists_path4_of_card_four_no_star hsub hcard3 hsupp4 hno_star
      refine ⟨(e, u, w), ?_, hTeq⟩
      simp only [Paths, ValidUW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨e, hsub heT, (u, w), ⟨⟨hu, hw⟩, huw⟩, rfl⟩
  have htri3 := hG.six_mul_polyCount_three hreg
  have htri3_real : 6 * (polyCount G 3 : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    exact_mod_cast htri3
  have hchoose3_real : 6 * (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    have hnat : ((6 * Nat.choose k 3 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (six_mul_choose_three k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub hk2, Nat.cast_ofNat, Nat.cast_one, Nat.cast_ofNat] at hnat
    exact hnat
  have hedges2_real : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    exact_mod_cast hedges2
  have hsq1 : (((k - 1) ^ 2 - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 - 1 := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hge1 : 1 ≤ (k - 1) ^ 2 := by nlinarith
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hpart_real : ((edgeTriplesOnLeFour G).card : ℝ) =
      (T_tri.card : ℝ) + (T_star.card : ℝ) + (T_path.card : ℝ) := by
    exact_mod_cast hpart
  have hT_tri_real : (T_tri.card : ℝ) = (polyCount G 3 : ℝ) := by exact_mod_cast hT_tri_card
  have hT_star_real : (T_star.card : ℝ) = (Fintype.card V : ℝ) * (Nat.choose k 3 : ℝ) := by
    exact_mod_cast hT_star_card
  have hT_path_real :
      (T_path.card : ℝ) = (G.edgeFinset.card : ℝ) * (((k - 1) ^ 2 - 1 : ℕ) : ℝ) := by
    exact_mod_cast hT_path_card
  rw [hpart_real, hT_tri_real, hT_star_real, hT_path_real, hsq1]
  calc
    6 * ((polyCount G 3 : ℝ) + (Fintype.card V : ℝ) * (Nat.choose k 3 : ℝ) +
        (G.edgeFinset.card : ℝ) * (((k : ℝ) - 1) ^ 2 - 1))
      = 6 * (polyCount G 3 : ℝ) + (Fintype.card V : ℝ) * (6 * (Nat.choose k 3 : ℝ)) +
          3 * (2 * (G.edgeFinset.card : ℝ)) * (((k : ℝ) - 1) ^ 2 - 1) := by ring
    _ = (Fintype.card V : ℝ) * (k : ℝ) +
          (Fintype.card V : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) +
          3 * ((Fintype.card V : ℝ) * (k : ℝ)) * (((k : ℝ) - 1) ^ 2 - 1) := by
          rw [htri3_real, hchoose3_real, hedges2_real]
    _ = (Fintype.card V : ℝ) * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 3) := by ring

end Proposition4

end Papers.arxiv_2409_10620
