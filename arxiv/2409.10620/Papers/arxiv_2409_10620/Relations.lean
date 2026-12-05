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


public import Papers.arxiv_2409_10620.RelationsPart3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 5 Relations (5--7) and Reduction to $c_6$ and $n_3$

This module completes Proposition 5 (`\label{relations}`, lines 302--333 of
`lower_bound_for_hexagons.tex`, `arXiv:2409.10620v1`) by proving
Relations 5--7, and eliminates the intermediate variables to express $p_6 = n_{12}$ in terms of
$c_6 = [x^{n-6}] P_G(x)$, $\binom{|E(G)|}{3}$, $e_4$, $e_5$, and $n_3$
(`IsUniqueTriangleQuad.polyCount_six_eq_charpoly_add_fig6Count_two`).

## Main declarations

- `IsUniqueTriangleQuad.three_mul_fig6Count_zero_add_three_add_eight_real`,
  `IsUniqueTriangleQuad.fig6Count_zero_add_two_add_four_add_thirteen_real`,
  `IsUniqueTriangleQuad.fig6Count_rel7_real`: Proposition 5 Relations 5--7.
- `IsUniqueTriangleQuad.fig6Count_three_eq_two_mul_fig6Count_two`,
  `IsUniqueTriangleQuad.fig6Count_eight_real`,
  `IsUniqueTriangleQuad.polyCount_six_eq_charpoly_add_fig6Count_two`: linear elimination to
  $n_{12} = F(n, k) + n_3$.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 5 (`\label{relations}`, lines 302--333): Relations 5--7.
  - Linear elimination (lines 337--367): `fig6Count_three_eq_two_mul_fig6Count_two`,
    `fig6Count_eight_real`, `polyCount_six_eq_charpoly_add_fig6Count_two`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Local Double-Counting Helpers -/

section Helpers

private lemma mem_pair_iff {α : Type*} [DecidableEq α] {x a b : α} :
    x ∈ ({a, b} : Finset α) ↔ x = a ∨ x = b := by simp

private lemma eq_pair_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a b : α}
    (hP : P.card = 2) (hab : a ≠ b) (ha : a ∈ P) (hb : b ∈ P) : P = {a, b} :=
  (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb])
    (by rw [hP, Finset.card_pair hab])).symm

private lemma edge_toFinset_pair {α : Type*} [DecidableEq α] (u v : α) :
    s(u, v).toFinset = {u, v} := by ext z; simp [Sym2.mem_toFinset, Sym2.mem_iff]

private lemma sum_pair_fiber_card {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Finset V))
    (pred : Finset (Finset V) → Prop) [DecidablePred pred]
    (hsub6 : ∀ P ∈ (A.powersetCard 2).filter pred, (P.biUnion id).card = 6) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
      (((A.filter (· ⊆ S)).powersetCard 2).filter pred).card =
      ((A.powersetCard 2).filter pred).card :=
  sum_card_fiber_eq _ _ (fun P ↦ P.biUnion id)
    (fun S hS P hP ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS hP
      have hP' : P ∈ (A.powersetCard 2).filter pred := by
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨fun X hX ↦ (Finset.mem_filter.mp (hP.1.1 hX)).1, hP.1.2⟩, hP.2⟩
      exact ⟨hP', Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun X hX ↦
        (Finset.mem_filter.mp (hP.1.1 hX)).2) (by rw [hsub6 P hP', hS.2])⟩)
    (fun P hP ↦ by
      have h6 := hsub6 P hP; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hP ⊢
      exact ⟨⟨Finset.subset_univ _, h6⟩, ⟨fun X hX ↦
        Finset.mem_filter.mpr ⟨hP.1.1 hX, Finset.subset_biUnion_of_mem id hX⟩, hP.1.2⟩, hP.2⟩)

private lemma eq_of_toFinset_eq_of_not_isDiag {V : Type*} [DecidableEq V] {e₁ e₂ : Sym2 V}
    (hnd : ¬ e₁.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  have ha : a ∈ s(c, d).toFinset := heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)
  have hb : b ∈ s(c, d).toFinset := heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)
  simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl (Sym2.mk_isDiag_iff.not.mp hnd) | simp [Sym2.eq_swap]

private lemma two_mul_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * G.edgeFinset.card = Fintype.card V * k := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * k := by simp [hreg.degree_eq]
  linarith

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    [exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _; exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _]

private lemma two_mul_card_edgeFinset_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
  exact_mod_cast two_mul_card_edgeFinset hreg

private lemma two_mul_choose_two_real {m : ℕ} (hm : 1 ≤ m) :
    2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h : ((2 * Nat.choose m 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two m
  simp only [Nat.cast_mul, Nat.cast_sub hm] at h; push_cast at h; exact h

private lemma two_mul_choose_sub_two_real {k : ℕ} (hk : 3 ≤ k) :
    2 * (Nat.choose (k - 2) 2 : ℝ) = ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  have h := two_mul_choose_two_real (by omega : 1 ≤ k - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ k)] at h; push_cast at h; rw [h]; ring

end Helpers

/-! ### 2. Proposition 5 Relations 5--7 -/

section Prop5Relations

/-- Double-counting identity for `3 * fig6Count G 0 + fig6Count G 3 + fig6Count G 8`. -/
theorem IsUniqueTriangleQuad.three_mul_fig6Count_zero_add_three_add_eight_real {V : Type*}
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    3 * (fig6Count G 0 : ℝ) + (fig6Count G 3 : ℝ) + (fig6Count G 8 : ℝ) =
      (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let Q4 := (Finset.univ : Finset V).powersetCard 4 |>.filter (isQuadSub G)
  let pairPred (P : Finset (Finset V)) : Prop :=
    ∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂ ∧ (Q₁ ∩ Q₂).card = 2 ∧
      ∃ x ∈ Q₁ ∩ Q₂, ∃ y ∈ Q₁ ∩ Q₂, x ≠ y ∧ G.Adj x y
  let T4 := (Q4.powersetCard 2).filter pairPred
  have hrel4 : localRelCount 4 G = T4.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    simp_rw [show ∀ S : Finset V, (S.powersetCard 4).filter (isQuadSub G) = Q4.filter (· ⊆ S) by
      intro S; ext Q; simp [Q4, Finset.mem_filter, Finset.mem_powersetCard]; tauto]
    refine sum_pair_fiber_card Q4 pairPred fun P hP ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hP
    obtain ⟨⟨hPsub, hPc⟩, Q₁, hQ1P, Q₂, hQ2P, hQ12, hc2, _⟩ := hP
    have h1c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub hQ1P)).1).2
    have h2c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub hQ2P)).1).2
    have hun := Finset.card_union_add_card_inter Q₁ Q₂
    rw [show P.biUnion id = Q₁ ∪ Q₂ by rw [eq_pair_of_card_two hPc hQ12 hQ1P hQ2P]; simp]; omega
  have hinter_eq : ∀ {Q₁ Q₂ : Finset V} {x y : V}, Q₁ ∈ Q4 → Q₂ ∈ Q4 → Q₁ ≠ Q₂ →
      x ≠ y → G.Adj x y → x ∈ Q₁ ∩ Q₂ → y ∈ Q₁ ∩ Q₂ → Q₁ ∩ Q₂ = {x, y} := by
    intro Q₁ Q₂ x y hQ1 hQ2 hne hxy hadj hx hy; ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption⟩
    by_contra hnot; simp only [mem_pair_iff, not_or] at hnot
    rw [Finset.mem_inter] at hx hy hz
    have hQ1f := Finset.mem_filter.mp hQ1; have hQ2f := Finset.mem_filter.mp hQ2
    have hQ1_iso := (isQuadSub_iff_iso_cycleFour.mp hQ1f.2).2
    have hchk : ∀ {u : V}, u ∈ Q₁ → u ∈ Q₂ → z ≠ u → ¬ G.Adj z u → False := fun h1 h2 hzu huz ↦ by
      obtain ⟨_, _, hu⟩ := (isUniqueTriangleQuad_iff_unique_induced.mp hG).2 hzu huz
      exact hne ((hu Q₁ ⟨hz.1, h1, (Finset.mem_powersetCard.mp hQ1f.1).2, hQ1_iso⟩).trans
        (hu Q₂ ⟨hz.2, h2, (Finset.mem_powersetCard.mp hQ2f.1).2,
          (isQuadSub_iff_iso_cycleFour.mp hQ2f.2).2⟩).symm)
    have hz_na : ¬ G.Adj x z ∨ ¬ G.Adj y z := by
      by_contra hboth; push Not at hboth; obtain ⟨φ⟩ := hQ1_iso
      exact no_triangle_in_cycle (by decide) φ hx.1 hy.1 hz.1 hadj hboth.1 hboth.2
    rcases hz_na with hxz | hyz
    · exact hchk hx.1 hx.2 hnot.1 (mt (·.symm) hxz)
    · exact hchk hy.1 hy.2 hnot.2 (mt (·.symm) hyz)
  have hP_inter : ∀ {e P}, e ∈ G.edgeFinset →
      P ∈ (Q4.filter fun Q ↦ ∀ v ∈ e, v ∈ Q).powersetCard 2 →
      ∃ Q₁ Q₂ : Finset V, Q₁ ≠ Q₂ ∧ P = {Q₁, Q₂} ∧ Q₁ ∈ Q4 ∧ Q₂ ∈ Q4 ∧ Q₁ ∩ Q₂ = e.toFinset := by
    intro e P he hP; rw [Finset.mem_powersetCard] at hP
    obtain ⟨Q₁, Q₂, hQ12, rfl⟩ := Finset.card_eq_two.mp hP.2
    have h1 := Finset.mem_filter.mp (hP.1 (Finset.mem_insert_self Q₁ {Q₂}))
    have h2 := Finset.mem_filter.mp (hP.1 (mem_pair_iff.mpr (Or.inr rfl)))
    induction e using Sym2.ind with | _ x y =>
    rw [G.mem_edgeFinset] at he; rw [edge_toFinset_pair]
    exact ⟨Q₁, Q₂, hQ12, rfl, h1.1, h2.1, hinter_eq h1.1 h2.1 hQ12 he.ne he
      (Finset.mem_inter.mpr ⟨h1.2 _ (Sym2.mem_mk_left _ _), h2.2 _ (Sym2.mem_mk_left _ _)⟩)
      (Finset.mem_inter.mpr ⟨h1.2 _ (Sym2.mem_mk_right _ _), h2.2 _ (Sym2.mem_mk_right _ _)⟩)⟩
  have hT4_eq : T4 = G.edgeFinset.biUnion fun e ↦
      (Q4.filter fun Q ↦ ∀ v ∈ e, v ∈ Q).powersetCard 2 := by
    ext P; simp only [T4, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hPsub, hPc⟩, Q₁, hQ1P, Q₂, hQ2P, hQ12, _, x, hx, y, hy, hxy, hadj⟩
      have hP_eq := eq_pair_of_card_two hPc hQ12 hQ1P hQ2P; rw [Finset.mem_inter] at hx hy
      refine ⟨s(x, y), G.mem_edgeFinset.mpr hadj, fun Q hQ ↦ Finset.mem_filter.mpr
        ⟨hPsub hQ, fun v hv ↦ ?_⟩, hPc⟩
      rcases mem_pair_iff.mp (hP_eq ▸ hQ) with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2
    · rintro ⟨e, he, hsub, hPc⟩
      obtain ⟨Q₁, Q₂, hQ12, rfl, _, _, hi⟩ :=
        hP_inter he (Finset.mem_powersetCard.mpr ⟨hsub, hPc⟩)
      induction e using Sym2.ind with | _ x y =>
      rw [G.mem_edgeFinset] at he; rw [edge_toFinset_pair] at hi
      exact ⟨⟨fun Q hQ ↦ (Finset.mem_filter.mp (hsub hQ)).1, hPc⟩, Q₁, Finset.mem_insert_self _ _,
        Q₂, mem_pair_iff.mpr (Or.inr rfl), hQ12, by rw [hi, Finset.card_pair he.ne], x,
        hi ▸ Finset.mem_insert_self _ _, y, hi ▸ mem_pair_iff.mpr (Or.inr rfl), he.ne, he⟩
  have hT4_card : T4.card = G.edgeFinset.card * Nat.choose (k - 2) 2 := by
    rw [hT4_eq, Finset.card_biUnion]
    · have heach_e : ∀ e ∈ G.edgeFinset,
          ((Q4.filter fun Q ↦ ∀ v ∈ e, v ∈ Q).powersetCard 2).card = Nat.choose (k - 2) 2 := by
        intro e he; induction e using Sym2.ind with | _ a b =>
        rw [G.mem_edgeFinset] at he; change G.Adj a b at he; rw [Finset.card_powersetCard]; congr 1
        let c := hG.uniqueTrianglePartner he
        have hnbr_card : (G.neighborFinset a \ {b, c}).card = k - 2 := by
          rw [card_neighborFinset_sdiff_of_subset hreg (by simp [Finset.insert_subset_iff,
              (G.mem_neighborFinset a b).mpr he,
              (G.mem_neighborFinset a c).mpr (hG.adj_left_uniqueTrianglePartner he)]),
            Finset.card_pair (hG.adj_right_uniqueTrianglePartner he).ne]
        rw [← hnbr_card]; let eqv := hG.neighborEquivOfAdj he
        refine (Finset.card_bij (fun v (hv : v ∈ G.neighborFinset a \ {b, c}) ↦
            ({a, b, (eqv ⟨v, hv⟩).1, v} : Finset V)) ?_ ?_ ?_).symm
        · intro v hv; let w := (eqv ⟨v, hv⟩).1; have hw := (eqv ⟨v, hv⟩).2
          obtain ⟨hav, hvn⟩ := Finset.mem_sdiff.mp hv; obtain ⟨hbw, hwn⟩ := Finset.mem_sdiff.mp hw
          rw [G.mem_neighborFinset] at hav hbw; simp only [mem_pair_iff, not_or] at hvn hwn
          have hvw : G.Adj v w := (hG.neighborEquivOfAdj_eq_iff he hv hw).mp rfl
          have hQ := four_cycle_isQuadSub he.ne (Ne.symm hwn.1) hav.ne hbw.ne (Ne.symm hvn.1)
            hvw.ne.symm he hbw hvw.symm hav.symm
            (fun h ↦ hwn.2 (hG.uniqueTrianglePartner_eq he h hbw))
            (fun h ↦ hvn.2 (hG.uniqueTrianglePartner_eq he hav h))
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (isQuadSub_iff_deg_two.mp hQ).1⟩, hQ⟩,
            fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp⟩
        · intro v₁ hv₁ v₂ hv₂ hEq
          obtain ⟨hav, hvn⟩ := Finset.mem_sdiff.mp hv₁; rw [G.mem_neighborFinset] at hav
          have hw2 := (eqv ⟨v₂, hv₂⟩).2
          have hbw2 := (G.mem_neighborFinset b _).mp (Finset.mem_sdiff.mp hw2).1
          have hin : v₁ ∈ ({a, b, (eqv ⟨v₂, hv₂⟩).1, v₂} : Finset V) := hEq ▸ by simp
          rcases (by simpa using hin :
              v₁ = a ∨ v₁ = b ∨ v₁ = (eqv ⟨v₂, hv₂⟩).1 ∨ v₁ = v₂) with rfl | rfl | hvw2 | rfl
          · exact absurd rfl hav.ne
          · exact absurd (mem_pair_iff.mpr (Or.inl rfl)) hvn
          · exact absurd (mem_pair_iff.mpr (Or.inr (hG.uniqueTrianglePartner_eq he
              (hvw2 ▸ hav) hbw2))) (Finset.mem_sdiff.mp hw2).2
          · rfl
        · intro Q hQ; obtain ⟨hQ4, hSab⟩ := Finset.mem_filter.mp hQ
          obtain ⟨x, y, w, hxQ, hyQ, hwQ, _, hxy, _, _, ha_w, _,
            hQ_eq, hnb_a, hax, hay, hwx, hwy, hnxy, hnaw⟩ :=
            quad_structure (Finset.mem_filter.mp hQ4).2 (hSab a (Sym2.mem_mk_left a b))
          have hb_nb : b ∈ Q.filter (G.Adj a ·) :=
            Finset.mem_filter.mpr ⟨hSab b (Sym2.mem_mk_right a b), he⟩
          obtain ⟨v, _, _, hQ_eq', hav, hbw, hvw, hnbv, hvb⟩ : ∃ v : V, v ∈ Q ∧ w ∈ Q ∧
              Q = {a, b, w, v} ∧ G.Adj a v ∧ G.Adj b w ∧ G.Adj v w ∧ ¬ G.Adj b v ∧ v ≠ b := by
            rcases mem_pair_iff.mp (hnb_a ▸ hb_nb) with rfl | rfl
            · exact ⟨y, hyQ, hwQ, by ext z; rw [hQ_eq]; simp; tauto,
                hay, hwx.symm, hwy.symm, hnxy, hxy.symm⟩
            · exact ⟨x, hxQ, hwQ, by ext z; rw [hQ_eq]; simp; tauto,
                hax, hwy.symm, hwx.symm, mt (·.symm) hnxy, hxy⟩
          have hv : v ∈ G.neighborFinset a \ {b, c} := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset a v).mpr hav, fun hm ↦ by
              rcases mem_pair_iff.mp hm with rfl | rfl <;>
                [exact hvb rfl; exact hnbv (hG.adj_right_uniqueTrianglePartner he)]⟩
          have hw : w ∈ G.neighborFinset b \ {a, c} := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset b w).mpr hbw, fun hm ↦ by
              rcases mem_pair_iff.mp hm with rfl | rfl <;>
                [exact ha_w rfl; exact hnaw (hG.adj_left_uniqueTrianglePartner he)]⟩
          exact ⟨v, hv, by rw [(hG.neighborEquivOfAdj_eq_iff he hv hw).mpr hvw, hQ_eq']⟩
      rw [Finset.sum_congr rfl heach_e, Finset.sum_const, smul_eq_mul]
    · intro e₁ he₁ e₂ he₂ hne; refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
      obtain ⟨Q₁, Q₂, hQ12, rfl, _, _, hi1⟩ := hP_inter he₁ h1
      obtain ⟨Q₁', Q₂', _, hEq, _, _, hi2⟩ := hP_inter he₂ h2
      have hsame : Q₁ ∩ Q₂ = Q₁' ∩ Q₂' := by
        have hL : ({Q₁, Q₂} : Finset _) ⊆ {Q₁', Q₂'} := hEq ▸ Finset.Subset.rfl
        have h1' := mem_pair_iff.mp (hL (Finset.mem_insert_self Q₁ {Q₂}))
        have h2' := mem_pair_iff.mp (hL (mem_pair_iff.mpr (Or.inr rfl)))
        rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
          first | rfl | exact Finset.inter_comm _ _ | exact absurd rfl hQ12
      rw [Finset.mem_coe, G.mem_edgeFinset] at he₁
      exact hne (eq_of_toFinset_eq_of_not_isDiag
        (by induction e₁ using Sym2.ind; exact Sym2.mk_isDiag_iff.not.mpr he₁.ne)
        (hi1.symm.trans (hsame.trans hi2)))
  have hlc := hG.isUpperTriQuad.localRelCount_four_eq
  have hrel4_real : 3 * (fig6Count G 0 : ℝ) + (fig6Count G 3 : ℝ) + (fig6Count G 8 : ℝ) =
      (T4.card : ℝ) := by exact_mod_cast (by rw [← hlc, hrel4])
  have hT4_real : (T4.card : ℝ) = (G.edgeFinset.card : ℝ) * (Nat.choose (k - 2) 2 : ℝ) := by
    exact_mod_cast hT4_card
  have he := two_mul_card_edgeFinset_real hreg
  have hc := two_mul_choose_sub_two_real (by omega : 3 ≤ k)
  calc 3 * (fig6Count G 0 : ℝ) + (fig6Count G 3 : ℝ) + (fig6Count G 8 : ℝ)
      = (1 / 4 : ℝ) * ((2 * (G.edgeFinset.card : ℝ)) * (2 * (Nat.choose (k - 2) 2 : ℝ))) := by
        rw [hrel4_real, hT4_real]; ring
    _ = (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
        rw [he, hc]; ring

/-- Double-counting identity for `fig6Count G 0 + fig6Count G 2 + fig6Count G 4 + fig6Count G 13`
via vertex-disjoint pairs of triangles. -/
theorem IsUniqueTriangleQuad.fig6Count_zero_add_two_add_four_add_thirteen_real {V : Type*}
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (fig6Count G 0 : ℝ) + (fig6Count G 2 : ℝ) + (fig6Count G 4 : ℝ) + (fig6Count G 13 : ℝ) =
      (1 / 12 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) *
          ((Fintype.card V : ℝ) * (k : ℝ) / 6 - 1) -
        (1 / 8 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;>
      [simp [hz, hn]; (simp [hz, hn]; norm_num)]
  let T3 := (Finset.univ : Finset V).powersetCard 3 |>.filter (isTriSub G)
  let disjPred (P : Finset (Finset V)) : Prop := ∃ T₁ ∈ P, ∃ T₂ ∈ P, T₁ ≠ T₂ ∧ Disjoint T₁ T₂
  let T5 := (T3.powersetCard 2).filter disjPred
  have hrel5 : localRelCount 5 G = T5.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    simp_rw [show ∀ S : Finset V, (S.powersetCard 3).filter (isTriSub G) = T3.filter (· ⊆ S) by
      intro S; ext T; simp [T3, Finset.mem_filter, Finset.mem_powersetCard]; tauto]
    refine sum_pair_fiber_card T3 disjPred fun P hP ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hP
    obtain ⟨⟨hPsub, hPc⟩, T₁, hT1P, T₂, hT2P, hT12, hdisj⟩ := hP
    rw [show P.biUnion id = T₁ ∪ T₂ by rw [eq_pair_of_card_two hPc hT12 hT1P hT2P]; simp,
      Finset.card_union_of_disjoint hdisj,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub hT1P)).1).2,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub hT2P)).1).2]
  have htri_no2 : ∀ {T₁ T₂ : Finset V} {x y : V}, T₁ ∈ T3 → T₂ ∈ T3 → T₁ ≠ T₂ → x ≠ y →
      x ∈ T₁ → x ∈ T₂ → y ∈ T₁ → y ∈ T₂ → False := fun hT1 hT2 hne hxy hx1 hx2 hy1 hy2 ↦ by
    have hT1f := Finset.mem_filter.mp hT1; have hT2f := Finset.mem_filter.mp hT2
    obtain ⟨_, _, hu⟩ := (isUniqueTriangleQuad_iff_unique_induced.mp hG).1
      ((isTriSub_iff_all_adj.mp hT1f.2).2 _ hx1 _ hy1 hxy)
    exact hne ((hu _ ⟨hx1, hy1, isTriSub_iff_iso_cycleThree.mp hT1f.2⟩).trans
      (hu _ ⟨hx2, hy2, isTriSub_iff_iso_cycleThree.mp hT2f.2⟩).symm)
  let I5 := Finset.univ.biUnion fun v : V ↦ (T3.filter fun T ↦ v ∈ T).powersetCard 2
  have hpart : T5.card + I5.card = Nat.choose (polyCount G 3) 2 := by
    have hunion : T5 ∪ I5 = T3.powersetCard 2 := by
      ext P; simp only [T5, disjPred, I5, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨fun hP ↦ ?_, fun ⟨hPsub, hPc⟩ ↦ ?_⟩
      · rcases hP with ⟨h, _⟩ | ⟨_, hsub, hPc⟩
        · exact h
        · exact ⟨fun T hT ↦ (Finset.mem_filter.mp (hsub hT)).1, hPc⟩
      · obtain ⟨T₁, T₂, hT12, rfl⟩ := Finset.card_eq_two.mp hPc
        by_cases hdisj : Disjoint T₁ T₂
        · exact Or.inl ⟨⟨hPsub, hPc⟩, T₁, Finset.mem_insert_self _ _, T₂,
            mem_pair_iff.mpr (Or.inr rfl), hT12, hdisj⟩
        · obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hdisj
          exact Or.inr ⟨v, fun T hT ↦ Finset.mem_filter.mpr
            ⟨hPsub hT, by rcases mem_pair_iff.mp hT with rfl | rfl <;> assumption⟩, hPc⟩
    have hdisj_TI : Disjoint T5 I5 := Finset.disjoint_left.mpr fun P h1 h2 ↦ by
      simp only [T5, disjPred, I5, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_powersetCard] at h1 h2
      obtain ⟨_, T₁, hT1P, T₂, hT2P, _, hdisj⟩ := h1; obtain ⟨v, _, hsub, _⟩ := h2
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp (hsub hT1P)).2 (Finset.mem_filter.mp (hsub hT2P)).2
    rw [← Finset.card_union_of_disjoint hdisj_TI, hunion, Finset.card_powersetCard,
      polyCount_three_eq_card_filter]
  have hI5_card : 8 * I5.card = Fintype.card V * k * (k - 2) := by
    dsimp only [I5]; rw [Finset.card_biUnion]
    · have heach_v : ∀ v ∈ (Finset.univ : Finset V),
          8 * ((T3.filter fun T ↦ v ∈ T).powersetCard 2).card = k * (k - 2) := fun v _ ↦ by
        let Tv := T3.filter fun T ↦ v ∈ T
        have h2Tv : 2 * Tv.card = k := by
          have hunion : G.neighborFinset v = Tv.biUnion fun T ↦ T.erase v := by
            ext x; simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_erase,
              Tv, T3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            refine ⟨fun hvx ↦ ?_, fun ⟨T, ⟨⟨_, hT⟩, hvT⟩, hxv, hxT⟩ ↦
              (isTriSub_iff_all_adj.mp hT).2 v hvT x hxT hxv.symm⟩
            let w := hG.uniqueTrianglePartner hvx
            have hvw := hG.adj_left_uniqueTrianglePartner hvx
            have hxw := hG.adj_right_uniqueTrianglePartner hvx
            have hc3 : ({v, x, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem
                (by rw [mem_pair_iff, not_or]; exact ⟨hvx.ne, hvw.ne⟩), Finset.card_pair hxw.ne]
            refine ⟨{v, x, w}, ⟨⟨hc3, isTriSub_iff_all_adj.mpr ⟨hc3, fun a ha b hb hab ↦ ?_⟩⟩,
              by simp⟩, hvx.ne.symm, by simp⟩
            have ha' : a = v ∨ a = x ∨ a = w := by simpa using ha
            have hb' : b = v ∨ b = x ∨ b = w := by simpa using hb
            rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
              first | exact absurd rfl hab | exact hvx | exact hvx.symm |
                exact hvw | exact hvw.symm | exact hxw | exact hxw.symm
          have hdisj_Tv : (Tv : Set (Finset V)).PairwiseDisjoint (fun T ↦ T.erase v) :=
            fun T₁ hT1 T₂ hT2 hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
              simp only [Tv, Finset.mem_coe, Finset.mem_filter] at hT1 hT2
              exact htri_no2 hT1.1 hT2.1 hne (Finset.mem_erase.mp hx1).1.symm
                hT1.2 hT2.2 (Finset.mem_erase.mp hx1).2 (Finset.mem_erase.mp hx2).2
          have hsum_k : k = ∑ T ∈ Tv, (T.erase v).card := by
            rw [← hreg v, ← G.card_neighborFinset_eq_degree, hunion, Finset.card_biUnion hdisj_Tv]
          rw [hsum_k, Finset.sum_congr rfl fun T hT ↦ by
            simp only [Tv, T3, Finset.mem_filter, Finset.mem_powersetCard] at hT
            rw [Finset.card_erase_of_mem hT.2, hT.1.1.2], Finset.sum_const, smul_eq_mul, mul_comm]
        rw [Finset.card_powersetCard]
        calc 8 * Nat.choose Tv.card 2 = 4 * (Tv.card * (Tv.card - 1)) := by
              rw [← two_mul_choose_two]; ring
          _ = (2 * Tv.card) * (2 * Tv.card - 2) := by
              have h1 : 1 ≤ Tv.card := by omega
              zify [h1, show 2 ≤ 2 * Tv.card by omega]; ring
          _ = k * (k - 2) := by rw [h2Tv]
      calc 8 * ∑ v : V, ((T3.filter fun T ↦ v ∈ T).powersetCard 2).card
          = ∑ v : V, 8 * ((T3.filter fun T ↦ v ∈ T).powersetCard 2).card := Finset.mul_sum _ _ _
        _ = Fintype.card V * k * (k - 2) := by
            rw [Finset.sum_congr rfl heach_v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    · intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
      simp only [Finset.mem_powersetCard] at h1 h2
      obtain ⟨T₁, T₂, hT12, rfl⟩ := Finset.card_eq_two.mp h1.2
      have h1f := Finset.mem_filter.mp (h1.1 (Finset.mem_insert_self T₁ {T₂}))
      have h2f := Finset.mem_filter.mp (h1.1 (mem_pair_iff.mpr (Or.inr rfl)))
      have h1f' := Finset.mem_filter.mp (h2.1 (Finset.mem_insert_self T₁ {T₂}))
      have h2f' := Finset.mem_filter.mp (h2.1 (mem_pair_iff.mpr (Or.inr rfl)))
      exact htri_no2 h1f.1 h2f.1 hT12 hne h1f.2 h2f.2 h1f'.2 h2f'.2
  have hp3_pos : 1 ≤ polyCount G 3 := by
    have h6p := hG.six_mul_polyCount_three hreg; have h2n := hG.two_mul_card_eq_sq_add_two hreg
    nlinarith
  have hT5_real : (T5.card : ℝ) + (I5.card : ℝ) = (Nat.choose (polyCount G 3) 2 : ℝ) := by
    exact_mod_cast hpart
  have hch_real : (Nat.choose (polyCount G 3) 2 : ℝ) = (1 / 12 : ℝ) * (Fintype.card V : ℝ) *
      (k : ℝ) * ((Fintype.card V : ℝ) * (k : ℝ) / 6 - 1) := by
    have h2c := two_mul_choose_two_real hp3_pos
    rw [show (Nat.choose (polyCount G 3) 2 : ℝ) = (2 * (Nat.choose (polyCount G 3) 2 : ℝ)) / 2
      by ring, h2c, hG.polyCount_three_real hreg]; ring
  have hI5_real : ((8 * I5.card : ℕ) : ℝ) = ((Fintype.card V * k * (k - 2) : ℕ) : ℝ) := by
    exact_mod_cast hI5_card
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)] at hI5_real; push_cast at hI5_real
  have hlc := hG.isUpperTriQuad.localRelCount_five_eq
  have hsum5 : (fig6Count G 0 : ℝ) + (fig6Count G 2 : ℝ) +
      (fig6Count G 4 : ℝ) + (fig6Count G 13 : ℝ) = (T5.card : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel5])
  linarith

/-- Double-counting identity pairing induced `4`-cycles with vertex-disjoint edges. -/
theorem IsUniqueTriangleQuad.fig6Count_rel7_real {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    3 * (fig6Count G 0 : ℝ) + 2 * (fig6Count G 3 : ℝ) + (fig6Count G 5 : ℝ) +
        (fig6Count G 6 : ℝ) + 2 * (fig6Count G 8 : ℝ) + (fig6Count G 9 : ℝ) +
        (fig6Count G 10 : ℝ) + (fig6Count G 12 : ℝ) =
      (1 / 8 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
        ((Fintype.card V : ℝ) * (k : ℝ) / 2 - 4 * (k : ℝ) + 4) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let Q4 := (Finset.univ : Finset V).powersetCard 4 |>.filter (isQuadSub G)
  let T6 := Q4.biUnion fun Q ↦
    (G.edgeFinset.filter fun e ↦ Disjoint e.toFinset Q).image fun e ↦ (Q, e)
  have hrel6 : localRelCount 6 G = T6.card := by
    rw [localRelCount_def]
    let F6' (S : Finset V) : Finset (Finset V × Sym2 V) :=
      ((S.powersetCard 4).filter (isQuadSub G)).biUnion fun Q ↦
        (G.edgeFinset.filter fun e ↦ e.toFinset = S \ Q).image fun e ↦ (Q, e)
    have hF6_eq : ∀ S ∈ (Finset.univ : Finset V).powersetCard 6,
        localRelSetCard 6 G S = (F6' S).card := by
      intro S hS; rw [localRelSetCard_def]; dsimp only; rw [Finset.mem_powersetCard] at hS
      refine (Finset.card_bij (fun (p : Finset V × Sym2 V) _ ↦ p.1) ?_ ?_ ?_).symm
      · rintro ⟨Q, e⟩ hp
        simp only [F6', Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_powersetCard, Prod.mk.injEq] at hp
        obtain ⟨Q', ⟨hQS, hQ'⟩, e', ⟨he'E, he'd⟩, rfl, rfl⟩ := hp
        induction e' using Sym2.ind with | _ u v =>
        rw [G.mem_edgeFinset] at he'E; simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨hQS, hQ'⟩, u, he'd ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v),
          v, he'd ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v), he'E.ne, he'E⟩
      · rintro ⟨Q₁, e₁⟩ h1 ⟨Q₂, e₂⟩ h2 hQeq; dsimp only at hQeq; subst hQeq
        simp only [F6', Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Prod.mk.injEq] at h1 h2
        obtain ⟨_, _, e₁', ⟨he1E, he1d⟩, hq1, hEq1⟩ := h1
        obtain ⟨_, _, e₂', ⟨_, he2d⟩, hq2, hEq2⟩ := h2
        rw [hEq1] at he1E he1d; rw [hEq2] at he2d; rw [hq1] at he1d; rw [hq2] at he2d
        induction e₁ using Sym2.ind with | _ u v =>
        exact Prod.ext rfl (eq_of_toFinset_eq_of_not_isDiag
          (Sym2.mk_isDiag_iff.not.mpr (G.mem_edgeFinset.mp he1E).ne) (he1d.trans he2d.symm))
      · intro Q hQ; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ
        obtain ⟨⟨⟨hQS, hc4⟩, hQsub⟩, u, hu, v, hv, huv, huv_adj⟩ := hQ
        have he_diff : s(u, v).toFinset = S \ Q := Finset.eq_of_subset_of_card_le
          (by rw [edge_toFinset_pair]; simp [Finset.insert_subset_iff, hu, hv])
          (by rw [Finset.card_sdiff_of_subset hQS, hS.2, hc4, edge_toFinset_pair,
            Finset.card_pair huv])
        exact ⟨(Q, s(u, v)), Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hQS, hc4⟩, hQsub⟩, Finset.mem_image.mpr
            ⟨s(u, v), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv_adj, he_diff⟩, rfl⟩⟩, rfl⟩
    refine (Finset.sum_congr rfl hF6_eq).trans (sum_biUnion_fiber_eq 4 (isQuadSub G) _ _
      (fun p ↦ p.1 ∪ p.2.toFinset) (fun S _ Q _ e he ↦ ?_) fun Q hQ e he ↦ ?_)
    · rw [Finset.mem_filter] at he
      exact ⟨Finset.mem_filter.mpr ⟨he.1, he.2 ▸ disjoint_sdiff_self_left⟩,
        by rw [he.2, Finset.union_sdiff_of_subset
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ‹_›).1).1]⟩
    · have hc4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
      rw [Finset.mem_filter] at he; have heE := he.1; induction e using Sym2.ind with | _ u v =>
      rw [G.mem_edgeFinset] at heE
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint he.2.symm, hc4, edge_toFinset_pair,
          Finset.card_pair heE.ne]⟩, Finset.subset_union_left,
        Finset.mem_filter.mpr ⟨he.1, (Finset.union_sdiff_cancel_left he.2.symm).symm⟩⟩
  have hdisj_each : ∀ Q ∈ Q4,
      (G.edgeFinset.filter fun e ↦ Disjoint e.toFinset Q).card + (4 * (k - 2) + 4) =
        G.edgeFinset.card := by
    intro Q hQ; have hQ' := (Finset.mem_filter.mp hQ).2
    have hc4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨a, c, d, ha, hc, hd, hab, hac, had, hbc, hbd, hcd, hQ_eq, _,
      hba, hbc_adj, hda, hdc, hnac, hnbd⟩ := quad_structure hQ' hb
    let Ec := Q.biUnion fun u ↦ (G.neighborFinset u \ Q).image fun v ↦ s(u, v)
    let Ei : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, d), s(d, a)}
    have hEc_card : Ec.card = 4 * (k - 2) := by
      rw [Finset.card_biUnion fun u₁ hu1 u₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        simp only [Finset.mem_image, Finset.mem_sdiff] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨v₂, hv2, hEq⟩ := h2
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hne rfl; exact hv2.2 hu1]]
      have heach : ∀ u ∈ Q, ((G.neighborFinset u \ Q).image fun v ↦ s(u, v)).card = k - 2 :=
        fun u huQ ↦ by
          rw [Finset.card_image_of_injOn fun v₁ _ v₂ hv2 hEq ↦ by
            rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · rfl
            · exact absurd ((G.mem_neighborFinset u _).mp (Finset.mem_sdiff.mp hv2).1) G.irrefl]
          have hdiff : G.neighborFinset u \ Q = G.neighborFinset u \ Q.filter (G.Adj u ·) := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_neighborFinset]; tauto
          rw [hdiff, card_neighborFinset_sdiff_of_subset hreg (fun v hv ↦
              (G.mem_neighborFinset u v).mpr (Finset.mem_filter.mp hv).2),
            (isQuadSub_iff_deg_two.mp hQ').2 u huQ]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, hc4, smul_eq_mul]
    have hEi_card : Ei.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hbd]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd, hab.symm]),
        Finset.card_pair (by simp [hcd, hac.symm])]
    have hdisj_ci : Disjoint Ec Ei := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      simp only [Ec, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff] at h1
      obtain ⟨u, _, v, hv, rfl⟩ := h1
      have hne_e : ∀ {x y : V}, x ∈ Q → y ∈ Q → s(u, v) ≠ s(x, y) := fun hx hy hEq ↦ by
        rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_right u v) with rfl | rfl <;>
          [exact hv.2 hx; exact hv.2 hy]
      simp only [Ei, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h | h <;>
        [exact hne_e ha hb h; exact hne_e hb hc h; exact hne_e hc hd h; exact hne_e hd ha h]
    have hnd_eq : G.edgeFinset.filter (fun e ↦ ¬ Disjoint e.toFinset Q) = Ec ∪ Ei := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_filter, G.mem_edgeFinset, Finset.not_disjoint_iff,
        Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_union, Ec, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset, Ei, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨huv, w, hw_eq | hw_eq, hwQ⟩
        · rw [hw_eq] at hwQ; by_cases hvQ : v ∈ Q
          · exact Or.inr (quad_adj_mem hQ_eq hnac hnbd hwQ hvQ huv)
          · exact Or.inl ⟨u, hwQ, v, ⟨huv, hvQ⟩, rfl⟩
        · rw [hw_eq] at hwQ; by_cases huQ : u ∈ Q
          · exact Or.inr (quad_adj_mem hQ_eq hnac hnbd huQ hwQ huv)
          · exact Or.inl ⟨v, hwQ, u, ⟨huv.symm, huQ⟩, Sym2.eq_swap⟩
      · rintro (⟨x, hxQ, y, ⟨hxy, _⟩, hEq⟩ | h)
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact ⟨hxy, x, Or.inl rfl, hxQ⟩; exact ⟨hxy.symm, x, Or.inr rfl, hxQ⟩]
        · have hof : ∀ {x y : V}, x ∈ Q → G.Adj x y → s(u, v) = s(x, y) →
              G.Adj u v ∧ ∃ w, (w = u ∨ w = v) ∧ w ∈ Q := fun hx hxy hEq ↦ by
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact ⟨hxy, u, Or.inl rfl, hx⟩; exact ⟨hxy.symm, v, Or.inr rfl, hx⟩]
          rcases h with h | h | h | h <;> [exact hof ha hba.symm h;
            exact hof hb hbc_adj h; exact hof hc hdc.symm h; exact hof hd hda h]
    have hsum := G.edgeFinset.card_filter_add_card_filter_not (fun e ↦ Disjoint e.toFinset Q)
    rw [hnd_eq, Finset.card_union_of_disjoint hdisj_ci, hEc_card, hEi_card] at hsum; exact hsum
  have hT6_nat : T6.card + polyCount G 4 * (4 * (k - 2) + 4) =
      polyCount G 4 * G.edgeFinset.card := by
    have hT6_sum : T6.card =
        ∑ Q ∈ Q4, (G.edgeFinset.filter fun e ↦ Disjoint e.toFinset Q).card := by
      dsimp only [T6]
      rw [Finset.card_biUnion (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl)]
      exact Finset.sum_congr rfl fun Q _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    calc T6.card + polyCount G 4 * (4 * (k - 2) + 4)
        = (∑ Q ∈ Q4, (G.edgeFinset.filter fun e ↦ Disjoint e.toFinset Q).card) +
            ∑ _Q ∈ Q4, (4 * (k - 2) + 4) := by
          rw [hT6_sum, polyCount_four_eq_card_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ Q ∈ Q4, ((G.edgeFinset.filter fun e ↦ Disjoint e.toFinset Q).card +
            (4 * (k - 2) + 4)) := Finset.sum_add_distrib.symm
      _ = ∑ _Q ∈ Q4, G.edgeFinset.card := Finset.sum_congr rfl hdisj_each
      _ = polyCount G 4 * G.edgeFinset.card := by
          rw [Finset.sum_const, smul_eq_mul, polyCount_four_eq_card_filter]
  have hT6_real : (T6.card : ℝ) + (polyCount G 4 : ℝ) * (4 * ((k : ℝ) - 2) + 4) =
      (polyCount G 4 : ℝ) * (G.edgeFinset.card : ℝ) := by
    have hr := congrArg (Nat.cast (R := ℝ)) hT6_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)] at hr
    push_cast at hr; exact hr
  have hedges2 := two_mul_card_edgeFinset_real hreg
  have hlc := hG.isUpperTriQuad.localRelCount_six_eq
  have hrel6_real : 3 * (fig6Count G 0 : ℝ) + 2 * (fig6Count G 3 : ℝ) + (fig6Count G 5 : ℝ) +
      (fig6Count G 6 : ℝ) + 2 * (fig6Count G 8 : ℝ) + (fig6Count G 9 : ℝ) +
      (fig6Count G 10 : ℝ) + (fig6Count G 12 : ℝ) = (T6.card : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel6])
  have hp4 := hG.polyCount_four_real hreg
  have hedges' : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) / 2 := by linarith
  rw [hrel6_real]
  linarith [show (polyCount G 4 : ℝ) * (G.edgeFinset.card : ℝ) -
      (polyCount G 4 : ℝ) * (4 * ((k : ℝ) - 2) + 4) =
    (1 / 8 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
      ((Fintype.card V : ℝ) * (k : ℝ) / 2 - 4 * (k : ℝ) + 4) by rw [hp4, hedges']; ring]

end Prop5Relations

/-! ### 4. Eliminations and Reduction of $p_6$ to $c_6$ and $n_3$ -/

section Eliminations

/-- Linear identity `fig6Count G 3 = 2 * fig6Count G 2`. -/
theorem IsUniqueTriangleQuad.fig6Count_three_eq_two_mul_fig6Count_two {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (fig6Count G 3 : ℝ) = 2 * (fig6Count G 2 : ℝ) := by
  linarith [hG.six_mul_fig6Count_zero_add_three_real hreg,
    hG.three_mul_fig6Count_zero_add_two_real hreg]

/-- Formula for `fig6Count G 8` in terms of `n`, `k`, and `fig6Count G 3`. -/
theorem IsUniqueTriangleQuad.fig6Count_eight_real {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (fig6Count G 8 : ℝ) =
      (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) -
        (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) -
        (fig6Count G 3 : ℝ) / 2 := by
  linarith [hG.six_mul_fig6Count_zero_add_three_real hreg,
    hG.three_mul_fig6Count_zero_add_three_add_eight_real hreg]

/-- Exact expression for the hexagon count `polyCount G 6` in terms of the characteristic
polynomial coefficient, edge-triple counts, `n`, `k`, and `fig6Count G 2`. -/
theorem IsUniqueTriangleQuad.polyCount_six_eq_charpoly_add_fig6Count_two
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (h6 : 6 ≤ Fintype.card V) :
    (polyCount G 6 : ℝ) =
      -((1 / 2 : ℝ) * ((G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - 6) +
          (Nat.choose G.edgeFinset.card 3 : ℝ) -
          ((edgeTriplesOnLeFour G).card : ℝ) - ((edgeTriplesOnFive G).card : ℝ)) -
        (1 / 8 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) *
          ((Fintype.card V : ℝ) * (k : ℝ) / 2 - 4 * (k : ℝ) + 4) -
        (1 / 6 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) *
          ((Fintype.card V : ℝ) * (k : ℝ) / 6 - 1) +
        (3 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) +
        (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 4) +
        (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) +
      (fig6Count G 2 : ℝ) := by
  have hp6 : (polyCount G 6 : ℝ) = (fig6Count G 11 : ℝ) := by
    exact_mod_cast (fig6Count_eleven_eq_polyCount_six G).symm
  rw [hp6]
  linarith [hG.isUpperTriQuad.coeff_charpoly_six_add_choose_edges_three h6,
    hG.fig6Count_one_real hreg, hG.fig6Count_three_add_seven_real hreg,
    hG.six_mul_fig6Count_zero_add_three_real hreg,
    hG.three_mul_fig6Count_zero_add_two_real hreg,
    hG.three_mul_fig6Count_zero_add_three_add_eight_real hreg,
    hG.fig6Count_zero_add_two_add_four_add_thirteen_real hreg,
    hG.fig6Count_rel7_real hreg, hG.fig6Count_three_eq_two_mul_fig6Count_two hreg]

end Eliminations

end Papers.arxiv_2409_10620
