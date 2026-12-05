module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Nana Kumbhar, B. N. Waphare,
   "Strong zero-divisor graph of p.q.-Baer $*$-rings", arXiv:2408.05949,
   https://arxiv.org/abs/2408.05949. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Preorder.Chain
public import Papers.arxiv_2408_05949.ComplementConnected

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_05949.PQBaerCutVertices

/-!
# Invariants and Complementability of Complement Strong Zero-Divisor Graphs

This module formalizes under standard Lean axioms the second half of Section 4 (`main.tex`,
lines 464–536) of `arXiv:2408.05949` (*Strong zero-divisor graph of p.q.-Baer $*$-rings*, by Anil
Khairnar, Nana Kumbhar, and B. N. Waphare), determining the girth and diameter of $\Gamma_s^*(R)$
and $\Gamma_s^*(R)^c$ and characterizing when $\Gamma_s^*(R)^c$ is complemented.

## Main declarations

* `egirth_compl_eq_three_iff_of_centralProjections_eq_four`,
  `egirth_compl_eq_top_iff_of_centralProjections_eq_four`,
  `egirth_compl_eq_three_iff_of_card_centralProjections_eq_four`,
  `egirth_compl_mem_three_or_top_of_not_connected`, `egirth_compl_mem_pair_of_not_connected`:
  Girth dichotomy $\mathrm{gr}(\Gamma_s^*(R)^c) \in \{3, \infty\}$ when $\Gamma_s^*(R)^c$ is
  disconnected and exact characterization via $|C_e|$ and $|C_{1-e}|$ when $|CP(R)| = 4$.
* `adj_iff_centralCover_eq_one_sub_of_cliqueFree_three`: In triangle-free $\Gamma_s^*(R)$,
  $a \sim b \leftrightarrow C(a) = 1 - C(b)$.
* `egirth_eq_three_tfae`, `egirth_eq_three_extended_tfae`,
  `egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections`,
  `egirth_eq_three_iff_exists_three_chain`, `egirth_eq_three_iff_exists_chain_card_three`,
  `egirth_eq_four_iff`, `girth_eq_four_iff`: Characterizations of $\mathrm{gr}(\Gamma_s^*(R)) = 3$
  and $\mathrm{gr}(\Gamma_s^*(R)) = 4$.
* `ediam_eq_two_and_egirth_eq_three_of_compl_connected`,
  `diam_eq_two_and_girth_eq_three_of_compl_connected`: Diameter $2$ and girth $3$ of connected
  $\Gamma_s^*(R)^c$.
* `not_isComplementedGraph_compl_of_connected`, `strongZeroDivisorGraphIsoOfStarRingEquiv`,
  `isComplementedGraph_compl_zmod_three_prod`,
  `isComplementedGraph_compl_iff_starRingEquiv_zmod_three_prod`: Non-complementability of
  connected $\Gamma_s^*(R)^c$ and equivalence between complementability of $\Gamma_s^*(R)^c$ (with
  some $a \neq C(a)$) and $R \cong \mathbb{Z}_3 \times \mathbb{Z}_3$.
* `nonvacuity_noncomm_pqBaer_complement_connected`, `nonvacuity_thm4_14_zmod_three_prod`: Joint
  non-vacuity witnesses on $M_2(\mathbb{Z}_6) \times \mathbb{Z}_2$ and
  $\mathbb{Z}_3 \times \mathbb{Z}_3$.

## Source correspondence

* Proposition 4.9 (`main.tex`, lines 464–471):
  `egirth_compl_eq_three_iff_of_centralProjections_eq_four`,
  `egirth_compl_eq_top_iff_of_centralProjections_eq_four`,
  `egirth_compl_eq_three_iff_of_card_centralProjections_eq_four`,
  `egirth_compl_mem_three_or_top_of_not_connected`, `egirth_compl_mem_pair_of_not_connected`.
* Lemma 4.10 (`\label{lm4}`, `main.tex`, lines 473–480):
  `adj_iff_centralCover_eq_one_sub_of_cliqueFree_three`.
* Theorem 4.11 (`\label{thm10}`, `main.tex`, lines 482–493, citing `[NMK1, Theorem 3.2]`):
  `egirth_eq_three_tfae`, `egirth_eq_three_extended_tfae`,
  `egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections`,
  `exists_orthogonal_nontrivial_centralProjections_iff_exists_three_chain`,
  `exists_three_chain_centralProjections_iff_exists_chain_card_three`,
  `egirth_eq_three_iff_exists_three_chain`, `egirth_eq_three_iff_exists_chain_card_three`,
  `egirth_eq_four_iff`, `girth_eq_four_iff`.
* Theorem 4.12 (`\label{thm11}`, `main.tex`, lines 497–511):
  `ediam_compl_eq_two_of_connected`, `diam_compl_eq_two_of_connected`,
  `egirth_compl_eq_three_of_connected`, `girth_compl_eq_three_of_connected`,
  `ediam_eq_two_and_egirth_eq_three_of_compl_connected`,
  `diam_eq_two_and_girth_eq_three_of_compl_connected`.
* Lemma 4.13 (`\label{lm5}`, `main.tex`, lines 518–527):
  `not_isComplementedGraph_compl_of_connected`.
* Theorem 4.14 (`main.tex`, lines 529–535):
  `strongZeroDivisorGraphIsoOfStarRingEquiv`, `strongZeroDivisorSet_zmod_three_prod`,
  `isComplementedGraph_compl_zmod_three_prod`,
  `isComplementedGraph_compl_of_starRingEquiv_zmod_three_prod`,
  `isComplementedGraph_compl_iff_starRingEquiv_zmod_three_prod`.
-/

public section

namespace Papers.arxiv_2408_05949

/-! ### 1. Private Graph, Girth, and Cardinality Helpers -/

section PrivateHelpers

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := @fun x y ↦ by
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, f.toEquiv.injective.ne_iff]
    exact and_congr_right fun _ ↦ not_congr f.map_rel_iff

private lemma isComplementedGraph_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : IsComplementedGraph G ↔ IsComplementedGraph H := by
  have horth : ∀ a b : V, IsOrthogonalVerts G a b ↔ IsOrthogonalVerts H (f a) (f b) := fun a b ↦ by
    rw [isOrthogonalVerts_iff, isOrthogonalVerts_iff, ← f.map_rel_iff]
    refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
    · exact h (f.symm c) ⟨by simpa using f.symm.map_rel_iff.mpr hc.1,
        by simpa using f.symm.map_rel_iff.mpr hc.2⟩
    · exact h (f c) ⟨f.map_rel_iff.mpr hc.1, f.map_rel_iff.mpr hc.2⟩
  rw [isComplementedGraph_iff, isComplementedGraph_iff]
  exact ⟨fun h y ↦ by
      obtain ⟨b, hb⟩ := h (f.symm y); exact ⟨f b, by simpa using (horth (f.symm y) b).mp hb⟩,
    fun h a ↦ by
      obtain ⟨d, hd⟩ := h (f a); exact ⟨f.symm d, (horth a (f.symm d)).mpr (by simpa using hd)⟩⟩

private lemma not_cliqueFree_three_of_adj_triple {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : ¬ G.CliqueFree 3 := by
  classical
  exact (G.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩).not_cliqueFree

private lemma egirth_eq_three_iff_not_cliqueFree_three {V : Type*} {G : SimpleGraph V} :
    G.egirth = 3 ↔ ¬ G.CliqueFree 3 := by
  constructor
  · intro heg
    have hnacyc : ¬ G.IsAcyclic := by rw [← G.egirth_eq_top, heg]; decide
    obtain ⟨u, w, hw, hlen⟩ := G.exists_egirth_eq_length.mpr hnacyc
    have hlen3 : w.length = 3 := Nat.cast_injective (R := ℕ∞) (hlen.symm.trans heg)
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨u, w, hw, hlen3⟩
    exact hs.not_cliqueFree
  · intro hncf
    have hex : ∃ s : Finset V, G.IsNClique 3 s := by
      by_contra hall; exact hncf fun s hs ↦ hall ⟨s, hs⟩
    obtain ⟨u, w, hw, hlen⟩ := G.is3Clique_iff_exists_cycle_length_three.mp hex
    exact le_antisymm (hw.egirth_le_length.trans (by simp [hlen])) G.three_le_egirth

private lemma girth_eq_iff_egirth_eq_of_ne_zero {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : n ≠ 0) : G.girth = n ↔ G.egirth = n := by
  refine ⟨fun hg ↦ ?_, fun he ↦ ?_⟩
  · have htop : G.egirth ≠ ⊤ := G.egirth_eq_top.not.mpr fun ha ↦ hn (hg ▸ ha.girth_eq_zero)
    exact (ENat.natCast_toNat htop) ▸ congrArg Nat.cast hg
  · change G.egirth.toNat = n; rw [he]; exact ENat.toNat_natCast n

private lemma isCycle_four_of_adj {V : Type*} {G : SimpleGraph V} {u₁ u₂ u₃ u₄ : V}
    (h13 : u₁ ≠ u₃) (h24 : u₂ ≠ u₄)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁) :
    (SimpleGraph.Walk.cons h12 (.cons h23 (.cons h34 (.cons h41 .nil)))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨⟨⟨.nil, by simp [h41.ne]⟩, by simp [h34.ne, h13.symm]⟩,
      by simp [h23.ne, h24, h12.ne.symm]⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, Sym2.eq_iff, or_false, not_or]
    exact ⟨⟨fun h ↦ h12.ne h.1, fun h ↦ h13 h.1⟩, ⟨fun h ↦ h13 h.1, fun h ↦ h23.ne h.2⟩,
      ⟨fun h ↦ h12.ne h.2.symm, fun h ↦ h24 h.2⟩⟩

private lemma exists_three_ne_of_three_le_enatCard {α : Type*} (h : 3 ≤ ENat.card α) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  have _ : Nontrivial α := (ENat.one_lt_card_iff_nontrivial α).mp (lt_of_lt_of_le (by decide) h)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hex : ∃ z : α, z ≠ x ∧ z ≠ y := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun z : α ↦ decide (z = x)) := fun a b hab ↦ by
      by_cases ha : a = x <;> by_cases hb : b = x
      · exact ha.trans hb.symm
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · exact (hall a ha).trans (hall b hb).symm
    have hle := ENat.card_le_card_of_injective hinj
    rw [show ENat.card Bool = 2 by simp] at hle; exact absurd (h.trans hle) (by decide)
  obtain ⟨z, hzx, hzy⟩ := hex; exact ⟨x, y, z, hxy, hzx.symm, hzy.symm⟩

private lemma three_le_enatCard_of_three_ne {α : Type*} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ ENat.card α := by
  let f : Fin 3 → α := ![x, y, z]
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm] at hij ⊢
  have hle := ENat.card_le_card_of_injective hf
  rwa [show ENat.card (Fin 3) = 3 by simp] at hle

private lemma add_ne_zero_of_isCentralProjection {R : Type*} [Ring R] [StarRing R] {e f : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (hef : e * f = 0) : e + f ≠ 0 := fun h0 ↦
  he0 <| by calc
    e = e * e + e * f := by rw [he.mul_self, hef, add_zero]
    _ = e * (e + f) := (mul_add e e f).symm
    _ = 0 := by rw [h0, mul_zero]

private lemma ne_of_centralCover_ne {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]
    {a b : strongZeroDivisorSet R} (h : centralCover (a : R) ≠ centralCover (b : R)) : a ≠ b :=
  fun hab ↦ h (congrArg (centralCover ∘ Subtype.val) hab)

private lemma compl_adj_iff_centralCover_mul_ne_zero {R : Type*} [Ring R] [StarRing R]
    [IsPQBaerStarRing R] {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R)ᶜ.Adj a b ↔
      a ≠ b ∧ centralCover (a : R) * centralCover (b : R) ≠ 0 := by
  rw [SimpleGraph.compl_adj, strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]

private lemma compl_adj_iff_centralCover_eq_of_centralProjections_eq_four
    {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R] {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e}) {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R)ᶜ.Adj a b ↔
      a ≠ b ∧ centralCover (a : R) = centralCover (b : R) := by
  have hpart := (strongZeroDivisorSet_eq_union_centralCoverClass he he0 he1 hcp).1
  have hmem_a : centralCover (a : R) = e ∨ centralCover (a : R) = 1 - e := by
    simpa [mem_centralCoverClass] using (Set.ext_iff.mp hpart (a : R)).mp a.2
  have hmem_b : centralCover (b : R) = e ∨ centralCover (b : R) = 1 - e := by
    simpa [mem_centralCoverClass] using (Set.ext_iff.mp hpart (b : R)).mp b.2
  have h1e0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
  have _ : Nontrivial R := ⟨⟨e, 0, he0⟩⟩
  have h1e_ne : 1 - e ≠ e := centralProjection_one_sub_ne_self he
  rw [compl_adj_iff_centralCover_mul_ne_zero]; refine and_congr_right fun _ ↦ ?_
  rcases hmem_a with ha | ha <;> rcases hmem_b with hb | hb <;> rw [ha, hb]
  · simp [he.mul_self, he0]
  · simp [he.isStarProjection.mul_one_sub_self, h1e_ne.symm]
  · simp [he.isStarProjection.one_sub_mul_self, h1e_ne]
  · simp [he.one_sub.mul_self, h1e0]

private lemma exists_centralProjection_notMem_four {R : Type*} [Ring R] [StarRing R]
    (h6 : 6 ≤ ENat.card (centralProjections R)) (x y : R) :
    ∃ f : R, IsCentralProjection f ∧ f ≠ 0 ∧ f ≠ 1 ∧ f ≠ x ∧ f ≠ y := by
  classical
  by_contra hall; push Not at hall
  let idx : centralProjections R → Fin 4 := fun p ↦
    if (p : R) = 0 then 0 else if (p : R) = 1 then 1 else if (p : R) = x then 2 else 3
  have hinj : Function.Injective idx := fun p q hpq ↦ by
    apply Subtype.ext; dsimp only [idx] at hpq
    split_ifs at hpq with hp0 hq0 hq1 hqx hp1 hq0' hq1' hqx' hpx hq0'' hq1'' hqx''
      hq0''' hq1''' hqx'''
    all_goals first
      | exact hp0.trans hq0.symm | exact hp1.trans hq1'.symm | exact hpx.trans hqx''.symm
      | exact (hall p.1 p.2 ‹_› ‹_› ‹_›).trans (hall q.1 q.2 ‹_› ‹_› ‹_›).symm | nomatch hpq
  have hle := ENat.card_le_card_of_injective hinj
  rw [show ENat.card (Fin 4) = 4 by simp] at hle; exact absurd (h6.trans hle) (by decide)

end PrivateHelpers

/-! ### 2. Girth of Disconnected Complement Graphs -/

section DisconnectedComplementGirth

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

private lemma not_cliqueFree_three_compl_of_three_le_card_centralCoverClass {g : R}
    (hg0 : g ≠ 0) (hg1 : g ≠ 1) (hcard : 3 ≤ ENat.card (centralCoverClass g)) :
    ¬ (strongZeroDivisorGraph R)ᶜ.CliqueFree 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := exists_three_ne_of_three_le_enatCard hcard
  have hsub := centralCoverClass_subset_strongZeroDivisorSet hg0 hg1
  let vx : strongZeroDivisorSet R := ⟨x.1, hsub x.2⟩
  let vy : strongZeroDivisorSet R := ⟨y.1, hsub y.2⟩
  let vz : strongZeroDivisorSet R := ⟨z.1, hsub z.2⟩
  have hg_idem : g * g = g :=
    (mem_centralCoverClass.mp x.2 ▸ isCentralProjection_centralCover x.1).mul_self
  have hadj : ∀ (u v : strongZeroDivisorSet R), u ≠ v →
      centralCover (u : R) = g → centralCover (v : R) = g →
      (strongZeroDivisorGraph R)ᶜ.Adj u v := fun u v hne hu hv ↦ by
    rw [compl_adj_iff_centralCover_mul_ne_zero, hu, hv, hg_idem]; exact ⟨hne, hg0⟩
  exact not_cliqueFree_three_of_adj_triple
    (hadj vx vy (fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))) x.2 y.2)
    (hadj vx vz (fun h ↦ hxz (Subtype.ext (Subtype.mk.inj h))) x.2 z.2)
    (hadj vy vz (fun h ↦ hyz (Subtype.ext (Subtype.mk.inj h))) y.2 z.2)

private lemma isAcyclic_compl_of_card_centralCoverClass_le_two {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e})
    (hle_e : ENat.card (centralCoverClass e) ≤ 2)
    (hle_1e : ENat.card (centralCoverClass (1 - e)) ≤ 2) :
    (strongZeroDivisorGraph R)ᶜ.IsAcyclic := by
  intro u w hw
  rcases w with _ | @⟨_, v, _, huv, w1⟩
  · exact SimpleGraph.Walk.not_isCycle_nil hw
  · rcases w1 with _ | @⟨_, z, _, hvz, _⟩
    · exact huv.ne rfl
    · obtain ⟨_, hnot_edge⟩ := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hw
      have huz : u ≠ z := fun h ↦ by subst h; exact hnot_edge (by simp [Sym2.eq_swap])
      obtain ⟨huv_ne, hcc_uv⟩ :=
        (compl_adj_iff_centralCover_eq_of_centralProjections_eq_four he he0 he1 hcp).mp huv
      obtain ⟨hvz_ne, hcc_vz⟩ :=
        (compl_adj_iff_centralCover_eq_of_centralProjections_eq_four he he0 he1 hcp).mp hvz
      let g := centralCover (u : R)
      have h3 : 3 ≤ ENat.card (centralCoverClass g) :=
        three_le_enatCard_of_three_ne
          (x := (⟨u.1, rfl⟩ : centralCoverClass g)) (y := ⟨v.1, hcc_uv.symm⟩)
          (z := ⟨z.1, hcc_vz.symm.trans hcc_uv.symm⟩)
          (fun h ↦ huv_ne (Subtype.ext (Subtype.mk.inj h)))
          (fun h ↦ huz (Subtype.ext (Subtype.mk.inj h)))
          (fun h ↦ hvz_ne (Subtype.ext (Subtype.mk.inj h)))
      have hpart := (strongZeroDivisorSet_eq_union_centralCoverClass he he0 he1 hcp).1
      have hg_or : g = e ∨ g = 1 - e := by
        simpa [g, mem_centralCoverClass] using (Set.ext_iff.mp hpart (u : R)).mp u.2
      rcases hg_or with hge | hg1e
      · rw [hge] at h3; exact absurd (h3.trans hle_e) (by decide)
      · rw [hg1e] at h3; exact absurd (h3.trans hle_1e) (by decide)

/-- When $CP(R) = \{0, 1, e, 1 - e\}$ for a nontrivial central projection $e$ in a p.q.-Baer
$*$-ring $R$, the complement $\Gamma_s^*(R)^c$ has extended girth $3$ if and only if
$|C_e| \ge 3$ or $|C_{1-e}| \ge 3$. -/
theorem egirth_compl_eq_three_iff_of_centralProjections_eq_four {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e}) :
    (strongZeroDivisorGraph R)ᶜ.egirth = 3 ↔
      3 ≤ ENat.card (centralCoverClass e) ∨ 3 ≤ ENat.card (centralCoverClass (1 - e)) := by
  refine ⟨fun heg3 ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have htop := (isAcyclic_compl_of_card_centralCoverClass_le_two he he0 he1 hcp
      (Order.le_of_lt_add_one hnot.1) (Order.le_of_lt_add_one hnot.2)).egirth_eq_top
    rw [heg3] at htop; exact absurd htop (by decide)
  · rintro (h3e | h31e)
    · exact egirth_eq_three_iff_not_cliqueFree_three.mpr
        (not_cliqueFree_three_compl_of_three_le_card_centralCoverClass he0 he1 h3e)
    · exact egirth_eq_three_iff_not_cliqueFree_three.mpr
        (not_cliqueFree_three_compl_of_three_le_card_centralCoverClass
          (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h)) h31e)

/-- When $CP(R) = \{0, 1, e, 1 - e\}$ for a nontrivial central projection $e$ in a p.q.-Baer
$*$-ring $R$, the complement $\Gamma_s^*(R)^c$ is acyclic ($\mathrm{egirth} = \top$) if and only
if $|C_e| \le 2$ and $|C_{1-e}| \le 2$. -/
theorem egirth_compl_eq_top_iff_of_centralProjections_eq_four {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e}) :
    (strongZeroDivisorGraph R)ᶜ.egirth = ⊤ ↔
      ENat.card (centralCoverClass e) ≤ 2 ∧ ENat.card (centralCoverClass (1 - e)) ≤ 2 := by
  refine ⟨fun htop ↦ ?_, fun ⟨hle_e, hle_1e⟩ ↦
    (isAcyclic_compl_of_card_centralCoverClass_le_two he he0 he1 hcp hle_e hle_1e).egirth_eq_top⟩
  have hne3 : (strongZeroDivisorGraph R)ᶜ.egirth ≠ 3 := by rw [htop]; decide
  have hnot :=
    (egirth_compl_eq_three_iff_of_centralProjections_eq_four he he0 he1 hcp).not.mp hne3
  push Not at hnot; exact ⟨Order.le_of_lt_add_one hnot.1, Order.le_of_lt_add_one hnot.2⟩

/-- When $|CP(R)| = 4$ in a p.q.-Baer $*$-ring $R$, $\Gamma_s^*(R)^c$ has extended girth $3$ if
and only if there exists a nontrivial central projection $e$ with $|C_e| \ge 3$. -/
theorem egirth_compl_eq_three_iff_of_card_centralProjections_eq_four
    (hcard : ENat.card (centralProjections R) = 4) :
    (strongZeroDivisorGraph R)ᶜ.egirth = 3 ↔
      ∃ e : R, IsCentralProjection e ∧ e ≠ 0 ∧ e ≠ 1 ∧ 3 ≤ ENat.card (centralCoverClass e) := by
  obtain ⟨e, he, he0, he1, hcp⟩ := exists_centralProjections_eq_four_of_card_eq_four hcard
  refine ⟨fun h3 ↦ ?_, fun ⟨g, _, hg0, hg1, h3g⟩ ↦
    egirth_eq_three_iff_not_cliqueFree_three.mpr
      (not_cliqueFree_three_compl_of_three_le_card_centralCoverClass hg0 hg1 h3g)⟩
  rcases (egirth_compl_eq_three_iff_of_centralProjections_eq_four he he0 he1 hcp).mp h3 with
    h3e | h31e
  · exact ⟨e, he, he0, he1, h3e⟩
  · exact ⟨1 - e, he.one_sub, sub_ne_zero.mpr he1.symm, fun h ↦ he0 (sub_eq_self.mp h), h31e⟩

/-- In any p.q.-Baer $*$-ring $R$ whose complement strong zero-divisor graph $\Gamma_s^*(R)^c$ is
disconnected, the extended girth of $\Gamma_s^*(R)^c$ is $3$ or $\top$. -/
theorem egirth_compl_mem_three_or_top_of_not_connected
    (h : ¬ (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.egirth = 3 ∨ (strongZeroDivisorGraph R)ᶜ.egirth = ⊤ := by
  rcases isEmpty_or_nonempty (strongZeroDivisorSet R) with hemp | hne
  · exact Or.inr (SimpleGraph.IsAcyclic.egirth_eq_top fun v ↦ hemp.elim v)
  · obtain ⟨a⟩ := hne
    have _ : Nontrivial R := ⟨⟨a.1, 0, (mem_strongZeroDivisorSet.mp a.2).1⟩⟩
    have h4 : 4 ≤ ENat.card (centralProjections R) :=
      nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections.mp ⟨a⟩
    have hlt6 : ENat.card (centralProjections R) < 6 :=
      not_le.mp (mt compl_strongZeroDivisorGraph_connected_iff.mpr h)
    have hcard4 : ENat.card (centralProjections R) = 4 := by
      rcases card_centralProjections_eq_two_or_four_of_lt_six hlt6 with h2 | h4eq
      · rw [h2] at h4; exact absurd h4 (by decide)
      · exact h4eq
    obtain ⟨e, he, he0, he1, hcp⟩ := exists_centralProjections_eq_four_of_card_eq_four hcard4
    by_cases h3 : 3 ≤ ENat.card (centralCoverClass e) ∨ 3 ≤ ENat.card (centralCoverClass (1 - e))
    · exact Or.inl
        ((egirth_compl_eq_three_iff_of_centralProjections_eq_four he he0 he1 hcp).mpr h3)
    · push Not at h3
      exact Or.inr ((egirth_compl_eq_top_iff_of_centralProjections_eq_four he he0 he1 hcp).mpr
        ⟨Order.le_of_lt_add_one h3.1, Order.le_of_lt_add_one h3.2⟩)

/-- Set-membership form: if $\Gamma_s^*(R)^c$ is disconnected, then
$\mathrm{egirth}(\Gamma_s^*(R)^c) \in \{3, \top\}$. -/
theorem egirth_compl_mem_pair_of_not_connected
    (h : ¬ (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.egirth ∈ ({3, ⊤} : Set ℕ∞) := by
  simpa using egirth_compl_mem_three_or_top_of_not_connected h

end DisconnectedComplementGirth

/-! ### 3. Triangle-Free Adjacency and Girth $3$ / $4$ of $\Gamma_s^*(R)$ -/

section StrongZeroDivisorGirth

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

private lemma not_cliqueFree_three_of_orthogonal_nontrivial_centralProjections {e f : R}
    (he : IsCentralProjection e) (hf : IsCentralProjection f)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hef : e * f = 0) (hsum : e + f ≠ 1) :
    ¬ (strongZeroDivisorGraph R).CliqueFree 3 := by
  have hg_cp : IsCentralProjection (1 - (e + f)) := (he.add_of_mul_eq_zero hf hef).one_sub
  have hg0 : 1 - (e + f) ≠ 0 := fun h0 ↦ hsum (sub_eq_zero.mp h0).symm
  have hg1 : 1 - (e + f) ≠ 1 :=
    fun h1 ↦ add_ne_zero_of_isCentralProjection he he0 hef (sub_eq_self.mp h1)
  let ve : strongZeroDivisorSet R := ⟨e, he.mem_strongZeroDivisorSet he0 he1⟩
  let vf : strongZeroDivisorSet R := ⟨f, hf.mem_strongZeroDivisorSet hf0 hf1⟩
  let vg : strongZeroDivisorSet R := ⟨1 - (e + f), hg_cp.mem_strongZeroDivisorSet hg0 hg1⟩
  have hadef : (strongZeroDivisorGraph R).Adj ve vf := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection he, centralCover_of_isCentralProjection hf]
    exact hef
  have hadeg : (strongZeroDivisorGraph R).Adj ve vg := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection he, centralCover_of_isCentralProjection hg_cp,
      mul_sub, mul_one, mul_add, he.mul_self, hef, add_zero, sub_self]
  have hadfg : (strongZeroDivisorGraph R).Adj vf vg := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection hf, centralCover_of_isCentralProjection hg_cp,
      mul_sub, mul_one, mul_add, he.comm f, hef, zero_add, hf.mul_self, sub_self]
  exact not_cliqueFree_three_of_adj_triple hadef hadeg hadfg

/-- In a p.q.-Baer $*$-ring $R$ whose strong zero-divisor graph $\Gamma_s^*(R)$ is triangle-free,
two vertices $a$ and $b$ are adjacent in $\Gamma_s^*(R)$ if and only if $C(a) = 1 - C(b)$. -/
theorem adj_iff_centralCover_eq_one_sub_of_cliqueFree_three
    (htf : (strongZeroDivisorGraph R).CliqueFree 3) (a b : strongZeroDivisorSet R) :
    (strongZeroDivisorGraph R).Adj a b ↔ centralCover (a : R) = 1 - centralCover (b : R) := by
  rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
  obtain ⟨hea0, hea1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  obtain ⟨heb0, heb1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
  refine ⟨fun hmul ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    exact not_cliqueFree_three_of_orthogonal_nontrivial_centralProjections
      (isCentralProjection_centralCover _) (isCentralProjection_centralCover _)
      hea0 hea1 heb0 heb1 hmul (fun hs ↦ hne (eq_sub_of_add_eq hs)) htf
  · rw [heq, (isCentralProjection_centralCover (b : R)).isStarProjection.one_sub_mul_self]

omit [IsPQBaerStarRing R] in
/-- The strong zero-divisor graph $\Gamma_s^*(R)$ has extended girth $3$ if and only if it is not
triangle-free. -/
theorem egirth_strongZeroDivisorGraph_eq_three_iff_not_cliqueFree_three :
    (strongZeroDivisorGraph R).egirth = 3 ↔ ¬ (strongZeroDivisorGraph R).CliqueFree 3 :=
  egirth_eq_three_iff_not_cliqueFree_three

omit [IsPQBaerStarRing R] in
/-- Equivalence between `ℕ`-valued girth $3$ and extended girth $3$ for $\Gamma_s^*(R)$. -/
theorem girth_strongZeroDivisorGraph_eq_three_iff_egirth_eq_three :
    (strongZeroDivisorGraph R).girth = 3 ↔ (strongZeroDivisorGraph R).egirth = 3 :=
  girth_eq_iff_egirth_eq_of_ne_zero (by decide)

/-- In a p.q.-Baer $*$-ring $R$, $\mathrm{egirth}(\Gamma_s^*(R)) = 3$ if and only if $R$ contains
two nontrivial central projections $e$ and $f$ with $e f = 0$ and $e + f \neq 1$. -/
theorem egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections :
    (strongZeroDivisorGraph R).egirth = 3 ↔
      ∃ e f : R, IsCentralProjection e ∧ IsCentralProjection f ∧
        e ≠ 0 ∧ e ≠ 1 ∧ f ≠ 0 ∧ f ≠ 1 ∧ e * f = 0 ∧ e + f ≠ 1 := by
  rw [egirth_eq_three_iff_not_cliqueFree_three]
  refine ⟨fun hncf ↦ ?_, fun ⟨e, f, he, hf, he0, he1, hf0, hf1, hef, hsum⟩ ↦
    not_cliqueFree_three_of_orthogonal_nontrivial_centralProjections
      he hf he0 he1 hf0 hf1 hef hsum⟩
  have hex : ∃ s : Finset (strongZeroDivisorSet R),
      (strongZeroDivisorGraph R).IsNClique 3 s := by
    by_contra hall; exact hncf fun s hs ↦ hall ⟨s, hs⟩
  classical
  obtain ⟨s, hs⟩ := hex
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := (strongZeroDivisorGraph R).is3Clique_iff.mp hs
  obtain ⟨he0, he1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  obtain ⟨hf0, hf1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
  obtain ⟨hg0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp c.2
  have hef := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp hab
  have heg := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp hac
  have hfg := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp hbc
  refine ⟨centralCover (a : R), centralCover (b : R),
    isCentralProjection_centralCover _, isCentralProjection_centralCover _,
    he0, he1, hf0, hf1, hef, fun hsum ↦ hg0 ?_⟩
  calc
    centralCover (c : R) = 1 * centralCover (c : R) := (one_mul _).symm
    _ = (centralCover (a : R) + centralCover (b : R)) * centralCover (c : R) := by rw [hsum]
    _ = centralCover (a : R) * centralCover (c : R) +
          centralCover (b : R) * centralCover (c : R) := add_mul _ _ _
    _ = 0 := by rw [heg, hfg, add_zero]

omit [IsPQBaerStarRing R] in
/-- Existence of nontrivial orthogonal central projections $e, f$ with $e + f \neq 1$ is
equivalent to existence of a strict $3$-element chain $0 < x < y < z$ in $CP(R)$. -/
theorem exists_orthogonal_nontrivial_centralProjections_iff_exists_three_chain :
    (∃ e f : R, IsCentralProjection e ∧ IsCentralProjection f ∧
        e ≠ 0 ∧ e ≠ 1 ∧ f ≠ 0 ∧ f ≠ 1 ∧ e * f = 0 ∧ e + f ≠ 1) ↔
      ∃ x y z : centralProjections R, ⊥ < x ∧ x < y ∧ y < z := by
  constructor
  · rintro ⟨e, f, he, hf, he0, _, hf0, _, hef, hsum⟩
    let x : centralProjections R := ⟨e, he⟩
    let y : centralProjections R := ⟨e + f, he.add_of_mul_eq_zero hf hef⟩
    refine ⟨x, y, ⊤, bot_lt_iff_ne_bot.mpr fun h ↦ he0 (congrArg Subtype.val h),
      lt_of_le_of_ne ?_ fun hxy ↦ hf0 (add_eq_left.mp (congrArg Subtype.val hxy).symm),
      lt_top_iff_ne_top.mpr fun hy1 ↦ hsum (congrArg Subtype.val hy1)⟩
    rw [centralProjections_le_iff]; change e * (e + f) = e
    rw [mul_add, he.mul_self, hef, add_zero]
  · rintro ⟨x, y, z, hx0, hxy, hyz⟩
    let q : centralProjections R := y \ x
    have hx_ne_top : x ≠ ⊤ := ne_top_of_lt (hxy.trans hyz)
    have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hyz
    have hq_ne_bot : q ≠ ⊥ := fun h0 ↦ not_le_of_gt hxy (sdiff_eq_bot_iff.mp h0)
    have hq_ne_top : q ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt sdiff_le hyz)
    have hxy_mul : (y : R) * (x : R) = (x : R) :=
      (x.2.comm y.1).trans ((centralProjections_le_iff x y).mp hxy.le)
    have hsum_eq_y : (x : R) + (q : R) = (y : R) := by
      change (x : R) + (y : R) * (1 - (x : R)) = (y : R)
      rw [mul_sub, mul_one, hxy_mul, add_sub_cancel]
    exact ⟨x.1, q.1, x.2, q.2,
      fun h ↦ hx0.ne' (Subtype.ext h), fun h ↦ hx_ne_top (Subtype.ext h),
      fun h ↦ hq_ne_bot (Subtype.ext h), fun h ↦ hq_ne_top (Subtype.ext h),
      congrArg Subtype.val (inf_sdiff_self_right (x := x) (y := y)),
      fun h1 ↦ hy_ne_top (Subtype.ext (hsum_eq_y.symm.trans h1))⟩

omit [IsPQBaerStarRing R] in
/-- Existence of $x, y, z \in CP(R)$ with $0 < x < y < z$ is equivalent to existence of a chain
$S \subseteq CP(R)$ of cardinality $3$ not containing $0$. -/
theorem exists_three_chain_centralProjections_iff_exists_chain_card_three :
    (∃ x y z : centralProjections R, ⊥ < x ∧ x < y ∧ y < z) ↔
      ∃ S : Set (centralProjections R), IsChain (· ≤ ·) S ∧ ⊥ ∉ S ∧ ENat.card S = 3 := by
  constructor
  · rintro ⟨x, y, z, hx0, hxy, hyz⟩
    have hxz : x < z := hxy.trans hyz
    let S : Set (centralProjections R) := {x, y, z}
    refine ⟨S, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [(hab rfl).elim, Or.inl hxy.le, Or.inl hxz.le,
        Or.inr hxy.le, (hab rfl).elim, Or.inl hyz.le,
        Or.inr hxz.le, Or.inr hyz.le, (hab rfl).elim]
    · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hx0.ne, (hx0.trans hxy).ne, (hx0.trans hxz).ne⟩
    · classical
      let f : Fin 3 ≃ S :=
        { toFun := ![⟨x, Or.inl rfl⟩, ⟨y, Or.inr (Or.inl rfl)⟩, ⟨z, Or.inr (Or.inr rfl)⟩]
          invFun := fun s ↦ if s.1 = x then 0 else if s.1 = y then 1 else 2
          left_inv := fun i ↦ by fin_cases i <;> simp [hxy.ne', hxz.ne', hyz.ne']
          right_inv := by rintro ⟨s, rfl | rfl | rfl⟩ <;> simp [hxy.ne', hxz.ne', hyz.ne'] }
      rw [ENat.card_congr f.symm]; simp
  · rintro ⟨S, hchain, hbot, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_ne_of_three_le_enatCard (by rw [hcard])
    have hlt : ∀ {u v : S}, u ≠ v → u.1 < v.1 ∨ v.1 < u.1 := fun {u v} huv ↦ by
      have hne_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      exact (hchain u.2 v.2 hne_val).imp (fun h ↦ lt_of_le_of_ne h hne_val)
        (fun h ↦ lt_of_le_of_ne h hne_val.symm)
    have hbot_lt : ∀ u : S, ⊥ < u.1 := fun u ↦ bot_lt_iff_ne_bot.mpr fun h0 ↦ hbot (h0 ▸ u.2)
    rcases hlt hab with h_ab | h_ba <;>
      rcases hlt hac with h_ac | h_ca <;>
      rcases hlt hbc with h_bc | h_cb
    · exact ⟨a.1, b.1, c.1, hbot_lt a, h_ab, h_bc⟩
    · exact ⟨a.1, c.1, b.1, hbot_lt a, h_ac, h_cb⟩
    · exact (lt_irrefl a.1 ((h_ab.trans h_bc).trans h_ca)).elim
    · exact ⟨c.1, a.1, b.1, hbot_lt c, h_ca, h_ab⟩
    · exact ⟨b.1, a.1, c.1, hbot_lt b, h_ba, h_ac⟩
    · exact (lt_irrefl a.1 (h_ac.trans (h_cb.trans h_ba))).elim
    · exact ⟨b.1, c.1, a.1, hbot_lt b, h_bc, h_ca⟩
    · exact ⟨c.1, b.1, a.1, hbot_lt c, h_cb, h_ba⟩

/-- In a p.q.-Baer $*$-ring $R$, $\mathrm{egirth}(\Gamma_s^*(R)) = 3$ if and only if $CP(R)$
contains elements $0 < x < y < z$. -/
theorem egirth_eq_three_iff_exists_three_chain :
    (strongZeroDivisorGraph R).egirth = 3 ↔
      ∃ x y z : centralProjections R, ⊥ < x ∧ x < y ∧ y < z :=
  egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections.trans
    exists_orthogonal_nontrivial_centralProjections_iff_exists_three_chain

/-- In a p.q.-Baer $*$-ring $R$, $\mathrm{egirth}(\Gamma_s^*(R)) = 3$ if and only if $CP(R)$
contains a $3$-element chain not containing $0$. -/
theorem egirth_eq_three_iff_exists_chain_card_three :
    (strongZeroDivisorGraph R).egirth = 3 ↔
      ∃ S : Set (centralProjections R), IsChain (· ≤ ·) S ∧ ⊥ ∉ S ∧ ENat.card S = 3 :=
  egirth_eq_three_iff_exists_three_chain.trans
    exists_three_chain_centralProjections_iff_exists_chain_card_three

/-- Three-way equivalence for girth $3$ of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$:
(1) $\mathrm{egirth}(\Gamma_s^*(R)) = 3$;
(2) $R$ contains nontrivial central projections $e, f$ with $e f = 0$ and $e + f \neq 1$;
(3) $CP(R)$ contains a strict $3$-element chain $0 < x < y < z$. -/
theorem egirth_eq_three_tfae :
    [(strongZeroDivisorGraph R).egirth = 3,
      ∃ e f : R, IsCentralProjection e ∧ IsCentralProjection f ∧
        e ≠ 0 ∧ e ≠ 1 ∧ f ≠ 0 ∧ f ≠ 1 ∧ e * f = 0 ∧ e + f ≠ 1,
      ∃ x y z : centralProjections R, ⊥ < x ∧ x < y ∧ y < z].TFAE := by
  refine List.tfae_of_forall (b := (strongZeroDivisorGraph R).egirth = 3) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [Iff.rfl, egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections.symm,
    egirth_eq_three_iff_exists_three_chain.symm]

/-- Extended six-way equivalence for girth $3$ of $\Gamma_s^*(R)$ including `ℕ`-valued girth,
negated triangle-freeness, and $3$-element subset chains in $CP(R) \setminus \{0\}$. -/
theorem egirth_eq_three_extended_tfae :
    [(strongZeroDivisorGraph R).egirth = 3, (strongZeroDivisorGraph R).girth = 3,
      ¬ (strongZeroDivisorGraph R).CliqueFree 3,
      ∃ e f : R, IsCentralProjection e ∧ IsCentralProjection f ∧
        e ≠ 0 ∧ e ≠ 1 ∧ f ≠ 0 ∧ f ≠ 1 ∧ e * f = 0 ∧ e + f ≠ 1,
      ∃ x y z : centralProjections R, ⊥ < x ∧ x < y ∧ y < z,
      ∃ S : Set (centralProjections R), IsChain (· ≤ ·) S ∧ ⊥ ∉ S ∧ ENat.card S = 3].TFAE := by
  refine List.tfae_of_forall (b := (strongZeroDivisorGraph R).egirth = 3) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, girth_strongZeroDivisorGraph_eq_three_iff_egirth_eq_three,
    egirth_strongZeroDivisorGraph_eq_three_iff_not_cliqueFree_three.symm,
    egirth_eq_three_iff_exists_orthogonal_nontrivial_centralProjections.symm,
    egirth_eq_three_iff_exists_three_chain.symm, egirth_eq_three_iff_exists_chain_card_three.symm]

/-- In a p.q.-Baer $*$-ring $R$, $\mathrm{egirth}(\Gamma_s^*(R)) = 4$ if and only if
$\Gamma_s^*(R)$ is triangle-free and there exists a nontrivial central projection $e$ such that
$|C_e| \ge 2$ and $|C_{1-e}| \ge 2$. -/
theorem egirth_eq_four_iff :
    (strongZeroDivisorGraph R).egirth = 4 ↔
      (strongZeroDivisorGraph R).CliqueFree 3 ∧
        ∃ e : R, IsCentralProjection e ∧ e ≠ 0 ∧ e ≠ 1 ∧
          2 ≤ ENat.card (centralCoverClass e) ∧ 2 ≤ ENat.card (centralCoverClass (1 - e)) := by
  refine ⟨fun heg4 ↦ ?_, ?_⟩
  · have htf : (strongZeroDivisorGraph R).CliqueFree 3 := fun t ht ↦ by
      have heg3 := egirth_eq_three_iff_not_cliqueFree_three.mpr ht.not_cliqueFree
      rw [heg4] at heg3; exact absurd heg3 (by decide)
    have hnacyc : ¬ (strongZeroDivisorGraph R).IsAcyclic := by
      rw [← SimpleGraph.egirth_eq_top, heg4]; decide
    obtain ⟨v₀, w, hw, hlen⟩ := (strongZeroDivisorGraph R).exists_egirth_eq_length.mpr hnacyc
    have hlen4 : w.length = 4 := Nat.cast_injective (R := ℕ∞) (hlen.symm.trans heg4)
    rcases w with _ | @⟨_, v₁, _, h01,
      _ | @⟨_, v₂, _, h12, _ | @⟨_, v₃, _, h23, _ | @⟨_, _, _, _, w4⟩⟩⟩⟩ <;> simp at hlen4
    rcases w4 with _ | _; swap; · simp at hlen4
    obtain ⟨hp, hnot_edge⟩ := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hw
    have hv02 : v₀ ≠ v₂ := fun h ↦ by subst h; exact hnot_edge (by simp [Sym2.eq_swap])
    have hv13 : v₁ ≠ v₃ := fun h ↦ ((SimpleGraph.Walk.cons_isPath_iff h12 _).mp hp).2 (by simp [h])
    have hcc01 := (adj_iff_centralCover_eq_one_sub_of_cliqueFree_three htf v₀ v₁).mp h01
    have hcc12 := (adj_iff_centralCover_eq_one_sub_of_cliqueFree_three htf v₁ v₂).mp h12
    have hcc23 := (adj_iff_centralCover_eq_one_sub_of_cliqueFree_three htf v₂ v₃).mp h23
    obtain ⟨he0, he1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp v₀.2
    set e := centralCover (v₀ : R)
    have he : IsCentralProjection e := isCentralProjection_centralCover (v₀ : R)
    have hv₁_cc : centralCover (v₁ : R) = 1 - e := by rw [hcc01, sub_sub_cancel]
    have hv₂_cc : centralCover (v₂ : R) = e := by
      rw [← sub_sub_cancel 1 (centralCover (v₂ : R)), ← hcc12, hv₁_cc, sub_sub_cancel]
    have hv₃_cc : centralCover (v₃ : R) = 1 - e := by
      rw [← sub_sub_cancel 1 (centralCover (v₃ : R)), ← hcc23, hv₂_cc]
    have hcard_e : 2 ≤ ENat.card (centralCoverClass e) :=
      Order.succ_le_of_lt <| (ENat.one_lt_card_iff_nontrivial _).mpr
        ⟨⟨⟨v₀.1, rfl⟩, ⟨v₂.1, hv₂_cc⟩,
          fun h ↦ hv02 (Subtype.ext (congrArg (Subtype.val : centralCoverClass e → R) h))⟩⟩
    have hcard_1e : 2 ≤ ENat.card (centralCoverClass (1 - e)) :=
      Order.succ_le_of_lt <| (ENat.one_lt_card_iff_nontrivial _).mpr
        ⟨⟨⟨v₁.1, hv₁_cc⟩, ⟨v₃.1, hv₃_cc⟩,
          fun h ↦ hv13 (Subtype.ext (congrArg (Subtype.val : centralCoverClass (1 - e) → R) h))⟩⟩
    exact ⟨htf, e, he, he0, he1, hcard_e, hcard_1e⟩
  · rintro ⟨htf, e, he, he0, he1, hcard_e, hcard_1e⟩
    have hne3 : (strongZeroDivisorGraph R).egirth ≠ 3 :=
      fun h3 ↦ egirth_eq_three_iff_not_cliqueFree_three.mp h3 htf
    have hge4 : 4 ≤ (strongZeroDivisorGraph R).egirth :=
      Order.add_one_le_of_lt (lt_of_le_of_ne (strongZeroDivisorGraph R).three_le_egirth hne3.symm)
    have h1e0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
    have h1e1 : 1 - e ≠ 1 := fun h ↦ he0 (sub_eq_self.mp h)
    have _ : Nontrivial (centralCoverClass e) :=
      (ENat.one_lt_card_iff_nontrivial _).mp (lt_of_lt_of_le (by decide) hcard_e)
    have _ : Nontrivial (centralCoverClass (1 - e)) :=
      (ENat.one_lt_card_iff_nontrivial _).mp (lt_of_lt_of_le (by decide) hcard_1e)
    obtain ⟨a₁, a₂, ha12⟩ := exists_pair_ne (centralCoverClass e)
    obtain ⟨b₁, b₂, hb12⟩ := exists_pair_ne (centralCoverClass (1 - e))
    let va₁ : strongZeroDivisorSet R :=
      ⟨a₁.1, centralCoverClass_subset_strongZeroDivisorSet he0 he1 a₁.2⟩
    let va₂ : strongZeroDivisorSet R :=
      ⟨a₂.1, centralCoverClass_subset_strongZeroDivisorSet he0 he1 a₂.2⟩
    let vb₁ : strongZeroDivisorSet R :=
      ⟨b₁.1, centralCoverClass_subset_strongZeroDivisorSet h1e0 h1e1 b₁.2⟩
    let vb₂ : strongZeroDivisorSet R :=
      ⟨b₂.1, centralCoverClass_subset_strongZeroDivisorSet h1e0 h1e1 b₂.2⟩
    have hadj_ab : ∀ (u v : strongZeroDivisorSet R),
        centralCover (u : R) = e → centralCover (v : R) = 1 - e →
        (strongZeroDivisorGraph R).Adj u v := fun u v hu hv ↦ by
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, hu, hv]
      exact he.isStarProjection.mul_one_sub_self
    have hcyc := isCycle_four_of_adj (u₁ := va₁) (u₂ := vb₁) (u₃ := va₂) (u₄ := vb₂)
      (fun h ↦ ha12 (Subtype.ext (Subtype.mk.inj h)))
      (fun h ↦ hb12 (Subtype.ext (Subtype.mk.inj h)))
      (hadj_ab va₁ vb₁ a₁.2 b₁.2) (hadj_ab va₂ vb₁ a₂.2 b₁.2).symm
      (hadj_ab va₂ vb₂ a₂.2 b₂.2) (hadj_ab va₁ vb₂ a₁.2 b₂.2).symm
    exact le_antisymm (hcyc.egirth_le_length.trans (by simp)) hge4

/-- `ℕ`-valued girth $4$ characterization of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$. -/
theorem girth_eq_four_iff :
    (strongZeroDivisorGraph R).girth = 4 ↔
      (strongZeroDivisorGraph R).CliqueFree 3 ∧
        ∃ e : R, IsCentralProjection e ∧ e ≠ 0 ∧ e ≠ 1 ∧
          2 ≤ ENat.card (centralCoverClass e) ∧ 2 ≤ ENat.card (centralCoverClass (1 - e)) :=
  (girth_eq_iff_egirth_eq_of_ne_zero (by decide)).trans egirth_eq_four_iff

end StrongZeroDivisorGirth

/-! ### 4. Diameter and Girth of Connected Complement Graphs -/

section ConnectedComplementDiamAndGirth

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- If $\Gamma_s^*(R)^c$ is connected in a p.q.-Baer $*$-ring $R$, then
$\mathrm{egirth}(\Gamma_s^*(R)^c) = 3$. -/
theorem egirth_compl_eq_three_of_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.egirth = 3 := by
  have h6 : 6 ≤ ENat.card (centralProjections R) :=
    compl_strongZeroDivisorGraph_connected_iff.mp hconn
  obtain ⟨u₀⟩ := hconn.nonempty
  have _ : Nontrivial R := ⟨⟨u₀.1, 0, (mem_strongZeroDivisorSet.mp u₀.2).1⟩⟩
  obtain ⟨⟨e, f, he, hf, he0, he1, hf0, hf1, hef, hsum⟩, -⟩ :=
    exists_orthogonal_nontrivial_centralProjections_of_four_lt_card
      (lt_of_lt_of_le (by decide) h6)
  have hef_cp : IsCentralProjection (e + f) := he.add_of_mul_eq_zero hf hef
  have hef0 : e + f ≠ 0 := add_ne_zero_of_isCentralProjection he he0 hef
  have h1f0 : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
  have h1f1 : 1 - f ≠ 1 := fun h ↦ hf0 (sub_eq_self.mp h)
  let ve : strongZeroDivisorSet R := ⟨e, he.mem_strongZeroDivisorSet he0 he1⟩
  let vef : strongZeroDivisorSet R := ⟨e + f, hef_cp.mem_strongZeroDivisorSet hef0 hsum⟩
  let v1f : strongZeroDivisorSet R := ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet h1f0 h1f1⟩
  have hadj1 : (strongZeroDivisorGraph R)ᶜ.Adj ve vef := by
    rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection he,
      centralCover_of_isCentralProjection hef_cp]
    refine ⟨fun h ↦ hf0 (add_eq_left.mp (Subtype.mk.inj h).symm), ?_⟩
    rw [mul_add, he.mul_self, hef, add_zero]; exact he0
  have hadj2 : (strongZeroDivisorGraph R)ᶜ.Adj ve v1f := by
    rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection he,
      centralCover_of_isCentralProjection hf.one_sub]
    refine ⟨fun h ↦ hsum ?_, ?_⟩
    · have hval : e = 1 - f := Subtype.mk.inj h
      rw [hval, sub_add_cancel]
    · rw [mul_sub, mul_one, hef, sub_zero]; exact he0
  have hadj3 : (strongZeroDivisorGraph R)ᶜ.Adj vef v1f := by
    rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection hef_cp,
      centralCover_of_isCentralProjection hf.one_sub]
    refine ⟨fun h ↦ hf0 ?_, ?_⟩
    · have hmul_f := congrArg (· * f) (Subtype.mk.inj h)
      rwa [add_mul, hef, zero_add, hf.mul_self, hf.isStarProjection.one_sub_mul_self] at hmul_f
    · rw [add_mul, mul_sub, mul_one, hef, sub_zero, hf.isStarProjection.mul_one_sub_self, add_zero]
      exact he0
  exact egirth_eq_three_iff_not_cliqueFree_three.mpr
    (not_cliqueFree_three_of_adj_triple hadj1 hadj2 hadj3)

/-- If $\Gamma_s^*(R)^c$ is connected in a p.q.-Baer $*$-ring $R$, then
$\mathrm{girth}(\Gamma_s^*(R)^c) = 3$. -/
theorem girth_compl_eq_three_of_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.girth = 3 :=
  (girth_eq_iff_egirth_eq_of_ne_zero (by decide)).mpr (egirth_compl_eq_three_of_connected hconn)

private lemma edist_compl_le_two_of_sum_eq_one
    (h6 : 6 ≤ ENat.card (centralProjections R)) {a b : strongZeroDivisorSet R}
    (hsum : centralCover (a : R) + centralCover (b : R) = 1) :
    (strongZeroDivisorGraph R)ᶜ.edist a b ≤ 2 := by
  obtain ⟨hea0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  obtain ⟨heb0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
  set ea := centralCover (a : R); set eb := centralCover (b : R)
  obtain ⟨f, hf, hf0, hf1, hfea, hfeb⟩ := exists_centralProjection_notMem_four h6 ea eb
  have h1f0 : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
  have h1f1 : 1 - f ≠ 1 := fun h ↦ hf0 (sub_eq_self.mp h)
  have heb_eq : eb = 1 - ea := eq_sub_of_add_eq' hsum
  have hea_eq : ea = 1 - eb := eq_sub_of_add_eq hsum
  have h1f_ea : 1 - f ≠ ea := fun h ↦ hfeb (heb_eq.trans (by rw [← h, sub_sub_cancel])).symm
  have h1f_eb : 1 - f ≠ eb := fun h ↦ hfea (hea_eq.trans (by rw [← h, sub_sub_cancel])).symm
  let vf : strongZeroDivisorSet R := ⟨f, hf.mem_strongZeroDivisorSet hf0 hf1⟩
  let v1f : strongZeroDivisorSet R := ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet h1f0 h1f1⟩
  have hcc_vf : centralCover (vf : R) = f := centralCover_of_isCentralProjection hf
  have hcc_v1f : centralCover (v1f : R) = 1 - f := centralCover_of_isCentralProjection hf.one_sub
  by_cases h0 : ea * f = 0 ∨ eb * f = 0
  · have ha_mul : ea * (1 - f) ≠ 0 := by
      rcases h0 with heaf | hebf
      · rw [mul_sub, mul_one, heaf, sub_zero]; exact hea0
      · intro hp; apply h1f_eb
        have hc : (1 - eb) * (1 - f) = (1 - f) - eb + eb * f := by
          rw [sub_mul, one_mul, mul_sub, mul_one]; abel
        rwa [hea_eq, hc, hebf, add_zero, sub_eq_zero] at hp
    have hb_mul : (1 - f) * eb ≠ 0 := by
      rcases h0 with heaf | hebf
      · intro hp; apply h1f_ea
        have hc : (1 - f) * (1 - ea) = (1 - f) - ea + ea * f := by
          rw [mul_sub, mul_one, sub_mul, one_mul, hf.comm ea]; abel
        rwa [heb_eq, hc, heaf, add_zero, sub_eq_zero] at hp
      · rw [← hf.one_sub.comm eb, mul_sub, mul_one, hebf, sub_zero]; exact heb0
    have ha_adj : (strongZeroDivisorGraph R)ᶜ.Adj a v1f :=
      compl_adj_iff_centralCover_mul_ne_zero.mpr
        ⟨ne_of_centralCover_ne (hcc_v1f ▸ h1f_ea.symm), hcc_v1f ▸ ha_mul⟩
    have hb_adj : (strongZeroDivisorGraph R)ᶜ.Adj v1f b :=
      compl_adj_iff_centralCover_mul_ne_zero.mpr
        ⟨ne_of_centralCover_ne (hcc_v1f ▸ h1f_eb), hcc_v1f ▸ hb_mul⟩
    exact (SimpleGraph.Walk.cons ha_adj (.cons hb_adj .nil)).edist_le
  · push Not at h0
    have ha_adj : (strongZeroDivisorGraph R)ᶜ.Adj a vf :=
      compl_adj_iff_centralCover_mul_ne_zero.mpr
        ⟨ne_of_centralCover_ne (hcc_vf ▸ hfea.symm), hcc_vf ▸ h0.1⟩
    have hb_adj : (strongZeroDivisorGraph R)ᶜ.Adj vf b :=
      compl_adj_iff_centralCover_mul_ne_zero.mpr
        ⟨ne_of_centralCover_ne (hcc_vf ▸ hfeb),
          by rw [hcc_vf]; change f * eb ≠ 0; rw [← hf.comm eb]; exact h0.2⟩
    exact (SimpleGraph.Walk.cons ha_adj (.cons hb_adj .nil)).edist_le

/-- If $\Gamma_s^*(R)^c$ is connected in a p.q.-Baer $*$-ring $R$, then
$\mathrm{ediam}(\Gamma_s^*(R)^c) = 2$. -/
theorem ediam_compl_eq_two_of_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.ediam = 2 := by
  have h6 : 6 ≤ ENat.card (centralProjections R) :=
    compl_strongZeroDivisorGraph_connected_iff.mp hconn
  obtain ⟨u₀⟩ := hconn.nonempty
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_
    by_cases hab : a = b
    · simp [hab]
    · set ea := centralCover (a : R); set eb := centralCover (b : R)
      by_cases hmul : ea * eb = 0
      · have hea : IsCentralProjection ea := isCentralProjection_centralCover (a : R)
        have heb : IsCentralProjection eb := isCentralProjection_centralCover (b : R)
        obtain ⟨hea0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
        obtain ⟨heb0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
        by_cases hg1 : ea + eb = 1
        · exact edist_compl_le_two_of_sum_eq_one h6 hg1
        · have hg_cp : IsCentralProjection (ea + eb) := hea.add_of_mul_eq_zero heb hmul
          have hg0 : ea + eb ≠ 0 := add_ne_zero_of_isCentralProjection hea hea0 hmul
          let vg : strongZeroDivisorSet R := ⟨ea + eb, hg_cp.mem_strongZeroDivisorSet hg0 hg1⟩
          have ha_ne_vg : a ≠ vg := fun h ↦ heb0 <| by
            have h1 : (a : R) * eb = 0 := by
              rw [← mul_centralCover_self (a : R), mul_assoc]; dsimp only [ea, eb]
              rw [hmul, mul_zero]
            have h2 : (ea + eb) * eb = eb := by rw [add_mul, hmul, zero_add, heb.mul_self]
            exact h2.symm.trans ((congrArg (· * eb) (Subtype.mk.inj h).symm).trans h1)
          have hb_ne_vg : vg ≠ b := fun h ↦ hea0 <| by
            have h1 : (b : R) * ea = 0 := by
              rw [← mul_centralCover_self (b : R), mul_assoc]; dsimp only [ea]
              rw [hea.comm eb, hmul, mul_zero]
            have h2 : (ea + eb) * ea = ea := by
              rw [add_mul, hea.mul_self, hea.comm eb, hmul, add_zero]
            exact h2.symm.trans ((congrArg (· * ea) (Subtype.mk.inj h)).trans h1)
          have ha_adj : (strongZeroDivisorGraph R)ᶜ.Adj a vg := by
            rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection hg_cp,
              mul_add, hea.mul_self, hmul, add_zero]; exact ⟨ha_ne_vg, hea0⟩
          have hb_adj : (strongZeroDivisorGraph R)ᶜ.Adj vg b := by
            rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection hg_cp,
              add_mul, hmul, zero_add, heb.mul_self]; exact ⟨hb_ne_vg, heb0⟩
          exact (SimpleGraph.Walk.cons ha_adj (.cons hb_adj .nil)).edist_le
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
          (compl_adj_iff_centralCover_mul_ne_zero.mpr ⟨hab, hmul⟩)).le.trans (by decide)
  · obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp u₀.2
    have hcp_u : IsCentralProjection (1 - centralCover (u₀ : R)) :=
      (isCentralProjection_centralCover (u₀ : R)).one_sub
    let v₀ : strongZeroDivisorSet R :=
      ⟨1 - centralCover (u₀ : R), hcp_u.mem_strongZeroDivisorSet
        (sub_ne_zero.mpr hc1.symm) (fun h ↦ hc0 (sub_eq_self.mp h))⟩
    have huv_adj : (strongZeroDivisorGraph R).Adj u₀ v₀ := by
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
        centralCover_of_isCentralProjection hcp_u]
      exact (isCentralProjection_centralCover (u₀ : R)).isStarProjection.mul_one_sub_self
    have hne0 : (strongZeroDivisorGraph R)ᶜ.edist u₀ v₀ ≠ 0 :=
      SimpleGraph.edist_eq_zero_iff.not.mpr huv_adj.ne
    have hne1 : (strongZeroDivisorGraph R)ᶜ.edist u₀ v₀ ≠ 1 :=
      SimpleGraph.edist_eq_one_iff_adj.not.mpr fun hc ↦
        ((SimpleGraph.compl_adj _ _ _).mp hc).2 huv_adj
    exact (Order.add_one_le_of_lt (lt_of_le_of_ne
      (Order.one_le_iff_ne_zero.mpr hne0) hne1.symm)).trans SimpleGraph.edist_le_ediam

/-- If $\Gamma_s^*(R)^c$ is connected in a p.q.-Baer $*$-ring $R$, then
$\mathrm{diam}(\Gamma_s^*(R)^c) = 2$. -/
theorem diam_compl_eq_two_of_connected (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.diam = 2 := by
  change (strongZeroDivisorGraph R)ᶜ.ediam.toNat = 2
  rw [ediam_compl_eq_two_of_connected hconn]; rfl

/-- Combined extended-invariant theorem: if $\Gamma_s^*(R)^c$ is connected in a p.q.-Baer $*$-ring
$R$, then $\mathrm{ediam}(\Gamma_s^*(R)^c) = 2$ and $\mathrm{egirth}(\Gamma_s^*(R)^c) = 3$. -/
theorem ediam_eq_two_and_egirth_eq_three_of_compl_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.ediam = 2 ∧ (strongZeroDivisorGraph R)ᶜ.egirth = 3 :=
  ⟨ediam_compl_eq_two_of_connected hconn, egirth_compl_eq_three_of_connected hconn⟩

/-- Combined `ℕ`-valued invariant theorem: if $\Gamma_s^*(R)^c$ is connected, then
$\mathrm{diam}(\Gamma_s^*(R)^c) = 2$ and $\mathrm{girth}(\Gamma_s^*(R)^c) = 3$. -/
theorem diam_eq_two_and_girth_eq_three_of_compl_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    (strongZeroDivisorGraph R)ᶜ.diam = 2 ∧ (strongZeroDivisorGraph R)ᶜ.girth = 3 :=
  ⟨diam_compl_eq_two_of_connected hconn, girth_compl_eq_three_of_connected hconn⟩

end ConnectedComplementDiamAndGirth

/-! ### 5. Complemented Complement Characterization -/

section ComplementedComplementCharacterization

section ConnectedNotComplemented

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

private lemma exists_commonNeighbor_compl_of_mul_eq_left {a b : strongZeroDivisorSet R}
    (hcc_ne : centralCover (a : R) ≠ centralCover (b : R))
    (hz : centralCover (a : R) * centralCover (b : R) = (a : R)) :
    ∃ w : strongZeroDivisorSet R,
      (strongZeroDivisorGraph R)ᶜ.Adj a w ∧ (strongZeroDivisorGraph R)ᶜ.Adj b w := by
  obtain ⟨hea0, _⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  obtain ⟨_, heb1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
  set ea := centralCover (a : R); set eb := centralCover (b : R)
  have hea : IsCentralProjection ea := isCentralProjection_centralCover (a : R)
  have heb : IsCentralProjection eb := isCentralProjection_centralCover (b : R)
  have ha_cp : IsCentralProjection (a : R) := hz ▸ hea.mul heb
  have ha_eq_ea : (a : R) = ea := (centralCover_of_isCentralProjection ha_cp).symm
  have hea_mul : ea * eb = ea := hz.trans ha_eq_ea
  set f := eb * (1 - ea)
  have hf_cp : IsCentralProjection f := heb.sdiff hea
  have hea_add_f : ea + f = eb := by
    dsimp only [f]; rw [mul_sub, mul_one, hea.comm eb, hea_mul, add_sub_cancel]
  have heaf : ea * f = 0 := by
    dsimp only [f]; rw [← mul_assoc, hea_mul, hea.isStarProjection.mul_one_sub_self]
  have hf0 : f ≠ 0 := fun h0 ↦ hcc_ne (by rw [← hea_add_f, h0, add_zero])
  have hf1 : f ≠ 1 := fun h1 ↦ hea0 (by simpa [h1] using heaf)
  have h1f0 : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
  have h1f1 : 1 - f ≠ 1 := fun h ↦ hf0 (sub_eq_self.mp h)
  let w : strongZeroDivisorSet R := ⟨1 - f, hf_cp.one_sub.mem_strongZeroDivisorSet h1f0 h1f1⟩
  have haw_ne : a ≠ w := fun h ↦ heb1 <| by
    have hval : ea = 1 - f := ha_eq_ea.symm.trans (Subtype.mk.inj h)
    rw [← hea_add_f, hval, sub_add_cancel]
  have hbw_ne : b ≠ w := fun h ↦ hf0 <| by
    have hb_val : (b : R) = 1 - f := Subtype.mk.inj h
    have heb_eq : eb = 1 - f :=
      (congrArg centralCover hb_val).trans (centralCover_of_isCentralProjection hf_cp.one_sub)
    have h1 : eb * f = f := by dsimp only [f]; rw [← mul_assoc, heb.mul_self]
    have h2 : eb * f = 0 := by rw [heb_eq, hf_cp.isStarProjection.one_sub_mul_self]
    exact h1.symm.trans h2
  refine ⟨w, ?_, ?_⟩
  · rw [compl_adj_iff_centralCover_mul_ne_zero,
      centralCover_of_isCentralProjection hf_cp.one_sub, mul_sub, mul_one, heaf, sub_zero]
    exact ⟨haw_ne, hea0⟩
  · rw [compl_adj_iff_centralCover_mul_ne_zero,
      centralCover_of_isCentralProjection hf_cp.one_sub]
    refine ⟨hbw_ne, ?_⟩
    change eb * (1 - f) ≠ 0
    rw [← hea_add_f, add_mul, mul_sub, mul_one, heaf, sub_zero,
      hf_cp.isStarProjection.mul_one_sub_self, add_zero]
    exact hea0

private lemma exists_commonNeighbor_compl_of_adj
    (h6 : 6 ≤ ENat.card (centralProjections R)) {a b : strongZeroDivisorSet R}
    (hab : (strongZeroDivisorGraph R)ᶜ.Adj a b) :
    ∃ w : strongZeroDivisorSet R,
      (strongZeroDivisorGraph R)ᶜ.Adj a w ∧ (strongZeroDivisorGraph R)ᶜ.Adj b w := by
  obtain ⟨_, hmul⟩ := compl_adj_iff_centralCover_mul_ne_zero.mp hab
  obtain ⟨hea0, hea1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  set ea := centralCover (a : R); set eb := centralCover (b : R)
  have hea : IsCentralProjection ea := isCentralProjection_centralCover (a : R)
  have heb : IsCentralProjection eb := isCentralProjection_centralCover (b : R)
  by_cases hcc : ea = eb
  · obtain ⟨f, hf, hf0, hf1, hfea, hf1ea⟩ :=
      exists_centralProjection_notMem_four h6 ea (1 - ea)
    have h1f0 : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
    have h1f1 : 1 - f ≠ 1 := fun h ↦ hf0 (sub_eq_self.mp h)
    have h1f_ea : 1 - f ≠ ea := fun h ↦ hf1ea (by rw [← h, sub_sub_cancel])
    let vf : strongZeroDivisorSet R := ⟨f, hf.mem_strongZeroDivisorSet hf0 hf1⟩
    let v1f : strongZeroDivisorSet R := ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet h1f0 h1f1⟩
    have hcc_vf : centralCover (vf : R) = f := centralCover_of_isCentralProjection hf
    have hcc_v1f : centralCover (v1f : R) = 1 - f := centralCover_of_isCentralProjection hf.one_sub
    by_cases heaf : ea * f = 0
    · have hmul1 : ea * (1 - f) ≠ 0 := by rw [mul_sub, mul_one, heaf, sub_zero]; exact hea0
      refine ⟨v1f, ?_, ?_⟩
      · rw [compl_adj_iff_centralCover_mul_ne_zero, hcc_v1f]
        exact ⟨ne_of_centralCover_ne (hcc_v1f ▸ h1f_ea.symm), hmul1⟩
      · rw [compl_adj_iff_centralCover_mul_ne_zero, hcc_v1f]
        refine ⟨ne_of_centralCover_ne
          (by change eb ≠ _; rw [← hcc, hcc_v1f]; exact h1f_ea.symm), ?_⟩
        change eb * (1 - f) ≠ 0; rwa [← hcc]
    · refine ⟨vf, ?_, ?_⟩
      · rw [compl_adj_iff_centralCover_mul_ne_zero, hcc_vf]
        exact ⟨ne_of_centralCover_ne (hcc_vf ▸ hfea.symm), heaf⟩
      · rw [compl_adj_iff_centralCover_mul_ne_zero, hcc_vf]
        refine ⟨ne_of_centralCover_ne (by change eb ≠ _; rw [← hcc, hcc_vf]; exact hfea.symm), ?_⟩
        change eb * f ≠ 0; rwa [← hcc]
  · by_cases hza : ea * eb = (a : R)
    · exact exists_commonNeighbor_compl_of_mul_eq_left hcc hza
    · by_cases hzb : ea * eb = (b : R)
      · obtain ⟨w, hbw, haw⟩ := exists_commonNeighbor_compl_of_mul_eq_left (Ne.symm hcc)
          ((hea.comm eb).trans hzb)
        exact ⟨w, haw, hbw⟩
      · have hz_cp : IsCentralProjection (ea * eb) := hea.mul heb
        have hz1 : ea * eb ≠ 1 := fun h1 ↦ hea1 <| by
          calc
            ea = ea * (ea * eb) := by rw [h1, mul_one]
            _ = 1 := by rw [← mul_assoc, hea.mul_self, h1]
        let w : strongZeroDivisorSet R := ⟨ea * eb, hz_cp.mem_strongZeroDivisorSet hmul hz1⟩
        refine ⟨w, ?_, ?_⟩
        · rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection hz_cp,
            ← mul_assoc, hea.mul_self]
          exact ⟨fun h ↦ hza (Subtype.mk.inj h).symm, hmul⟩
        · rw [compl_adj_iff_centralCover_mul_ne_zero, centralCover_of_isCentralProjection hz_cp,
            ← hea.comm eb, ← mul_assoc, heb.mul_self, hea.comm eb]
          exact ⟨fun h ↦ hzb (Subtype.mk.inj h).symm, hmul⟩

/-- If the complement strong zero-divisor graph $\Gamma_s^*(R)^c$ of a p.q.-Baer $*$-ring $R$ is
connected, then $\Gamma_s^*(R)^c$ is not a complemented graph. -/
theorem not_isComplementedGraph_compl_of_connected
    (hconn : (strongZeroDivisorGraph R)ᶜ.Connected) :
    ¬ IsComplementedGraph (strongZeroDivisorGraph R)ᶜ := by
  intro hcomp
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b, hb⟩ := isComplementedGraph_iff.mp hcomp a
  obtain ⟨hab, hno⟩ := isOrthogonalVerts_iff.mp hb
  obtain ⟨w, haw, hbw⟩ :=
    exists_commonNeighbor_compl_of_adj (compl_strongZeroDivisorGraph_connected_iff.mp hconn) hab
  exact hno w ⟨haw, hbw⟩

end ConnectedNotComplemented

section StarRingEquivAndZModThreeProd

private lemma mem_strongZeroDivisorSet_map {R S : Type*} [Ring R] [Ring S]
    (ϕ : R ≃+* S) {x : R} (hx : x ∈ strongZeroDivisorSet R) : ϕ x ∈ strongZeroDivisorSet S := by
  obtain ⟨hx0, c, hc0, hkill⟩ := mem_strongZeroDivisorSet_iff_exists.mp hx
  refine mem_strongZeroDivisorSet_iff_exists.mpr
    ⟨fun h ↦ hx0 (ϕ.injective (h.trans ϕ.map_zero.symm)),
      ϕ c, fun h ↦ hc0 (ϕ.injective (h.trans ϕ.map_zero.symm)), fun s ↦ ?_⟩
  calc
    ϕ x * s * ϕ c = ϕ (x * ϕ.symm s * c) := by simp [map_mul]
    _ = 0 := by rw [hkill (ϕ.symm s), map_zero]

/-- Any $*$-ring isomorphism $\phi : R \simeq_{\star+*} S$ induces a graph isomorphism
$\Gamma_s^*(R) \simeq_g \Gamma_s^*(S)$. -/
def strongZeroDivisorGraphIsoOfStarRingEquiv {R S : Type*} [Ring R] [StarRing R]
    [Ring S] [StarRing S] (ϕ : R ≃⋆+* S) :
    strongZeroDivisorGraph R ≃g strongZeroDivisorGraph S where
  toFun a := ⟨ϕ a.1, mem_strongZeroDivisorSet_map ϕ.toRingEquiv a.2⟩
  invFun b := ⟨ϕ.symm b.1, mem_strongZeroDivisorSet_map ϕ.symm.toRingEquiv b.2⟩
  left_inv a := Subtype.ext (ϕ.symm_apply_apply a.1)
  right_inv b := Subtype.ext (ϕ.apply_symm_apply b.1)
  map_rel_iff' := @fun a b ↦ by
    dsimp
    rw [strongZeroDivisorGraph_adj, strongZeroDivisorGraph_adj]
    refine ⟨fun ⟨hne, hkill⟩ ↦ ⟨fun h ↦ by subst h; exact hne rfl, fun r ↦ ?_⟩,
      fun ⟨hne, hkill⟩ ↦ ⟨fun h ↦ hne (Subtype.ext (ϕ.injective (Subtype.mk.inj h))), fun s ↦ ?_⟩⟩
    · apply ϕ.injective
      dsimp at hkill
      calc
        ϕ (a.1 * r * star b.1) = ϕ a.1 * ϕ r * star (ϕ b.1) := by simp [map_mul, map_star]
        _ = ϕ 0 := by rw [hkill (ϕ r), map_zero]
    · dsimp
      calc
        ϕ a.1 * s * star (ϕ b.1) = ϕ (a.1 * ϕ.symm s * star b.1) := by simp [map_mul, map_star]
        _ = 0 := by rw [hkill (ϕ.symm s), map_zero]

/-- The strong zero-divisor vertex set of `ZMod 3 × ZMod 3` is
`{(1, 0), (2, 0), (0, 1), (0, 2)}`. -/
theorem strongZeroDivisorSet_zmod_three_prod :
    strongZeroDivisorSet (ZMod 3 × ZMod 3) = {(1, 0), (2, 0), (0, 1), (0, 2)} := by
  have hdec : ∀ x c : ZMod 3 × ZMod 3, x ≠ 0 → c ≠ 0 → x * c = 0 →
      x = (1, 0) ∨ x = (2, 0) ∨ x = (0, 1) ∨ x = (0, 2) := by decide
  ext x; rw [mem_strongZeroDivisorSet_iff_exists]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, c, hc0, hkill⟩ ↦ hdec x c hx0 hc0 (by simpa using hkill 1), ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨by decide, (0, 1), by decide, fun ⟨_, _⟩ ↦ by ext <;> simp⟩;
     exact ⟨by decide, (0, 1), by decide, fun ⟨_, _⟩ ↦ by ext <;> simp⟩;
     exact ⟨by decide, (1, 0), by decide, fun ⟨_, _⟩ ↦ by ext <;> simp⟩;
     exact ⟨by decide, (1, 0), by decide, fun ⟨_, _⟩ ↦ by ext <;> simp⟩]

/-- The complement strong zero-divisor graph $\Gamma_s^*(\mathbb{Z}_3 \times \mathbb{Z}_3)^c$ is
complemented. -/
theorem isComplementedGraph_compl_zmod_three_prod :
    IsComplementedGraph (strongZeroDivisorGraph (ZMod 3 × ZMod 3))ᶜ := by
  let S := ZMod 3 × ZMod 3
  have hneg_mem : ∀ x : S, x ∈ strongZeroDivisorSet S → -x ∈ strongZeroDivisorSet S := by
    intro x hx
    have hmem : x ∈ ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set S) :=
      strongZeroDivisorSet_zmod_three_prod ▸ hx
    rw [strongZeroDivisorSet_zmod_three_prod]; rcases hmem with rfl | rfl | rfl | rfl <;> decide
  have hadj_iff : ∀ u v : strongZeroDivisorSet S,
      (strongZeroDivisorGraph S)ᶜ.Adj u v ↔ u.1 ≠ v.1 ∧ u.1 * v.1 ≠ 0 := fun u v ↦ by
    rw [SimpleGraph.compl_adj, strongZeroDivisorGraph_adj, ← Subtype.coe_ne_coe]
    refine and_congr_right fun hne ↦ ⟨fun h h0 ↦ h ⟨hne, fun ⟨r₁, r₂⟩ ↦ ?_⟩,
      fun h ⟨_, hkill⟩ ↦ h (by simpa [star_trivial] using hkill 1)⟩
    change u.1 * (r₁, r₂) * v.1 = 0
    rw [mul_comm u.1 (r₁, r₂), mul_assoc, h0, mul_zero]
  have horth_dec : ∀ a c : S,
      a ∈ ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set S) →
      c ∈ ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set S) →
      (a ≠ -a ∧ a * (-a) ≠ 0) ∧ ¬((a ≠ c ∧ a * c ≠ 0) ∧ (-a ≠ c ∧ (-a) * c ≠ 0)) := by
    rintro a c (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  rw [isComplementedGraph_iff]; intro u
  let b : strongZeroDivisorSet S := ⟨-u.1, hneg_mem u.1 u.2⟩
  have hu_mem : u.1 ∈ ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set S) :=
    strongZeroDivisorSet_zmod_three_prod ▸ u.2
  refine ⟨b, isOrthogonalVerts_iff.mpr
    ⟨(hadj_iff u b).mpr (horth_dec u.1 u.1 hu_mem hu_mem).1, fun w ⟨hw1, hw2⟩ ↦ ?_⟩⟩
  have hw_mem : w.1 ∈ ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set S) :=
    strongZeroDivisorSet_zmod_three_prod ▸ w.2
  exact (horth_dec u.1 w.1 hu_mem hw_mem).2 ⟨(hadj_iff u w).mp hw1, (hadj_iff b w).mp hw2⟩

/-- Any $*$-ring isomorphic to $\mathbb{Z}_3 \times \mathbb{Z}_3$ has complemented
$\Gamma_s^*(R)^c$. -/
theorem isComplementedGraph_compl_of_starRingEquiv_zmod_three_prod
    {R : Type*} [Ring R] [StarRing R] (ϕ : R ≃⋆+* ZMod 3 × ZMod 3) :
    IsComplementedGraph (strongZeroDivisorGraph R)ᶜ :=
  (isComplementedGraph_iff_of_iso (isoCompl (strongZeroDivisorGraphIsoOfStarRingEquiv ϕ))).mpr
    isComplementedGraph_compl_zmod_three_prod

private lemma principalRightIdealSet_eq_zero_self_add_of_complemented {R : Type*}
    [Ring R] [StarRing R] [IsPQBaerStarRing R]
    (hcomp : IsComplementedGraph (strongZeroDivisorGraph R)ᶜ)
    {g : R} (hg : IsCentralProjection g) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (hcp : centralProjections R = {0, 1, g, 1 - g}) :
    g + g ≠ 0 ∧ g + g ≠ g ∧ g + g + g = 0 ∧
      principalRightIdealSet g = {0, g, g + g} := by
  let vg : strongZeroDivisorSet R := ⟨g, hg.mem_strongZeroDivisorSet hg0 hg1⟩
  obtain ⟨vu, hvu_orth⟩ := isComplementedGraph_iff.mp hcomp vg
  obtain ⟨hvu_adj, hvu_no⟩ := isOrthogonalVerts_iff.mp hvu_orth
  obtain ⟨hgu_ne_sub, hcc_vu⟩ :=
    (compl_adj_iff_centralCover_eq_of_centralProjections_eq_four hg hg0 hg1 hcp).mp hvu_adj
  have hvg_cc : centralCover (vg : R) = g := centralCover_of_isCentralProjection hg
  have hu_cc : centralCover (vu : R) = g := hcc_vu.symm.trans hvg_cc
  let u : R := vu.1
  have hu_ne_g : u ≠ g := fun h ↦ hgu_ne_sub (Subtype.ext h.symm)
  have hu0 : u ≠ 0 := (mem_strongZeroDivisorSet.mp vu.2).1
  have hclass_eq : centralCoverClass g = {g, u} := by
    ext x
    simp only [mem_centralCoverClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hxg ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      let vx : strongZeroDivisorSet R :=
        ⟨x, centralCoverClass_subset_strongZeroDivisorSet hg0 hg1 hxg⟩
      have hadj1 : (strongZeroDivisorGraph R)ᶜ.Adj vg vx :=
        (compl_adj_iff_centralCover_eq_of_centralProjections_eq_four hg hg0 hg1 hcp).mpr
          ⟨fun h ↦ hnot.1 (Subtype.mk.inj h).symm, hvg_cc.trans hxg.symm⟩
      have hadj2 : (strongZeroDivisorGraph R)ᶜ.Adj vu vx :=
        (compl_adj_iff_centralCover_eq_of_centralProjections_eq_four hg hg0 hg1 hcp).mpr
          ⟨fun h ↦ hnot.2 (Subtype.mk.inj h).symm, hu_cc.trans hxg.symm⟩
      exact hvu_no vx ⟨hadj1, hadj2⟩
    · rintro (rfl | rfl) <;> [exact hvg_cc; exact hu_cc]
  have hgu : g * u = u := by rw [← hu_cc]; exact centralCover_mul_self u
  have hpri_eq : principalRightIdealSet g = {0, g, u} := by
    ext x; rw [mem_principalRightIdealSet_of_isIdempotentElem hg.isIdempotentElem]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hgx ↦ ?_, ?_⟩
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · have hle : centralCover x * g = centralCover x := (centralCover_le_iff hg).mpr hgx
        have hmem_cp : centralCover x ∈ ({0, 1, g, 1 - g} : Set R) :=
          hcp ▸ centralCover_mem_centralProjections x
        rcases hmem_cp with h0 | h1 | hcg | hc1g
        · exact (hx0 (centralCover_eq_zero_iff.mp h0)).elim
        · rw [h1, one_mul] at hle; exact (hg1 hle).elim
        · exact Or.inr (hclass_eq ▸ hcg : x ∈ ({g, u} : Set R))
        · rw [hc1g, hg.isStarProjection.one_sub_mul_self] at hle
          exact (hg1 (sub_eq_zero.mp hle.symm).symm).elim
    · rintro (rfl | rfl | rfl) <;> [exact mul_zero g; exact hg.mul_self; exact hgu]
  have hmem_pri : ∀ x : R, g * x = x → x = 0 ∨ x = g ∨ x = u := fun x hx ↦ by
    have hm : x ∈ ({0, g, u} : Set R) :=
      hpri_eq ▸ (mem_principalRightIdealSet_of_isIdempotentElem hg.isIdempotentElem).mpr hx
    simpa using hm
  have hgg_ne0 : g + g ≠ 0 := fun h2g0 ↦ by
    have hneg_eq : -g = g := neg_eq_iff_add_eq_zero.mpr h2g0
    rcases hmem_pri (u + g) (by rw [mul_add, hgu, hg.mul_self]) with hug0 | hugg | hugu
    · exact hu_ne_g ((eq_neg_of_add_eq_zero_left hug0).trans hneg_eq)
    · exact hu0 (add_eq_right.mp hugg)
    · exact hg0 (add_eq_left.mp hugu)
  have hu_eq_negg : -g = u := by
    rcases hmem_pri (-g) (by rw [mul_neg, hg.mul_self]) with h0 | hgg' | hgu'
    exacts [(hg0 (neg_eq_zero.mp h0)).elim, (hgg_ne0 (neg_eq_iff_add_eq_zero.mp hgg')).elim, hgu']
  have hgg_ne_g : g + g ≠ g := fun h ↦ hg0 (add_eq_right.mp h)
  have hgg_eq_u : g + g = u := by
    rcases hmem_pri (g + g) (by rw [mul_add, hg.mul_self]) with h0 | hgg' | hgu'
    exacts [(hgg_ne0 h0).elim, (hgg_ne_g hgg').elim, hgu']
  have h3g : g + g + g = 0 := by rw [hgg_eq_u, ← hu_eq_negg, neg_add_cancel]
  exact ⟨hgg_ne0, hgg_ne_g, h3g, by rwa [← hgg_eq_u] at hpri_eq⟩

private lemma zmod_three_cases : ∀ m : ZMod 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
private lemma zmodThree_zero_mul {R : Type*} [Ring R] (g : R) :
    (((0 : ZMod 3).val : R) * g) = 0 := by change ((0 : ℕ) : R) * g = 0; simp
private lemma zmodThree_one_mul {R : Type*} [Ring R] (g : R) :
    (((1 : ZMod 3).val : R) * g) = g := by change ((1 : ℕ) : R) * g = g; simp
private lemma zmodThree_two_mul {R : Type*} [Ring R] (g : R) :
    (((2 : ZMod 3).val : R) * g) = g + g := by
  change ((2 : ℕ) : R) * g = g + g; rw [Nat.cast_ofNat, two_mul]

private lemma zmodThree_smul_add {R : Type*} [Ring R] {g : R} (h3g : g + g + g = 0)
    (m n : ZMod 3) : (((m + n).val : R) * g) = (m.val : R) * g + (n.val : R) * g := by
  rcases zmod_three_cases m with rfl | rfl | rfl
  · rw [zero_add, zmodThree_zero_mul, zero_add]
  · rcases zmod_three_cases n with rfl | rfl | rfl
    · rw [add_zero, zmodThree_zero_mul, add_zero]
    · change ((2 : ZMod 3).val : R) * g = _; rw [zmodThree_two_mul, zmodThree_one_mul]
    · change ((0 : ZMod 3).val : R) * g = _
      rw [zmodThree_zero_mul, zmodThree_one_mul, zmodThree_two_mul, ← add_assoc, h3g]
  · rcases zmod_three_cases n with rfl | rfl | rfl
    · rw [add_zero, zmodThree_zero_mul, add_zero]
    · change ((0 : ZMod 3).val : R) * g = _
      rw [zmodThree_zero_mul, zmodThree_two_mul, zmodThree_one_mul, h3g]
    · change ((1 : ZMod 3).val : R) * g = _
      rw [zmodThree_one_mul, zmodThree_two_mul, ← add_assoc, h3g, zero_add]

private lemma zmodThree_smul_mul {R : Type*} [Ring R] {g : R} (hg : IsIdempotentElem g)
    (h3g : g + g + g = 0) (m n : ZMod 3) :
    (((m * n).val : R) * g) = ((m.val : R) * g) * ((n.val : R) * g) := by
  rcases zmod_three_cases m with rfl | rfl | rfl
  · rw [zero_mul, zmodThree_zero_mul, zero_mul]
  · rw [one_mul, zmodThree_one_mul]
    rcases zmod_three_cases n with rfl | rfl | rfl
    · rw [zmodThree_zero_mul, mul_zero]
    · rw [zmodThree_one_mul, hg.eq]
    · rw [zmodThree_two_mul, mul_add, hg.eq]
  · rcases zmod_three_cases n with rfl | rfl | rfl
    · rw [mul_zero, zmodThree_zero_mul, mul_zero]
    · rw [mul_one, zmodThree_two_mul, zmodThree_one_mul, add_mul, hg.eq]
    · change ((1 : ZMod 3).val : R) * g = _
      rw [zmodThree_one_mul, zmodThree_two_mul, add_mul, mul_add, hg.eq,
        ← add_assoc (g + g) g g, h3g, zero_add]

/-- In a p.q.-Baer $*$-ring $R$ possessing at least one vertex $a \in V(\Gamma_s^*(R))$ with
$a \neq C(a)$, the complement graph $\Gamma_s^*(R)^c$ is complemented if and only if $R$ is
$*$-ring isomorphic to $\mathbb{Z}_3 \times \mathbb{Z}_3$. -/
theorem isComplementedGraph_compl_iff_starRingEquiv_zmod_three_prod
    {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]
    (ha : ∃ a : strongZeroDivisorSet R, (a : R) ≠ centralCover (a : R)) :
    IsComplementedGraph (strongZeroDivisorGraph R)ᶜ ↔ Nonempty (R ≃⋆+* ZMod 3 × ZMod 3) := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨ϕ⟩ ↦ isComplementedGraph_compl_of_starRingEquiv_zmod_three_prod ϕ⟩
  obtain ⟨a₀, ha₀⟩ := ha
  have _ : Nontrivial R := ⟨⟨a₀.1, centralCover (a₀ : R), ha₀⟩⟩
  have h4le : 4 ≤ ENat.card (centralProjections R) :=
    nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections.mp ⟨a₀⟩
  have hnconn : ¬ (strongZeroDivisorGraph R)ᶜ.Connected :=
    fun hconn ↦ not_isComplementedGraph_compl_of_connected hconn hcomp
  have hlt6 : ENat.card (centralProjections R) < 6 :=
    not_le.mp (mt compl_strongZeroDivisorGraph_connected_iff.mpr hnconn)
  have hcard4 : ENat.card (centralProjections R) = 4 := by
    rcases card_centralProjections_eq_two_or_four_of_lt_six hlt6 with h2 | h4eq
    · rw [h2] at h4le; exact absurd h4le (by decide)
    · exact h4eq
  obtain ⟨e, he, he0, he1, hcp⟩ := exists_centralProjections_eq_four_of_card_eq_four hcard4
  set f := 1 - e
  have hf : IsCentralProjection f := he.one_sub
  have hf0 : f ≠ 0 := sub_ne_zero.mpr he1.symm
  have hf1 : f ≠ 1 := fun h ↦ he0 (sub_eq_self.mp h)
  have hcp_f : centralProjections R = {0, 1, f, 1 - f} := by
    rw [hcp, show 1 - f = e from sub_sub_cancel 1 e]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨hee_ne0, hee_ne_e, h3e, hpri_e⟩ :=
    principalRightIdealSet_eq_zero_self_add_of_complemented hcomp he he0 he1 hcp
  obtain ⟨hff_ne0, hff_ne_f, h3f, hpri_f⟩ :=
    principalRightIdealSet_eq_zero_self_add_of_complemented hcomp hf hf0 hf1 hcp_f
  have hef : e * f = 0 := he.isStarProjection.mul_one_sub_self
  have hfe : f * e = 0 := he.isStarProjection.one_sub_mul_self
  let toR : ZMod 3 × ZMod 3 → R := fun p ↦ (p.1.val : R) * e + (p.2.val : R) * f
  have hbij : Function.Bijective toR := by
    refine ⟨fun p q hpq ↦ ?_, fun r ↦ ?_⟩
    · have hmul_e : ∀ m n : ZMod 3, e * ((m.val : R) * e + (n.val : R) * f) = (m.val : R) * e :=
        fun m n ↦ by
          rw [mul_add, ← mul_assoc, ← he.comm (m.val : R), mul_assoc, he.mul_self,
            ← mul_assoc, ← he.comm (n.val : R), mul_assoc, hef, mul_zero, add_zero]
      have hmul_f : ∀ m n : ZMod 3, f * ((m.val : R) * e + (n.val : R) * f) = (n.val : R) * f :=
        fun m n ↦ by
          rw [mul_add, ← mul_assoc, ← hf.comm (m.val : R), mul_assoc, hfe, mul_zero,
            ← mul_assoc, ← hf.comm (n.val : R), mul_assoc, hf.mul_self, zero_add]
      have hpq_e : (p.1.val : R) * e = (q.1.val : R) * e := by
        simpa only [toR, hmul_e] using congrArg (e * ·) hpq
      have hpq_f : (p.2.val : R) * f = (q.2.val : R) * f := by
        simpa only [toR, hmul_f] using congrArg (f * ·) hpq
      have hinj_g : ∀ {g : R}, g ≠ 0 → g + g ≠ 0 → g + g ≠ g →
          ∀ a b : ZMod 3, (a.val : R) * g = (b.val : R) * g → a = b := by
        intro g hg_0 hgg_0 hgg_g a b hab
        rcases zmod_three_cases a with rfl | rfl | rfl <;>
          rcases zmod_three_cases b with rfl | rfl | rfl
        · rfl
        · rw [zmodThree_zero_mul, zmodThree_one_mul] at hab; exact (hg_0 hab.symm).elim
        · rw [zmodThree_zero_mul, zmodThree_two_mul] at hab; exact (hgg_0 hab.symm).elim
        · rw [zmodThree_one_mul, zmodThree_zero_mul] at hab; exact (hg_0 hab).elim
        · rfl
        · rw [zmodThree_one_mul, zmodThree_two_mul] at hab; exact (hgg_g hab.symm).elim
        · rw [zmodThree_two_mul, zmodThree_zero_mul] at hab; exact (hgg_0 hab).elim
        · rw [zmodThree_two_mul, zmodThree_one_mul] at hab; exact (hgg_g hab).elim
        · rfl
      exact Prod.ext (hinj_g he0 hee_ne0 hee_ne_e p.1 q.1 hpq_e)
        (hinj_g hf0 hff_ne0 hff_ne_f p.2 q.2 hpq_f)
    · have hex_smul : ∀ (g x : R), x ∈ ({0, g, g + g} : Set R) →
          ∃ m : ZMod 3, (m.val : R) * g = x := fun g x hx ↦ by
        rcases hx with h | h | h <;> rw [h]
        exacts [⟨0, zmodThree_zero_mul g⟩, ⟨1, zmodThree_one_mul g⟩, ⟨2, zmodThree_two_mul g⟩]
      obtain ⟨m, hm⟩ := hex_smul e (e * r) (hpri_e ▸ ⟨r, rfl⟩)
      obtain ⟨n, hn⟩ := hex_smul f (f * r) (hpri_f ▸ ⟨r, rfl⟩)
      refine ⟨(m, n), ?_⟩; change (m.val : R) * e + (n.val : R) * f = r
      rw [hm, hn, ← add_mul]; dsimp only [f]; rw [add_sub_cancel, one_mul]
  let iso : ZMod 3 × ZMod 3 ≃⋆+* R :=
    { toEquiv := Equiv.ofBijective toR hbij
      map_add' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
        change toR (p₁ + q₁, p₂ + q₂) = toR (p₁, p₂) + toR (q₁, q₂); dsimp only [toR]
        rw [zmodThree_smul_add h3e p₁ q₁, zmodThree_smul_add h3f p₂ q₂]; abel
      map_mul' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
        change toR (p₁ * q₁, p₂ * q₂) = toR (p₁, p₂) * toR (q₁, q₂); dsimp only [toR]
        have cross_ef : ∀ m n : ZMod 3, ((m.val : R) * e) * ((n.val : R) * f) = 0 := fun m n ↦ by
          rw [← mul_assoc, mul_assoc (m.val : R) e (n.val : R), ← he.comm (n.val : R),
            ← mul_assoc, mul_assoc _ e f, hef, mul_zero]
        have cross_fe : ∀ m n : ZMod 3, ((m.val : R) * f) * ((n.val : R) * e) = 0 := fun m n ↦ by
          rw [← mul_assoc, mul_assoc (m.val : R) f (n.val : R), ← hf.comm (n.val : R),
            ← mul_assoc, mul_assoc _ f e, hfe, mul_zero]
        rw [add_mul, mul_add, mul_add, cross_ef, cross_fe, add_zero, zero_add,
          zmodThree_smul_mul he.isIdempotentElem h3e p₁ q₁,
          zmodThree_smul_mul hf.isIdempotentElem h3f p₂ q₂]
      map_star' := fun p ↦ by
        change toR (star p) = star (toR p); rw [star_trivial]; dsimp only [toR]
        rw [star_add, star_mul, star_mul, star_natCast, star_natCast, he.star_eq, hf.star_eq,
          ← he.comm (p.1.val : R), ← hf.comm (p.2.val : R)] }
  exact ⟨iso.symm⟩

end StarRingEquivAndZModThreeProd

end ComplementedComplementCharacterization

/-! ### 6. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma centralProjections_zmod_two_eq : centralProjections (ZMod 2) = {0, 1} := by
  ext x; simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun _ ↦ (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x, ?_⟩
  rintro (rfl | rfl) <;> [exact IsCentralProjection.zero; exact IsCentralProjection.one]

private def centralProjectionsProdEquiv (S₁ S₂ : Type*) [Ring S₁] [StarRing S₁]
    [Ring S₂] [StarRing S₂] :
    centralProjections (S₁ × S₂) ≃ centralProjections S₁ × centralProjections S₂ where
  toFun p :=
    (⟨p.1.1, ⟨⟨congrArg Prod.fst p.2.1.1, congrArg Prod.fst p.2.1.2⟩,
        Subring.mem_center_iff.mpr fun r₁ ↦
          congrArg Prod.fst (Subring.mem_center_iff.mp p.2.2 (r₁, 0))⟩⟩,
      ⟨p.1.2, ⟨⟨congrArg Prod.snd p.2.1.1, congrArg Prod.snd p.2.1.2⟩,
        Subring.mem_center_iff.mpr fun r₂ ↦
          congrArg Prod.snd (Subring.mem_center_iff.mp p.2.2 (0, r₂))⟩⟩)
  invFun q :=
    ⟨(q.1.1, q.2.1), ⟨⟨Prod.ext q.1.2.1.1 q.2.2.1.1, Prod.ext q.1.2.1.2 q.2.2.1.2⟩,
      Subring.mem_center_iff.mpr fun r ↦
        Prod.ext (Subring.mem_center_iff.mp q.1.2.2 r.1) (Subring.mem_center_iff.mp q.2.2.2 r.2)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint intended-domain non-vacuity witness on the non-commutative p.q.-Baer $*$-ring
$R = M_2(\mathbb{Z}_6) \times \mathbb{Z}_2$ (under the transpose involution on $M_2(\mathbb{Z}_6)$
and identity involution on $\mathbb{Z}_2$), simultaneously verifying non-commutativity,
$|CP(R)| = 8 \ge 6$, connectedness and cut-vertex existence for $\Gamma_s^*(R)$, and
connectedness, extended diameter $2$, extended girth $3$, and non-complementability for
$\Gamma_s^*(R)^c$. -/
theorem nonvacuity_noncomm_pqBaer_complement_connected :
    let R := Matrix (Fin 2) (Fin 2) (ZMod 6) × ZMod 2
    IsPQBaerStarRing R ∧ (¬ ∀ x y : R, x * y = y * x) ∧
      Nat.card (centralProjections R) = 8 ∧ 6 ≤ ENat.card (centralProjections R) ∧
      (strongZeroDivisorGraph R).Connected ∧ (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) ∧
      (strongZeroDivisorGraph R)ᶜ.Connected ∧ (strongZeroDivisorGraph R)ᶜ.ediam = 2 ∧
      (strongZeroDivisorGraph R)ᶜ.egirth = 3 ∧
      ¬ IsComplementedGraph (strongZeroDivisorGraph R)ᶜ := by
  let M₆ := Matrix (Fin 2) (Fin 2) (ZMod 6)
  have hnc : ¬ ∀ x y : M₆ × ZMod 2, x * y = y * x := fun hall ↦
    (by decide : (Matrix.of ![![(0 : ZMod 6), 1], ![0, 0]], (0 : ZMod 2)) *
      (Matrix.of ![![0, 0], ![1, 0]], 0) ≠ (Matrix.of ![![0, 0], ![1, 0]], 0) *
      (Matrix.of ![![0, 1], ![0, 0]], 0)) (hall _ _)
  have h1_ne0 : (1 : M₆) ≠ 0 := by decide
  have hef_ne : ex3_5_e ≠ ex3_5_f := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [ex3_5_e_def, ex3_5_f_def, Matrix.of_apply, Matrix.cons_val_zero] at h00
    exact absurd h00 (by decide)
  classical
  let eqvM : Fin 4 ≃ centralProjections M₆ :=
    { toFun := fun
        | 0 => ⟨0, .zero⟩ | 1 => ⟨1, .one⟩
        | 2 => ⟨ex3_5_e, isCentralProjection_ex3_5_e⟩
        | 3 => ⟨ex3_5_f, isCentralProjection_ex3_5_f⟩
      invFun := fun p ↦
        if p.1 = 0 then 0 else if p.1 = 1 then 1 else if p.1 = ex3_5_e then 2 else 3
      left_inv := fun
        | 0 => by simp
        | 1 => by simp only [h1_ne0, ↓reduceIte]
        | 2 => by
            dsimp; split_ifs with h0 h1
            exacts [(ex3_5_e_ne_zero h0).elim, (ex3_5_e_ne_one h1).elim, rfl]
        | 3 => by
            dsimp; split_ifs with h0 h1 h2
            exacts [(ex3_5_f_ne_zero h0).elim, (ex3_5_f_ne_one h1).elim, (hef_ne h2.symm).elim, rfl]
      right_inv := fun p ↦ by
        have hp : p.1 ∈ ({0, 1, ex3_5_e, ex3_5_f} : Set M₆) :=
          centralProjections_matrix_fin_two_zmod_six ▸ p.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with h0 | h1 | he | hf <;> apply Subtype.ext
        · simp only [h0, ↓reduceIte]
        · simp only [h1, h1_ne0, ↓reduceIte]
        · dsimp; rw [he]; split_ifs with g0 g1 g2
          exacts [(ex3_5_e_ne_zero g0).elim, (ex3_5_e_ne_one g1).elim, rfl, (g2 rfl).elim]
        · dsimp; rw [hf]; split_ifs with g0 g1 g2
          exacts [(ex3_5_f_ne_zero g0).elim, (ex3_5_f_ne_one g1).elim,
            (hef_ne g2.symm).elim, rfl] }
  let eqvZ : Fin 2 ≃ centralProjections (ZMod 2) :=
    { toFun := fun | 0 => ⟨0, .zero⟩ | 1 => ⟨1, .one⟩
      invFun := fun p ↦ if p.1 = 0 then 0 else 1
      left_inv := fun | 0 => by simp | 1 => by simp
      right_inv := fun p ↦ by
        have hp : p.1 ∈ ({0, 1} : Set (ZMod 2)) := centralProjections_zmod_two_eq ▸ p.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with h0 | h1 <;> apply Subtype.ext <;> [simp [h0]; simp [h1]] }
  let eqvCP : centralProjections (M₆ × ZMod 2) ≃ Fin 4 × Fin 2 :=
    (centralProjectionsProdEquiv M₆ (ZMod 2)).trans (eqvM.symm.prodCongr eqvZ.symm)
  have hnat8 : Nat.card (centralProjections (M₆ × ZMod 2)) = 8 := by
    rw [Nat.card_congr eqvCP, Nat.card_eq_fintype_card]; rfl
  have henat8 : ENat.card (centralProjections (M₆ × ZMod 2)) = 8 := by
    rw [ENat.card_congr eqvCP, ENat.card_eq_coe_fintype_card]; rfl
  have h6 : 6 ≤ ENat.card (centralProjections (M₆ × ZMod 2)) := by rw [henat8]; decide
  have hmem_fst : ∀ A : M₆, A ≠ 0 → (A, (0 : ZMod 2)) ∈ strongZeroDivisorSet (M₆ × ZMod 2) :=
    fun A hA ↦ mem_strongZeroDivisorSet_iff_exists.mpr
      ⟨fun h ↦ hA (congrArg Prod.fst h), (0, 1), by decide,
        fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)⟩
  let v01 : strongZeroDivisorSet (M₆ × ZMod 2) := ⟨(0, 1), mem_strongZeroDivisorSet_iff_exists.mpr
    ⟨by decide, (1, 0), by decide, fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)⟩⟩
  have hadj_v01 : ∀ (u : strongZeroDivisorSet (M₆ × ZMod 2)), u.1.2 = 0 →
      (strongZeroDivisorGraph (M₆ × ZMod 2)).Adj u v01 := fun ⟨⟨u₁, u₂⟩, hu⟩ hu2 ↦
    strongZeroDivisorGraph_adj.mpr
      ⟨fun h ↦ zero_ne_one (hu2.symm.trans (congrArg (Prod.snd ∘ Subtype.val) h)),
        fun ⟨r₁, r₂⟩ ↦ by dsimp at hu2; subst hu2; change (u₁ * r₁ * 0, 0 * r₂ * 1) = (0, 0); simp⟩
  have hreach : ∀ x : strongZeroDivisorSet (M₆ × ZMod 2),
      (strongZeroDivisorGraph (M₆ × ZMod 2)).Reachable x v01 := by
    rintro ⟨⟨x₁, x₂⟩, hx⟩
    by_cases hx2 : x₂ = 0
    · exact (hadj_v01 ⟨(x₁, x₂), hx⟩ hx2).reachable
    · obtain ⟨_, ⟨c₁, c₂⟩, hc0, hkill⟩ := mem_strongZeroDivisorSet_iff_exists.mp hx
      have hx2_1 : x₂ = 1 := (by decide : ∀ w : ZMod 2, w ≠ 0 → w = 1) x₂ hx2
      have hc2 : c₂ = 0 := by simpa [hx2_1] using congrArg Prod.snd (hkill (0, 1))
      have hc1 : c₁ ≠ 0 := fun h1 ↦ hc0 (Prod.ext h1 hc2)
      let vb : strongZeroDivisorSet (M₆ × ZMod 2) :=
        ⟨(star c₁, 0), hmem_fst (star c₁) (star_ne_zero.mpr hc1)⟩
      have hxvb : (strongZeroDivisorGraph (M₆ × ZMod 2)).Adj ⟨(x₁, x₂), hx⟩ vb :=
        strongZeroDivisorGraph_adj.mpr
          ⟨fun h ↦ hx2 (congrArg (Prod.snd ∘ Subtype.val) h), fun ⟨r₁, r₂⟩ ↦ by
            have hk : x₁ * r₁ * c₁ = 0 := congrArg Prod.fst (hkill (r₁, r₂))
            change (x₁ * r₁ * star (star c₁), x₂ * r₂ * star 0) = (0, 0); simp [hk]⟩
      exact hxvb.reachable.trans (hadj_v01 vb rfl).reachable
  have hG_conn : (strongZeroDivisorGraph (M₆ × ZMod 2)).Connected :=
    let _ : Nonempty (strongZeroDivisorSet (M₆ × ZMod 2)) := ⟨v01⟩
    SimpleGraph.Connected.mk fun x y ↦ (hreach x).trans (hreach y).symm
  have hcard3 : 3 ≤ ENat.card (strongZeroDivisorSet (M₆ × ZMod 2)) :=
    three_le_enatCard_of_three_ne
      (x := ⟨(1, 0), hmem_fst 1 h1_ne0⟩)
      (y := ⟨(ex3_5_e, 0), hmem_fst ex3_5_e ex3_5_e_ne_zero⟩)
      (z := ⟨(ex3_5_f, 0), hmem_fst ex3_5_f ex3_5_f_ne_zero⟩)
      (fun h ↦ ex3_5_e_ne_one (congrArg Prod.fst (Subtype.mk.inj h)).symm)
      (fun h ↦ ex3_5_f_ne_one (congrArg Prod.fst (Subtype.mk.inj h)).symm)
      (fun h ↦ hef_ne (congrArg Prod.fst (Subtype.mk.inj h)))
  have hann : rightAnnihilator ({((1 : M₆), (0 : ZMod 2))} : Set (M₆ × ZMod 2)) = {0, (0, 1)} := by
    ext ⟨A, z⟩
    rw [rightAnnihilator_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hA : A = 0 := by simpa using congrArg Prod.fst h
      subst hA
      exact ((by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z).imp (fun hw ↦ by rw [hw]; rfl)
        (fun hw ↦ by rw [hw])
    · rcases h with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
  let boolEqv : Bool ≃ ({0, ((0 : M₆), (1 : ZMod 2))} : Set (M₆ × ZMod 2)) :=
    { toFun := fun b ↦ if b then ⟨(0, 1), Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
      invFun := fun s ↦ decide (s.1.2 = 1)
      left_inv := fun b ↦ by cases b <;> simp
      right_inv := by rintro ⟨s, rfl | rfl⟩ <;> simp }
  have hb2 : ENat.card (rightAnnihilator ({((1 : M₆), (0 : ZMod 2))} : Set (M₆ × ZMod 2))) = 2 := by
    rw [hann, ENat.card_congr boolEqv.symm]; simp
  have hcut : ∃ a, (strongZeroDivisorGraph (M₆ × ZMod 2)).IsCutVertex a :=
    (exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two hcard3).mpr ⟨(1, 0), hb2⟩
  have hGc_conn : (strongZeroDivisorGraph (M₆ × ZMod 2))ᶜ.Connected :=
    compl_strongZeroDivisorGraph_connected_iff.mpr h6
  exact ⟨inferInstance, hnc, hnat8, h6, hG_conn, hcut, hGc_conn,
    ediam_compl_eq_two_of_connected hGc_conn, egirth_compl_eq_three_of_connected hGc_conn,
    not_isComplementedGraph_compl_of_connected hGc_conn⟩

/-- Joint intended-domain non-vacuity witness on $\mathbb{Z}_3 \times \mathbb{Z}_3$, verifying
the p.q.-Baer $*$-ring structure, existence of
$a \in V(\Gamma_s^*(\mathbb{Z}_3 \times \mathbb{Z}_3))$ with $a \neq C(a)$, and complementability
of $\Gamma_s^*(\mathbb{Z}_3 \times \mathbb{Z}_3)^c$. -/
theorem nonvacuity_thm4_14_zmod_three_prod :
    IsPQBaerStarRing (ZMod 3 × ZMod 3) ∧
      (∃ a : strongZeroDivisorSet (ZMod 3 × ZMod 3),
        (a : ZMod 3 × ZMod 3) ≠ centralCover (a : ZMod 3 × ZMod 3)) ∧
      IsComplementedGraph (strongZeroDivisorGraph (ZMod 3 × ZMod 3))ᶜ := by
  have ha_mem : ((2 : ZMod 3), (0 : ZMod 3)) ∈ strongZeroDivisorSet (ZMod 3 × ZMod 3) := by
    rw [strongZeroDivisorSet_zmod_three_prod]; simp
  have hcp10 : IsCentralProjection ((1 : ZMod 3), (0 : ZMod 3)) := by
    rw [isCentralProjection_iff]
    exact ⟨⟨show ((1 : ZMod 3), (0 : ZMod 3)) * (1, 0) = (1, 0) by decide, star_trivial _⟩,
      Subring.mem_center_iff.mpr fun r ↦ mul_comm r _⟩
  have hcc20 : centralCover ((2 : ZMod 3), (0 : ZMod 3)) = (1, 0) := by
    symm; apply HasCentralCover.eq_centralCover; rw [hasCentralCover_iff]
    refine ⟨hcp10, by decide, fun g hg hg20 ↦ ?_⟩
    exact (by decide : ∀ g : ZMod 3 × ZMod 3,
      g * g = g → g * (2, 0) = (2, 0) → (1, 0) * g = (1, 0)) g hg.mul_self hg20
  refine ⟨inferInstance, ⟨⟨(2, 0), ha_mem⟩, ?_⟩, isComplementedGraph_compl_zmod_three_prod⟩
  change ((2 : ZMod 3), (0 : ZMod 3)) ≠ centralCover ((2 : ZMod 3), (0 : ZMod 3))
  rw [hcc20]; decide

end NonVacuityWitnesses

end Papers.arxiv_2408_05949
