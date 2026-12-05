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

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Papers.arxiv_2408_05949.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cut Vertices and Complete Subgraphs in Strong Zero-Divisor Graphs of p.q.-Baer $*$-Rings

This module formalizes under standard Lean axioms the cut-vertex, graph-splitting, atomicity,
pendant-vertex, and clique results of Section 3 of `arXiv:2408.05949` (*Strong zero-divisor graph
of p.q.-Baer $*$-rings*, by Anil Khairnar, Nana Kumbhar, and B. N. Waphare).

## Main declarations

* `Papers.«arxiv-2408.05949».sq_eq_zero_of_isGraphSplit_isClique_zeroDivisorGraph`:
  In any commutative ring $R$, if $\Gamma(R)$ splits into $X$ and $Y$ via $a$ with $|V(X)| > 2$
  and $X$ complete, then $x^2 = 0$ for every $x \in V(X)$.
* `Papers.«arxiv-2408.05949».sq_mem_zero_or_self_of_isGraphSplit_isClique`,
  `Papers.«arxiv-2408.05949».not_isClique_of_isGraphSplit_exists_sq_notMem`,
  `Papers.«arxiv-2408.05949».twoSidedIdeal_verts_union_zero_of_isGraphSplit_isClique_pqBaer`,
  `Papers.«arxiv-2408.05949».not_isClique_of_isGraphSplit_two_lt_card_pqBaer`:
  Idempotent-or-zero restriction on clique splittings of $\Gamma_s^*(R)$ for p.q.-Baer $*$-rings,
  its non-clique contrapositive and two-sided ideal consequence, and the stronger structural fact
  that no side of size $> 2$ in a splitting of $\Gamma_s^*(R)$ for a p.q.-Baer $*$-ring is a
  clique.
* `Papers.«arxiv-2408.05949».centralCover_eq_self_of_isCutVertex`,
  `Papers.«arxiv-2408.05949».isCentralProjection_of_isCutVertex`,
  `Papers.«arxiv-2408.05949».isAtom_centralProjections_of_isCutVertex`:
  Every cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring is a central projection and an atom
  in $CP(R)$.
* `Papers.«arxiv-2408.05949».not_starRing_id_matrix_fin_two_zmod_six`,
  `Papers.«arxiv-2408.05949».ex3_5_e`, `Papers.«arxiv-2408.05949».ex3_5_f`,
  `Papers.«arxiv-2408.05949».centralProjections_matrix_fin_two_zmod_six`,
  `Papers.«arxiv-2408.05949».isAtom_ex3_5_e`,
  `Papers.«arxiv-2408.05949».card_centralCoverClass_ex3_5_f`,
  `Papers.«arxiv-2408.05949».card_centralCoverClass_ex3_5_e`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraphMatrixFinTwoZModSixIso`,
  `Papers.«arxiv-2408.05949».not_isCutVertex_ex3_5_e`:
  Complete analysis of $M_2(\mathbb{Z}_6)$ under the transpose involution, showing
  $\Gamma_s^*(M_2(\mathbb{Z}_6)) \cong K_{80, 15}$ and demonstrating that an atom of $CP(R)$ need
  not be a cut vertex of $\Gamma_s^*(R)$.
* `Papers.«arxiv-2408.05949».IsCutVertex.isPendantVertex_one_sub`,
  `Papers.«arxiv-2408.05949».exists_isPendantVertex_of_exists_isCutVertex`,
  `Papers.«arxiv-2408.05949».exists_card_rightAnnihilator_eq_two_of_exists_isCutVertex`,
  `Papers.«arxiv-2408.05949».counterexample_thm3_6_zmod_two_prod`,
  `Papers.«arxiv-2408.05949».counterexample_cor3_7_zmod_two_prod`,
  `Papers.«arxiv-2408.05949».exists_isCutVertex_iff_exists_isPendantVertex`,
  `Papers.«arxiv-2408.05949».exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two`,
  `Papers.«arxiv-2408.05949».exists_isCutVertex_iff_exists_natCard_rightAnnihilator_eq_two`,
  `Papers.«arxiv-2408.05949».nonvacuity_cutVertex_zmod_two_prod_matrix`:
  Unconditional forward implications from cut vertices to pendant vertices and two-element right
  annihilators, the two-vertex $\mathbb{Z}_2 \times \mathbb{Z}_2$ boundary counterexamples, sharp
  repaired biconditionals for $|V(\Gamma_s^*(R))| \ge 3$ (without finiteness assumptions), and a
  non-commutative witness on $\mathbb{Z}_2 \times M_2(\mathbb{Z}_2)$.
* `Papers.«arxiv-2408.05949».isClique_setOf_isCutVertex`:
  For every p.q.-Baer $*$-ring $R$, the cut vertices of $\Gamma_s^*(R)$ form a clique.

## Source correspondence

* Section 3, `thmc4` (`main.tex`, lines 226–228):
  `sq_eq_zero_of_isGraphSplit_isClique_zeroDivisorGraph`.
* Section 3, `thm6` and Corollary 3.3 (`main.tex`, lines 233–250):
  `sq_mem_zero_or_self_of_isGraphSplit_isClique`,
  `not_isClique_of_isGraphSplit_exists_sq_notMem`,
  `twoSidedIdeal_verts_union_zero_of_isGraphSplit_isClique_pqBaer`,
  `not_isClique_of_isGraphSplit_two_lt_card_pqBaer`.
* Section 3, `thm4` (`main.tex`, lines 254–261):
  `centralCover_eq_self_of_isCutVertex`, `isCentralProjection_of_isCutVertex`,
  `isAtom_centralProjections_of_isCutVertex`.
* Section 3, Example 3.5 and Fig. 2 (`main.tex`, lines 264–288):
  `not_starRing_id_matrix_fin_two_zmod_six`, `ex3_5_e`, `ex3_5_f`,
  `centralProjections_matrix_fin_two_zmod_six`, `isAtom_ex3_5_e`,
  `card_centralCoverClass_ex3_5_f`, `card_centralCoverClass_ex3_5_e`,
  `strongZeroDivisorGraphMatrixFinTwoZModSixIso`, `not_isCutVertex_ex3_5_e`.
* Section 3, `thm5` and Corollary 3.7 (`main.tex`, lines 292–306):
  `IsCutVertex.isPendantVertex_one_sub`, `exists_isPendantVertex_of_exists_isCutVertex`,
  `exists_card_rightAnnihilator_eq_two_of_exists_isCutVertex`,
  `counterexample_thm3_6_zmod_two_prod`, `counterexample_cor3_7_zmod_two_prod`,
  `exists_isCutVertex_iff_exists_isPendantVertex`,
  `exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two`,
  `exists_isCutVertex_iff_exists_natCard_rightAnnihilator_eq_two`.
* Section 3, Theorem 3.8 (`main.tex`, lines 308–314): `isClique_setOf_isCutVertex`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05949

/-! ### 1. Private Graph-Splitting and Cut-Vertex Bridge Helpers -/

section PrivateHelpers

private lemma not_isCutVertex_of_neighbor_dom {V : Type*} {G : SimpleGraph V} {a b : V}
    (hba : b ≠ a) (hdom : ∀ z : V, z ≠ b → G.Adj a z → G.Adj b z) :
    ¬G.IsCutVertex a := by
  classical
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, hua, hwa, ⟨q0⟩, hall⟩
  let p : G.Walk u w := q0.bypass
  have hp : p.IsPath := q0.bypass_isPath
  have hap : a ∈ p.support := hall p
  have hq1 : (p.takeUntil a hap).reverse.IsPath := (hp.takeUntil hap).reverse
  have hq2 : (p.dropUntil a hap).IsPath := hp.dropUntil hap
  rcases h1 : (p.takeUntil a hap).reverse with _ | @⟨_, x, _, hax, r1⟩
  · exact hua rfl
  · rw [h1] at hq1
    rcases h2 : p.dropUntil a hap with _ | @⟨_, y, _, hay, r2⟩
    · exact hwa rfl
    · rw [h2] at hq2
      have hax_supp : a ∉ r1.support := ((SimpleGraph.Walk.cons_isPath_iff hax r1).mp hq1).2
      have hay_supp : a ∉ r2.support := ((SimpleGraph.Walk.cons_isPath_iff hay r2).mp hq2).2
      have hw_xb : ∃ w1 : G.Walk x b, a ∉ w1.support := by
        by_cases hxb : x = b
        · subst hxb; exact ⟨.nil, by simpa using hba.symm⟩
        · exact ⟨(hdom x hxb hax).symm.toWalk, by simp [hax.ne, hba.symm]⟩
      have hw_by : ∃ w2 : G.Walk b y, a ∉ w2.support := by
        by_cases hby : y = b
        · subst hby; exact ⟨.nil, by simpa using hba.symm⟩
        · exact ⟨(hdom y hby hay).toWalk, by simp [hba.symm, hay.ne]⟩
      obtain ⟨w1, hw1⟩ := hw_xb
      obtain ⟨w2, hw2⟩ := hw_by
      have hmem := hall (((r1.reverse.append w1).append w2).append r2)
      simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hmem
      rcases hmem with ((h | h) | h) | h
      · exact hax_supp h
      · exact hw1 h
      · exact hw2 h
      · exact hay_supp h

private lemma isGraphSplit_mem_verts_union {V : Type*} {G : SimpleGraph V}
    {X Y : G.Subgraph} {a : V} (hsplit : IsGraphSplit G X Y a) (v : V) :
    v ∈ X.verts ∪ Y.verts := by
  have htop : (X ⊔ Y).verts = Set.univ := by rw [hsplit.2.1]; rfl
  rw [SimpleGraph.Subgraph.verts_sup] at htop
  exact htop ▸ Set.mem_univ v

private lemma isGraphSplit_mem_left {V : Type*} {G : SimpleGraph V}
    {X Y : G.Subgraph} {a : V} (hsplit : IsGraphSplit G X Y a) :
    a ∈ X.verts :=
  (hsplit.2.2.1.symm ▸ Set.mem_singleton a : a ∈ X.verts ∩ Y.verts).1

private lemma isGraphSplit_mem_left_of_adj {V : Type*} {G : SimpleGraph V}
    {X Y : G.Subgraph} {a x v : V} (hsplit : IsGraphSplit G X Y a)
    (hx : x ∈ X.verts \ {a}) (hadj : G.Adj x v) :
    v ∈ X.verts := by
  by_cases hva : v = a
  · exact hva ▸ isGraphSplit_mem_left hsplit
  · exact (isGraphSplit_mem_verts_union hsplit v).resolve_right
      fun hvY ↦ hsplit.2.2.2.2 x hx v ⟨hvY, hva⟩ hadj

private lemma exists_ne_of_two_lt_enatCard {α : Type*} {S : Set α}
    (hcard : 2 < ENat.card S) (x y : α) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  classical
  by_contra hall
  push Not at hall
  let f : S → Bool := fun s ↦ decide ((s : α) = x)
  have hf : Function.Injective f := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hfeq
    apply Subtype.ext
    by_cases h1 : s₁ = x <;> by_cases h2 : s₂ = x
    · exact h1.trans h2.symm
    · simp [f, h1, h2] at hfeq
    · simp [f, h1, h2] at hfeq
    · exact (hall s₁ hs₁ h1).trans (hall s₂ hs₂ h2).symm
  have hle := ENat.card_le_card_of_injective hf
  rw [show ENat.card Bool = 2 by simp] at hle
  exact not_lt_of_ge hle hcard

private lemma exists_two_ne_of_two_lt_enatCard {α : Type*} {S : Set α}
    (hcard : 2 < ENat.card S) {a : α} :
    ∃ b₁ ∈ S \ {a}, ∃ b₂ ∈ S \ {a}, b₁ ≠ b₂ := by
  obtain ⟨b₁, hb₁S, hb₁a, -⟩ := exists_ne_of_two_lt_enatCard hcard a a
  obtain ⟨b₂, hb₂S, hb₂a, hb₂b₁⟩ := exists_ne_of_two_lt_enatCard hcard a b₁
  exact ⟨b₁, ⟨hb₁S, hb₁a⟩, b₂, ⟨hb₂S, hb₂a⟩, hb₂b₁.symm⟩

private lemma connected_of_nontrivial_centralProjection {R : Type*} [Ring R] [StarRing R]
    [IsPQBaerStarRing R] {e : R} (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    (strongZeroDivisorGraph R).Connected := by
  have h1m0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
  have h1m1 : 1 - e ≠ 1 := fun h ↦ he0 (sub_eq_self.mp h)
  let ve : strongZeroDivisorSet R := ⟨e, he.mem_strongZeroDivisorSet he0 he1⟩
  let v1me : strongZeroDivisorSet R := ⟨1 - e, he.one_sub.mem_strongZeroDivisorSet h1m0 h1m1⟩
  have hadj_pair : (strongZeroDivisorGraph R).Adj v1me ve := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
    change centralCover (1 - e) * centralCover e = 0
    rw [centralCover_of_isCentralProjection he.one_sub, centralCover_of_isCentralProjection he,
      he.isStarProjection.one_sub_mul_self]
  have hreach_ve : ∀ x : strongZeroDivisorSet R, (strongZeroDivisorGraph R).Reachable x ve := by
    intro x
    let c := centralCover (x : R)
    have hc : IsCentralProjection c := isCentralProjection_centralCover (x : R)
    obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp x.2
    let v1mc : strongZeroDivisorSet R :=
      ⟨1 - c, hc.one_sub.mem_strongZeroDivisorSet (sub_ne_zero.mpr hc1.symm)
        (fun h ↦ hc0 (sub_eq_self.mp h))⟩
    have hxv1mc : (strongZeroDivisorGraph R).Adj x v1mc := by
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
      change c * centralCover (1 - c) = 0
      rw [centralCover_of_isCentralProjection hc.one_sub, hc.isStarProjection.mul_one_sub_self]
    by_cases h0 : (1 - c) * e = 0
    · have hv1mc_ve : (strongZeroDivisorGraph R).Adj v1mc ve := by
        rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
        change centralCover (1 - c) * centralCover e = 0
        rwa [centralCover_of_isCentralProjection hc.one_sub,
          centralCover_of_isCentralProjection he]
      exact hxv1mc.reachable.trans hv1mc_ve.reachable
    · have hg : IsCentralProjection ((1 - c) * e) := hc.one_sub.mul he
      have hg_mul : ((1 - c) * e) * (1 - e) = 0 := by
        rw [mul_assoc, he.isStarProjection.mul_one_sub_self, mul_zero]
      have hg1 : (1 - c) * e ≠ 1 := fun h1 ↦ h1m0 (by simpa [h1] using hg_mul)
      let vg : strongZeroDivisorSet R := ⟨(1 - c) * e, hg.mem_strongZeroDivisorSet h0 hg1⟩
      have hxvg : (strongZeroDivisorGraph R).Adj x vg := by
        rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
        change c * centralCover ((1 - c) * e) = 0
        rw [centralCover_of_isCentralProjection hg, ← mul_assoc,
          hc.isStarProjection.mul_one_sub_self, zero_mul]
      have hvg_v1me : (strongZeroDivisorGraph R).Adj vg v1me := by
        rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
        change centralCover ((1 - c) * e) * centralCover (1 - e) = 0
        rwa [centralCover_of_isCentralProjection hg,
          centralCover_of_isCentralProjection he.one_sub]
      exact (hxvg.reachable.trans hvg_v1me.reachable).trans hadj_pair.reachable
  let _ : Nonempty (strongZeroDivisorSet R) := ⟨ve⟩
  exact SimpleGraph.Connected.mk fun x y ↦ (hreach_ve x).trans (hreach_ve y).symm

private lemma isProperlyMaximalAnnihilator_of_isCutVertex_aux {R : Type*} [Ring R] [StarRing R]
    {a : strongZeroDivisorSet R} (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    IsProperlyMaximalAnnihilator (a : R) := by
  rw [isProperlyMaximalAnnihilator_iff]
  refine ⟨a.2.1, fun b0 hb0 hba hsub ↦ ?_⟩
  obtain ⟨_, c, hc0, hac⟩ := mem_strongZeroDivisorSet_iff_exists.mp a.2
  have hc_mem : c ∈ rightAnnihilator (principalRightIdealSet b0) :=
    hsub (mem_rightAnnihilator_principalRightIdealSet_iff.mpr hac)
  let b : strongZeroDivisorSet R := ⟨b0, mem_strongZeroDivisorSet_iff_exists.mpr
    ⟨hb0, c, hc0, mem_rightAnnihilator_principalRightIdealSet_iff.mp hc_mem⟩⟩
  refine not_isCutVertex_of_neighbor_dom (b := b) (fun h ↦ hba (congrArg Subtype.val h))
    (fun z hzb hadj ↦ ?_) ha
  rw [strongZeroDivisorGraph_adj] at hadj ⊢
  exact ⟨hzb.symm, mem_rightAnnihilator_principalRightIdealSet_iff.mp
    (hsub (mem_rightAnnihilator_principalRightIdealSet_iff.mpr hadj.2))⟩

private lemma twoSidedIdeal_pair_of_isCutVertex_aux {R : Type*} [Ring R] [StarRing R]
    {a : strongZeroDivisorSet R} (ha : (strongZeroDivisorGraph R).IsCutVertex a) (r : R) :
    (a : R) * r ∈ ({0, (a : R)} : Set R) := by
  have hmax := (isProperlyMaximalAnnihilator_iff.mp
    (isProperlyMaximalAnnihilator_of_isCutVertex_aux ha)).2
  by_cases h0 : (a : R) * r = 0
  · exact Or.inl h0
  by_cases ha' : (a : R) * r = (a : R)
  · exact Or.inr ha'
  refine (hmax ((a : R) * r) h0 ha' fun x hx ↦ ?_).elim
  rw [mem_rightAnnihilator_principalRightIdealSet_iff] at hx ⊢
  exact fun s ↦ by rw [mul_assoc (a : R) r s]; exact hx (r * s)

private lemma mul_mem_pair_of_isCutVertex_zeroDivisorGraph {R : Type*} [CommRing R]
    {a : Ring.nonZeroZeroDivisors R} (ha : (SimpleGraph.zeroDivisorGraph R).IsCutVertex a)
    (r : R) :
    (a : R) * r = 0 ∨ (a : R) * r = (a : R) := by
  by_cases h0 : (a : R) * r = 0
  · exact Or.inl h0
  by_cases ha' : (a : R) * r = (a : R)
  · exact Or.inr ha'
  exfalso
  obtain ⟨_, c, hc0, hac⟩ := Ring.mem_nonZeroZeroDivisors_iff.mp a.2
  let b : Ring.nonZeroZeroDivisors R := ⟨(a : R) * r, Ring.mem_nonZeroZeroDivisors_iff.mpr
    ⟨h0, c, hc0, by rw [mul_comm (a : R) r, mul_assoc, hac, mul_zero]⟩⟩
  refine not_isCutVertex_of_neighbor_dom (b := b) (fun h ↦ ha' (congrArg Subtype.val h))
    (fun z hzb hadj ↦ ?_) ha
  rw [SimpleGraph.zeroDivisorGraph_adj] at hadj ⊢
  refine ⟨hzb.symm, ?_⟩
  change ((a : R) * r) * (z : R) = 0
  rw [mul_comm (a : R) r, mul_assoc, hadj.2, mul_zero]

end PrivateHelpers

/-! ### 2. Graph Splittings and Complete Subgraphs -/

section GraphSplittings

/-- In a commutative ring $R$, if the zero-divisor graph $\Gamma(R)$ splits into subgraphs $X$ and
$Y$ via a cut vertex $a$ such that $|V(X)| > 2$ and $X$ is a clique, then $x^2 = 0$ for every
$x \in V(X)$. -/
theorem sq_eq_zero_of_isGraphSplit_isClique_zeroDivisorGraph {R : Type*} [CommRing R]
    {X Y : (SimpleGraph.zeroDivisorGraph R).Subgraph} {a : Ring.nonZeroZeroDivisors R}
    (hsplit : IsGraphSplit (SimpleGraph.zeroDivisorGraph R) X Y a)
    (hcard : 2 < ENat.card X.verts)
    (hcliq : (SimpleGraph.zeroDivisorGraph R).IsClique X.verts) :
    ∀ x ∈ X.verts, (x : R) ^ 2 = 0 := by
  have haX : a ∈ X.verts := isGraphSplit_mem_left hsplit
  have ha0 : (a : R) ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp a.2).1
  have ha_sq : (a : R) ^ 2 = 0 := by
    by_contra hsq_ne
    have ha_idem : (a : R) ^ 2 = (a : R) := by
      rcases mul_mem_pair_of_isCutVertex_zeroDivisorGraph hsplit.2.2.2.1 (a : R) with h0 | h1
      · exact (hsq_ne (sq (a : R) ▸ h0)).elim
      · simpa [sq] using h1
    obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := exists_two_ne_of_two_lt_enatCard hcard (a := a)
    have hab₁ : (a : R) * (b₁ : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq haX hb₁.1 (Ne.symm hb₁.2))).2
    have hab₂ : (a : R) * (b₂ : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq haX hb₂.1 (Ne.symm hb₂.2))).2
    have hb₁b₂ : (b₁ : R) * (b₂ : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq hb₁.1 hb₂.1 hb₁₂)).2
    have hb₁0 : (b₁ : R) ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp b₁.2).1
    have hb₂0 : (b₂ : R) ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp b₂.2).1
    have hz0 : (a : R) + (b₁ : R) ≠ 0 := fun h ↦ ha0 <| by
      have hm := congrArg ((a : R) * ·) h
      rwa [mul_zero, mul_add, ← sq, ha_idem, hab₁, add_zero] at hm
    have hz_mul_b₂ : ((a : R) + (b₁ : R)) * (b₂ : R) = 0 := by
      rw [add_mul, hab₂, hb₁b₂, add_zero]
    let z : Ring.nonZeroZeroDivisors R :=
      ⟨(a : R) + (b₁ : R), Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hz0, b₂, hb₂0, hz_mul_b₂⟩⟩
    have hzb₂ : z ≠ b₂ := fun h ↦ ha0 <| by
      have hm := congrArg ((a : R) * ·) (congrArg Subtype.val h)
      rwa [mul_add, ← sq, ha_idem, hab₁, add_zero, hab₂] at hm
    have hza : z ≠ a := fun h ↦ hb₁0 (add_eq_left.mp (congrArg Subtype.val h))
    have hzX : z ∈ X.verts := isGraphSplit_mem_left_of_adj hsplit hb₂
      (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨Ne.symm hzb₂, mul_comm (b₂ : R) _ ▸ hz_mul_b₂⟩)
    have haz0 : (a : R) * ((a : R) + (b₁ : R)) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq haX hzX (Ne.symm hza))).2
    rw [mul_add, ← sq, ha_idem, hab₁, add_zero] at haz0
    exact ha0 haz0
  intro b hbX
  by_cases hba : b = a
  · exact hba ▸ ha_sq
  by_contra hbsq0
  obtain ⟨c, hcX, hca, hcb⟩ := exists_ne_of_two_lt_enatCard hcard a b
  have hb0 : (b : R) ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp b.2).1
  have hc0 : (c : R) ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp c.2).1
  have hab : (a : R) * (b : R) = 0 :=
    (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq haX hbX (Ne.symm hba))).2
  have hac : (a : R) * (c : R) = 0 :=
    (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq haX hcX (Ne.symm hca))).2
  have hbc : (b : R) * (c : R) = 0 :=
    (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq hbX hcX (Ne.symm hcb))).2
  by_cases hbsq_eq : (b : R) ^ 2 = (b : R)
  · have hz0 : (b : R) + (a : R) ≠ 0 := fun h ↦ hb0 <| by
      have hm := congrArg ((b : R) * ·) h
      rwa [mul_zero, mul_add, ← sq, hbsq_eq, mul_comm (b : R) (a : R), hab, add_zero] at hm
    have hzc : ((b : R) + (a : R)) * (c : R) = 0 := by rw [add_mul, hbc, hac, add_zero]
    let z : Ring.nonZeroZeroDivisors R :=
      ⟨(b : R) + (a : R), Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hz0, c, hc0, hzc⟩⟩
    have hzc_ne : z ≠ c := fun h ↦ hb0 <| by
      have hm := congrArg ((b : R) * ·) (congrArg Subtype.val h)
      rwa [mul_add, ← sq, hbsq_eq, mul_comm (b : R) (a : R), hab, add_zero, hbc] at hm
    have hzb_ne : z ≠ b := fun h ↦ ha0 (add_eq_left.mp (congrArg Subtype.val h))
    have hzX : z ∈ X.verts := isGraphSplit_mem_left_of_adj hsplit ⟨hcX, hca⟩
      (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨Ne.symm hzc_ne, mul_comm (c : R) _ ▸ hzc⟩)
    have hzb0 : ((b : R) + (a : R)) * (b : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq hzX hbX hzb_ne)).2
    rw [add_mul, ← sq, hbsq_eq, hab, add_zero] at hzb0
    exact hb0 hzb0
  · have hw_mul_c : (b : R) ^ 2 * (c : R) = 0 := by rw [sq, mul_assoc, hbc, mul_zero]
    let w : Ring.nonZeroZeroDivisors R :=
      ⟨(b : R) ^ 2, Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hbsq0, c, hc0, hw_mul_c⟩⟩
    have hwX : w ∈ X.verts := by
      by_cases hwc : w = c
      · exact hwc ▸ hcX
      · exact isGraphSplit_mem_left_of_adj hsplit ⟨hcX, hca⟩
          (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨Ne.symm hwc, mul_comm (c : R) _ ▸ hw_mul_c⟩)
    have hb_cube : (b : R) ^ 2 * (b : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp
        (hcliq hwX hbX fun h ↦ hbsq_eq (congrArg Subtype.val h))).2
    have hu0 : (b : R) ^ 2 + (b : R) ≠ 0 := fun h ↦ hbsq0 <| by
      have hm := congrArg (· * (b : R)) h
      rwa [zero_mul, add_mul, hb_cube, zero_add, ← sq] at hm
    have hu_mul_c : ((b : R) ^ 2 + (b : R)) * (c : R) = 0 := by
      rw [add_mul, hw_mul_c, hbc, add_zero]
    let u : Ring.nonZeroZeroDivisors R :=
      ⟨(b : R) ^ 2 + (b : R), Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨hu0, c, hc0, hu_mul_c⟩⟩
    have huX : u ∈ X.verts := by
      by_cases huc : u = c
      · exact huc ▸ hcX
      · exact isGraphSplit_mem_left_of_adj hsplit ⟨hcX, hca⟩
          (SimpleGraph.zeroDivisorGraph_adj.mpr ⟨Ne.symm huc, mul_comm (c : R) _ ▸ hu_mul_c⟩)
    have hub_ne : u ≠ b := fun h ↦ hbsq0 (add_eq_right.mp (congrArg Subtype.val h))
    have hub0 : ((b : R) ^ 2 + (b : R)) * (b : R) = 0 :=
      (SimpleGraph.zeroDivisorGraph_adj.mp (hcliq huX hbX hub_ne)).2
    rw [add_mul, hb_cube, zero_add, ← sq] at hub0
    exact hbsq0 hub0

/-- In a p.q.-Baer $*$-ring $R$, if $\Gamma_s^*(R)$ splits into subgraphs $X$ and $Y$ via $a$ such
that $|V(X)| > 2$ and $X$ is a clique, then $b^2 \in \{0, b\}$ for every $b \in V(X) \setminus
\{a\}$. -/
theorem sq_mem_zero_or_self_of_isGraphSplit_isClique {R : Type*} [Ring R] [StarRing R]
    [IsPQBaerStarRing R] {X Y : (strongZeroDivisorGraph R).Subgraph}
    {a : strongZeroDivisorSet R}
    (hsplit : IsGraphSplit (strongZeroDivisorGraph R) X Y a)
    (hcard : 2 < ENat.card X.verts)
    (hcliq : (strongZeroDivisorGraph R).IsClique X.verts) :
    ∀ b ∈ X.verts \ {a}, (b : R) ^ 2 = 0 ∨ (b : R) ^ 2 = (b : R) := by
  intro b hb
  by_contra hnot
  push Not at hnot
  obtain ⟨hbsq0, hbsqb⟩ := hnot
  obtain ⟨c, hcX, hca, hcb⟩ := exists_ne_of_two_lt_enatCard hcard a b
  have hcb_adj : ∀ r : R, (c : R) * r * star (b : R) = 0 :=
    (strongZeroDivisorGraph_adj.mp (hcliq hcX hb.1 hcb)).2
  have hc_bsq : ∀ r : R, (c : R) * r * star ((b : R) ^ 2) = 0 := fun r ↦ by
    calc
      (c : R) * r * star ((b : R) ^ 2) = (c : R) * (r * star (b : R)) * star (b : R) := by
        simp [sq, star_mul, mul_assoc]
      _ = 0 := hcb_adj (r * star (b : R))
  have hw_mem : (b : R) ^ 2 ∈ strongZeroDivisorSet R :=
    mem_strongZeroDivisorSet_iff_exists.mpr ⟨hbsq0, star (c : R), star_ne_zero.mpr c.2.1, fun r ↦ by
      have h := congrArg star (hc_bsq (star r))
      simpa [star_mul, mul_assoc] using h⟩
  let w : strongZeroDivisorSet R := ⟨(b : R) ^ 2, hw_mem⟩
  have hwX : w ∈ X.verts := by
    by_cases hwc : w = c
    · exact hwc ▸ hcX
    · exact isGraphSplit_mem_left_of_adj hsplit ⟨hcX, hca⟩
        (strongZeroDivisorGraph_adj.mpr ⟨Ne.symm hwc, hc_bsq⟩)
  have hbsq_b : ∀ r : R, (b : R) ^ 2 * r * star (b : R) = 0 :=
    (strongZeroDivisorGraph_adj.mp (hcliq hwX hb.1 fun h ↦ hbsqb (congrArg Subtype.val h))).2
  have hu0 : (b : R) ^ 2 + (b : R) ≠ 0 := fun hsum ↦ b.2.1 <| by
    have hneg : (b : R) ^ 2 = -(b : R) := eq_neg_of_add_eq_zero_left hsum
    refine eq_zero_of_mul_star_eq_zero fun r ↦ ?_
    have hr := hbsq_b r
    rwa [hneg, neg_mul, neg_mul, neg_eq_zero] at hr
  have hc_u : ∀ r : R, (c : R) * r * star ((b : R) ^ 2 + (b : R)) = 0 := fun r ↦ by
    rw [star_add, mul_add, hc_bsq r, hcb_adj r, add_zero]
  have hu_mem : (b : R) ^ 2 + (b : R) ∈ strongZeroDivisorSet R :=
    mem_strongZeroDivisorSet_iff_exists.mpr ⟨hu0, star (c : R), star_ne_zero.mpr c.2.1, fun r ↦ by
      have h := congrArg star (hc_u (star r))
      simpa [star_mul, mul_assoc] using h⟩
  let u : strongZeroDivisorSet R := ⟨(b : R) ^ 2 + (b : R), hu_mem⟩
  have huX : u ∈ X.verts := by
    by_cases huc : u = c
    · exact huc ▸ hcX
    · exact isGraphSplit_mem_left_of_adj hsplit ⟨hcX, hca⟩
        (strongZeroDivisorGraph_adj.mpr ⟨Ne.symm huc, hc_u⟩)
  have hub_ne : u ≠ b := fun h ↦ hbsq0 (add_eq_right.mp (congrArg Subtype.val h))
  have hub_adj : ∀ r : R, ((b : R) ^ 2 + (b : R)) * r * star (b : R) = 0 :=
    (strongZeroDivisorGraph_adj.mp (hcliq huX hb.1 hub_ne)).2
  refine b.2.1 (eq_zero_of_mul_star_eq_zero fun r ↦ ?_)
  have hr := hub_adj r
  rwa [add_mul, add_mul, hbsq_b r, zero_add] at hr

/-- If $\Gamma_s^*(R)$ for a p.q.-Baer $*$-ring $R$ splits into $X$ and $Y$ via $a$ with
$|V(X)| > 2$ and there is $b \in V(X) \setminus \{a\}$ with $b^2 \notin \{0, b\}$, then $X$ is not
a clique. -/
theorem not_isClique_of_isGraphSplit_exists_sq_notMem {R : Type*} [Ring R] [StarRing R]
    [IsPQBaerStarRing R] {X Y : (strongZeroDivisorGraph R).Subgraph}
    {a : strongZeroDivisorSet R}
    (hsplit : IsGraphSplit (strongZeroDivisorGraph R) X Y a)
    (hcard : 2 < ENat.card X.verts)
    (hb : ∃ b ∈ X.verts \ {a}, (b : R) ^ 2 ∉ ({0, (b : R)} : Set R)) :
    ¬(strongZeroDivisorGraph R).IsClique X.verts :=
  fun hcliq ↦ let ⟨b, hbX, hbnot⟩ := hb
    hbnot (sq_mem_zero_or_self_of_isGraphSplit_isClique hsplit hcard hcliq b hbX)

end GraphSplittings

/-! ### 3. Cut Vertices Are Atoms in $CP(R)$ -/

section CutVerticesAreAtoms

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- Every cut vertex $a$ of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring coincides with its central
cover $C(a)$. -/
theorem centralCover_eq_self_of_isCutVertex {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    centralCover (a : R) = (a : R) := by
  have hmax := (isProperlyMaximalAnnihilator_iff.mp
    (isProperlyMaximalAnnihilator_of_isCutVertex_aux ha)).2
  by_contra hne
  exact hmax (centralCover (a : R)) (centralCover_eq_zero_iff.not.mpr a.2.1) hne
    (rightAnnihilator_principalRightIdealSet_centralCover (a : R)).symm.subset

/-- Every cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring is a central projection in $R$. -/
theorem isCentralProjection_of_isCutVertex {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    IsCentralProjection (a : R) :=
  centralCover_eq_self_of_isCutVertex ha ▸ isCentralProjection_centralCover (a : R)

/-- Every cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring is an atom in the Boolean algebra
$CP(R)$ of central projections. -/
theorem isAtom_centralProjections_of_isCutVertex {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    IsAtom (⟨(a : R), isCentralProjection_of_isCutVertex ha⟩ : centralProjections R) := by
  rw [isAtom_centralProjections_iff]
  have hmax := (isProperlyMaximalAnnihilator_iff.mp
    (isProperlyMaximalAnnihilator_of_isCutVertex_aux ha)).2
  refine ⟨a.2.1, fun f _ hfa ↦ ?_⟩
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  refine Or.inr (by_contra fun hfa_ne ↦ hmax f hf0 hfa_ne fun x hx ↦ ?_)
  rw [mem_rightAnnihilator_principalRightIdealSet_iff] at hx ⊢
  exact fun r ↦ by rw [← hfa, mul_assoc f (a : R) r, mul_assoc f ((a : R) * r) x, hx r, mul_zero]

/-- In any p.q.-Baer $*$-ring $R$, if $\Gamma_s^*(R)$ splits into subgraphs $X$ and $Y$ via $a$
with $|V(X)| > 2$, then $X$ cannot be a clique. -/
theorem not_isClique_of_isGraphSplit_two_lt_card_pqBaer
    {X Y : (strongZeroDivisorGraph R).Subgraph} {a : strongZeroDivisorSet R}
    (hsplit : IsGraphSplit (strongZeroDivisorGraph R) X Y a)
    (hcard : 2 < ENat.card X.verts) :
    ¬(strongZeroDivisorGraph R).IsClique X.verts := by
  intro hcliq
  have haX : a ∈ X.verts := isGraphSplit_mem_left hsplit
  have ha_cp : IsCentralProjection (a : R) := isCentralProjection_of_isCutVertex hsplit.2.2.2.1
  have ha_cov : centralCover (a : R) = (a : R) := centralCover_eq_self_of_isCutVertex hsplit.2.2.2.1
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := exists_two_ne_of_two_lt_enatCard hcard (a := a)
  have hab₁_adj := (strongZeroDivisorGraph_adj.mp (hcliq haX hb₁.1 (Ne.symm hb₁.2))).2
  have hab₂_adj := (strongZeroDivisorGraph_adj.mp (hcliq haX hb₂.1 (Ne.symm hb₂.2))).2
  have hb₁b₂_adj := (strongZeroDivisorGraph_adj.mp (hcliq hb₁.1 hb₂.1 hb₁₂)).2
  have hab₁_cov : (a : R) * centralCover (b₁ : R) = 0 := by
    have h := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp
      (hcliq haX hb₁.1 (Ne.symm hb₁.2))
    rwa [ha_cov] at h
  have hab₁_mul : (a : R) * (b₁ : R) = 0 := by
    rw [← centralCover_mul_self (b₁ : R), ← mul_assoc, hab₁_cov, zero_mul]
  have hab₂_cov : (a : R) * centralCover (b₂ : R) = 0 := by
    have h := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp
      (hcliq haX hb₂.1 (Ne.symm hb₂.2))
    rwa [ha_cov] at h
  have hab₂_mul : (a : R) * (b₂ : R) = 0 := by
    rw [← centralCover_mul_self (b₂ : R), ← mul_assoc, hab₂_cov, zero_mul]
  have hz0 : (a : R) + (b₁ : R) ≠ 0 := fun h ↦ a.2.1 <| by
    have hm := congrArg ((a : R) * ·) h
    rwa [mul_zero, mul_add, ha_cp.mul_self, hab₁_mul, add_zero] at hm
  have hz_b₂ : ∀ r : R, ((a : R) + (b₁ : R)) * r * star (b₂ : R) = 0 := fun r ↦ by
    rw [add_mul, add_mul, hab₂_adj r, hb₁b₂_adj r, add_zero]
  let z : strongZeroDivisorSet R := ⟨(a : R) + (b₁ : R),
    mem_strongZeroDivisorSet_iff_exists.mpr ⟨hz0, star (b₂ : R), star_ne_zero.mpr b₂.2.1, hz_b₂⟩⟩
  have hzb₂ : z ≠ b₂ := fun h ↦ a.2.1 <| by
    have hm := congrArg ((a : R) * ·) (congrArg Subtype.val h)
    rwa [mul_add, ha_cp.mul_self, hab₁_mul, add_zero, hab₂_mul] at hm
  have hza : z ≠ a := fun h ↦ b₁.2.1 (add_eq_left.mp (congrArg Subtype.val h))
  have hzX : z ∈ X.verts := isGraphSplit_mem_left_of_adj hsplit hb₂
    (strongZeroDivisorGraph_adj.mpr ⟨Ne.symm hzb₂, fun r ↦ by
      calc
        (b₂ : R) * r * star (z : R) = star (((a : R) + (b₁ : R)) * star r * star (b₂ : R)) := by
          change (b₂ : R) * r * star ((a : R) + (b₁ : R)) = _
          simp [star_mul, mul_assoc]
        _ = 0 := by rw [hz_b₂ (star r), star_zero]⟩)
  have haz_adj := (strongZeroDivisorGraph_adj.mp (hcliq haX hzX (Ne.symm hza))).2 1
  change (a : R) * 1 * star ((a : R) + (b₁ : R)) = 0 at haz_adj
  have hab₁_one := hab₁_adj 1
  rw [mul_one] at hab₁_one haz_adj
  rw [star_add, mul_add, ha_cp.star_eq, ha_cp.mul_self, hab₁_one, add_zero] at haz_adj
  exact a.2.1 haz_adj

/-- In a p.q.-Baer $*$-ring $R$, if $\Gamma_s^*(R)$ splits into subgraphs $X$ and $Y$ via $a$ with
$|V(X)| > 2$ and $X$ is a clique, then $V(X) \cup \{0\}$ is a two-sided ideal of $R$. -/
theorem twoSidedIdeal_verts_union_zero_of_isGraphSplit_isClique_pqBaer
    {X Y : (strongZeroDivisorGraph R).Subgraph} {a : strongZeroDivisorSet R}
    (hsplit : IsGraphSplit (strongZeroDivisorGraph R) X Y a)
    (hcard : 2 < ENat.card X.verts)
    (hcliq : (strongZeroDivisorGraph R).IsClique X.verts) :
    ∃ I : TwoSidedIdeal R, (I : Set R) = Subtype.val '' X.verts ∪ {0} :=
  (not_isClique_of_isGraphSplit_two_lt_card_pqBaer hsplit hcard hcliq).elim

end CutVerticesAreAtoms

/-! ### 4. Complete Analysis of $M_2(\mathbb{Z}_6)$ and Non-Cut-Vertex Atoms -/

section MatrixFinTwoZModSix

/-- The non-commutative matrix ring $M_2(\mathbb{Z}_6)$ admits no `StarRing` structure whose
involution is the identity map. -/
theorem not_starRing_id_matrix_fin_two_zmod_six :
    ¬∃ s : StarRing (Matrix (Fin 2) (Fin 2) (ZMod 6)),
      ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 6), @star _ s.toStar M = M := by
  rintro ⟨s, hs⟩
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![0, 1], ![0, 0]]
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![0, 0], ![1, 0]]
  have hmul : E01 * E10 = E10 * E01 := by
    calc
      E01 * E10 = @star _ s.toStar (E01 * E10) := (hs (E01 * E10)).symm
      _ = @star _ s.toStar E10 * @star _ s.toStar E01 := s.star_mul E01 E10
      _ = E10 * E01 := by rw [hs E10, hs E01]
  have h00 := congrFun (congrFun hmul 0) 0
  simp only [E01, E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h00
  exact absurd h00 (by decide)

/-- The diagonal matrix $\mathrm{diag}(3, 3)$ in $M_2(\mathbb{Z}_6)$. -/
def ex3_5_e : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![3, 0], ![0, 3]]

theorem ex3_5_e_def : ex3_5_e = Matrix.of ![![(3 : ZMod 6), 0], ![0, 3]] := rfl

/-- The diagonal matrix $\mathrm{diag}(4, 4)$ in $M_2(\mathbb{Z}_6)$. -/
def ex3_5_f : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![4, 0], ![0, 4]]

theorem ex3_5_f_def : ex3_5_f = Matrix.of ![![(4 : ZMod 6), 0], ![0, 4]] := rfl

private lemma ex3_5_e_eq_ofNat : ex3_5_e = (3 : Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex3_5_e_def, Matrix.ofNat_apply]

private lemma ex3_5_f_eq_ofNat : ex3_5_f = (4 : Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex3_5_f_def, Matrix.ofNat_apply]

private def matrixFinTwoZModSixEquiv :
    Matrix (Fin 2) (Fin 2) (ZMod 6) ≃⋆+*
      Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (starRingEquivMapMatrix
    (zmodChineseRemainderStarRingEquiv (m := 2) (n := 3) (by decide))).trans
    (matrixProdStarRingEquiv (Fin 2) (ZMod 2) (ZMod 3))

private lemma isCentralProjection_map_iff {S T : Type*} [Ring S] [StarRing S]
    [Ring T] [StarRing T] (ϕ : S ≃⋆+* T) (x : S) :
    IsCentralProjection (ϕ x) ↔ IsCentralProjection x := by
  rw [isCentralProjection_iff, isCentralProjection_iff]
  refine ⟨fun ⟨hp, hc⟩ ↦ ?_, fun ⟨hp, hc⟩ ↦ ⟨hp.map ϕ, ?_⟩⟩
  · refine ⟨by simpa using hp.map ϕ.symm, Subring.mem_center_iff.mpr fun r ↦ ?_⟩
    apply EquivLike.injective ϕ
    rw [map_mul, map_mul, Subring.mem_center_iff.mp hc (ϕ r)]
  · refine Subring.mem_center_iff.mpr fun t ↦ ?_
    obtain ⟨r, rfl⟩ := EquivLike.surjective ϕ t
    rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp hc r]

private lemma centralCover_map {S T : Type*} [Ring S] [StarRing S] [IsPQBaerStarRing S]
    [Ring T] [StarRing T] [IsPQBaerStarRing T] (ϕ : S ≃⋆+* T) (x : S) :
    centralCover (ϕ x) = ϕ (centralCover x) := by
  symm
  refine HasCentralCover.eq_centralCover ?_
  rw [hasCentralCover_iff]
  refine ⟨(isCentralProjection_map_iff ϕ _).mpr (isCentralProjection_centralCover x), ?_, ?_⟩
  · rw [← map_mul, centralCover_mul_self]
  · intro g hg hgx
    have hsymm : ϕ.symm g * x = x :=
      EquivLike.injective ϕ (by rw [map_mul, ϕ.apply_symm_apply, hgx])
    have hcov := (centralCover_le_iff ((isCentralProjection_map_iff ϕ.symm g).mpr hg)).mpr hsymm
    simpa [map_mul] using congrArg ϕ hcov

private lemma isCentralProjection_prod_iff {S₁ S₂ : Type*} [Ring S₁] [StarRing S₁]
    [Ring S₂] [StarRing S₂] (x : S₁ × S₂) :
    IsCentralProjection x ↔ IsCentralProjection x.1 ∧ IsCentralProjection x.2 := by
  rw [isCentralProjection_iff, isCentralProjection_iff, isCentralProjection_iff]
  constructor
  · rintro ⟨⟨hidem, hsa⟩, hc⟩
    exact ⟨⟨⟨congrArg Prod.fst hidem, congrArg Prod.fst hsa⟩,
        Subring.mem_center_iff.mpr fun r₁ ↦
          congrArg Prod.fst (Subring.mem_center_iff.mp hc (r₁, 0))⟩,
      ⟨⟨congrArg Prod.snd hidem, congrArg Prod.snd hsa⟩,
        Subring.mem_center_iff.mpr fun r₂ ↦
          congrArg Prod.snd (Subring.mem_center_iff.mp hc (0, r₂))⟩⟩
  · rintro ⟨⟨⟨hi₁, hs₁⟩, hc₁⟩, ⟨⟨hi₂, hs₂⟩, hc₂⟩⟩
    exact ⟨⟨Prod.ext hi₁ hi₂, Prod.ext hs₁ hs₂⟩,
      Subring.mem_center_iff.mpr fun r ↦
        Prod.ext (Subring.mem_center_iff.mp hc₁ r.1) (Subring.mem_center_iff.mp hc₂ r.2)⟩

private lemma centralCover_prod {S₁ S₂ : Type*} [Ring S₁] [StarRing S₁] [IsPQBaerStarRing S₁]
    [Ring S₂] [StarRing S₂] [IsPQBaerStarRing S₂] (x : S₁ × S₂) :
    centralCover x = (centralCover x.1, centralCover x.2) := by
  symm
  refine HasCentralCover.eq_centralCover ?_
  rw [hasCentralCover_iff]
  refine ⟨(isCentralProjection_prod_iff _).mpr
      ⟨isCentralProjection_centralCover x.1, isCentralProjection_centralCover x.2⟩,
    Prod.ext (centralCover_mul_self x.1) (centralCover_mul_self x.2), ?_⟩
  intro g hg hgx
  obtain ⟨hg₁, hg₂⟩ := (isCentralProjection_prod_iff g).mp hg
  exact Prod.ext ((centralCover_le_iff hg₁).mpr (congrArg Prod.fst hgx))
    ((centralCover_le_iff hg₂).mpr (congrArg Prod.snd hgx))

private lemma centralProjections_eq_zero_one_of_isSimpleRing (S : Type*) [Ring S] [StarRing S]
    [IsSimpleRing S] :
    centralProjections S = {0, 1} := by
  ext p
  simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases eq_bot_or_eq_top (rightAnnihilatorTwoSidedIdeal p) with hbot | htop
    · have h1mp : 1 - p ∈ rightAnnihilatorTwoSidedIdeal p := by
        rw [mem_rightAnnihilatorTwoSidedIdeal]
        intro r
        rw [mul_assoc, hp.one_sub.comm r, ← mul_assoc, hp.isStarProjection.mul_one_sub_self,
          zero_mul]
      rw [hbot, TwoSidedIdeal.mem_bot] at h1mp
      exact Or.inr (sub_eq_zero.mp h1mp).symm
    · have h1 : (1 : S) ∈ rightAnnihilatorTwoSidedIdeal p := by simp [htop]
      have hp0 := (mem_rightAnnihilatorTwoSidedIdeal.mp h1) 1
      rw [mul_one, mul_one] at hp0
      exact Or.inl hp0
  · rintro (rfl | rfl) <;> [exact IsCentralProjection.zero; exact IsCentralProjection.one]

private lemma centralCover_eq_one_of_ne_zero_of_isSimpleRing {S : Type*} [Ring S] [StarRing S]
    [IsSimpleRing S] [IsPQBaerStarRing S] {x : S} (hx : x ≠ 0) :
    centralCover x = 1 := by
  have hmem : centralCover x ∈ ({0, 1} : Set S) :=
    centralProjections_eq_zero_one_of_isSimpleRing S ▸ centralCover_mem_centralProjections x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.resolve_left (centralCover_eq_zero_iff.not.mpr hx)

private lemma matrixFinTwoZModSixEquiv_ex3_5_e :
    matrixFinTwoZModSixEquiv ex3_5_e = (1, 0) := by
  have h32 : (3 : ZMod 2) = 1 := by decide
  have h33 : (3 : ZMod 3) = 0 := by decide
  rw [ex3_5_e_eq_ofNat, map_ofNat]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply, h32, h33]

private lemma matrixFinTwoZModSixEquiv_ex3_5_f :
    matrixFinTwoZModSixEquiv ex3_5_f = (0, 1) := by
  have h42 : (4 : ZMod 2) = 0 := by decide
  have h43 : (4 : ZMod 3) = 1 := by decide
  rw [ex3_5_f_eq_ofNat, map_ofNat]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply, h42, h43]

/-- `ex3_5_e` is a central projection in $M_2(\mathbb{Z}_6)$. -/
theorem isCentralProjection_ex3_5_e : IsCentralProjection ex3_5_e := by
  rw [← isCentralProjection_map_iff matrixFinTwoZModSixEquiv, matrixFinTwoZModSixEquiv_ex3_5_e,
    isCentralProjection_prod_iff]
  exact ⟨IsCentralProjection.one, IsCentralProjection.zero⟩

/-- `ex3_5_f` is a central projection in $M_2(\mathbb{Z}_6)$. -/
theorem isCentralProjection_ex3_5_f : IsCentralProjection ex3_5_f := by
  rw [← isCentralProjection_map_iff matrixFinTwoZModSixEquiv, matrixFinTwoZModSixEquiv_ex3_5_f,
    isCentralProjection_prod_iff]
  exact ⟨IsCentralProjection.zero, IsCentralProjection.one⟩

/-- The central projections of $M_2(\mathbb{Z}_6)$ under the transpose involution are precisely
$\{0, 1, \mathrm{diag}(3, 3), \mathrm{diag}(4, 4)\}$. -/
theorem centralProjections_matrix_fin_two_zmod_six :
    centralProjections (Matrix (Fin 2) (Fin 2) (ZMod 6)) = {0, 1, ex3_5_e, ex3_5_f} := by
  ext M
  simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hM
    have hprod := (isCentralProjection_prod_iff _).mp
      ((isCentralProjection_map_iff matrixFinTwoZModSixEquiv M).mpr hM)
    have h1 : (matrixFinTwoZModSixEquiv M).1 ∈ ({0, 1} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
      centralProjections_eq_zero_one_of_isSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ▸
        mem_centralProjections.mpr hprod.1
    have h2 : (matrixFinTwoZModSixEquiv M).2 ∈ ({0, 1} : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) :=
      centralProjections_eq_zero_one_of_isSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) ▸
        mem_centralProjections.mpr hprod.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
    · exact Or.inl <| EquivLike.injective matrixFinTwoZModSixEquiv <|
        (Prod.ext h10 h20).trans (map_zero matrixFinTwoZModSixEquiv).symm
    · exact Or.inr <| Or.inr <| Or.inr <| EquivLike.injective matrixFinTwoZModSixEquiv <|
        (Prod.ext h10 h21).trans matrixFinTwoZModSixEquiv_ex3_5_f.symm
    · exact Or.inr <| Or.inr <| Or.inl <| EquivLike.injective matrixFinTwoZModSixEquiv <|
        (Prod.ext h11 h20).trans matrixFinTwoZModSixEquiv_ex3_5_e.symm
    · exact Or.inr <| Or.inl <| EquivLike.injective matrixFinTwoZModSixEquiv <|
        (Prod.ext h11 h21).trans (map_one matrixFinTwoZModSixEquiv).symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact IsCentralProjection.zero
    · exact IsCentralProjection.one
    · exact isCentralProjection_ex3_5_e
    · exact isCentralProjection_ex3_5_f

theorem ex3_5_e_ne_zero : ex3_5_e ≠ 0 := fun h ↦ by
  have hm := congrArg (Prod.fst ∘ matrixFinTwoZModSixEquiv) h
  simp [matrixFinTwoZModSixEquiv_ex3_5_e] at hm

theorem ex3_5_e_ne_one : ex3_5_e ≠ 1 := fun h ↦ by
  have hm := congrArg (Prod.snd ∘ matrixFinTwoZModSixEquiv) h
  simp [matrixFinTwoZModSixEquiv_ex3_5_e] at hm

theorem ex3_5_f_ne_zero : ex3_5_f ≠ 0 := fun h ↦ by
  have hm := congrArg (Prod.snd ∘ matrixFinTwoZModSixEquiv) h
  simp [matrixFinTwoZModSixEquiv_ex3_5_f] at hm

theorem ex3_5_f_ne_one : ex3_5_f ≠ 1 := fun h ↦ by
  have hm := congrArg (Prod.fst ∘ matrixFinTwoZModSixEquiv) h
  simp [matrixFinTwoZModSixEquiv_ex3_5_f] at hm

theorem ex3_5_e_mul_ex3_5_f : ex3_5_e * ex3_5_f = 0 :=
  EquivLike.injective matrixFinTwoZModSixEquiv <| by
    rw [map_mul, map_zero, matrixFinTwoZModSixEquiv_ex3_5_e, matrixFinTwoZModSixEquiv_ex3_5_f]
    ext <;> simp

/-- `ex3_5_e` is an atom in the lattice $CP(M_2(\mathbb{Z}_6))$. -/
theorem isAtom_ex3_5_e :
    IsAtom (⟨ex3_5_e, isCentralProjection_ex3_5_e⟩ :
      centralProjections (Matrix (Fin 2) (Fin 2) (ZMod 6))) := by
  rw [isAtom_centralProjections_iff]
  refine ⟨ex3_5_e_ne_zero, fun g hg hge ↦ ?_⟩
  change g * ex3_5_e = g at hge
  change g = 0 ∨ g = ex3_5_e
  have hg_mem : g ∈ ({0, 1, ex3_5_e, ex3_5_f} : Set (Matrix (Fin 2) (Fin 2) (ZMod 6))) :=
    centralProjections_matrix_fin_two_zmod_six ▸ mem_centralProjections.mpr hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg_mem
  rcases hg_mem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [one_mul] at hge; exact Or.inr hge.symm
  · exact Or.inr rfl
  · rw [← isCentralProjection_ex3_5_f.comm ex3_5_e, ex3_5_e_mul_ex3_5_f] at hge
    exact Or.inl hge.symm

/-- `ex3_5_e` belongs to $V(\Gamma_s^*(M_2(\mathbb{Z}_6)))$. -/
theorem ex3_5_e_mem_strongZeroDivisorSet :
    ex3_5_e ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  isCentralProjection_ex3_5_e.mem_strongZeroDivisorSet ex3_5_e_ne_zero ex3_5_e_ne_one

/-- `ex3_5_f` belongs to $V(\Gamma_s^*(M_2(\mathbb{Z}_6)))$. -/
theorem ex3_5_f_mem_strongZeroDivisorSet :
    ex3_5_f ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  isCentralProjection_ex3_5_f.mem_strongZeroDivisorSet ex3_5_f_ne_zero ex3_5_f_ne_one

private noncomputable def centralCoverClassEx3_5_fEquiv :
    centralCoverClass ex3_5_f ≃ {B : Matrix (Fin 2) (Fin 2) (ZMod 3) // B ≠ 0} where
  toFun M := ⟨(matrixFinTwoZModSixEquiv M.1).2, fun hB0 ↦ by
    have hcov := centralCover_map matrixFinTwoZModSixEquiv M.1
    rw [M.2, matrixFinTwoZModSixEquiv_ex3_5_f, centralCover_prod, hB0, centralCover_zero] at hcov
    exact one_ne_zero (congrArg Prod.snd hcov).symm⟩
  invFun B := ⟨matrixFinTwoZModSixEquiv.symm (0, B.1), by
    rw [mem_centralCoverClass]
    apply EquivLike.injective matrixFinTwoZModSixEquiv
    rw [← centralCover_map, matrixFinTwoZModSixEquiv.apply_symm_apply,
      matrixFinTwoZModSixEquiv_ex3_5_f, centralCover_prod, centralCover_zero,
      centralCover_eq_one_of_ne_zero_of_isSimpleRing B.2]⟩
  left_inv M := by
    ext1
    have hcov := centralCover_map matrixFinTwoZModSixEquiv M.1
    rw [M.2, matrixFinTwoZModSixEquiv_ex3_5_f, centralCover_prod] at hcov
    have h1 : (matrixFinTwoZModSixEquiv M.1).1 = 0 :=
      centralCover_eq_zero_iff.mp (congrArg Prod.fst hcov)
    calc
      matrixFinTwoZModSixEquiv.symm (0, (matrixFinTwoZModSixEquiv M.1).2)
        = matrixFinTwoZModSixEquiv.symm (matrixFinTwoZModSixEquiv M.1) := by
            congr 1; exact Prod.ext h1.symm rfl
      _ = M.1 := matrixFinTwoZModSixEquiv.symm_apply_apply M.1
  right_inv B := by ext1; simp

private noncomputable def centralCoverClassEx3_5_eEquiv :
    centralCoverClass ex3_5_e ≃ {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A ≠ 0} where
  toFun M := ⟨(matrixFinTwoZModSixEquiv M.1).1, fun hA0 ↦ by
    have hcov := centralCover_map matrixFinTwoZModSixEquiv M.1
    rw [M.2, matrixFinTwoZModSixEquiv_ex3_5_e, centralCover_prod, hA0, centralCover_zero] at hcov
    exact one_ne_zero (congrArg Prod.fst hcov).symm⟩
  invFun A := ⟨matrixFinTwoZModSixEquiv.symm (A.1, 0), by
    rw [mem_centralCoverClass]
    apply EquivLike.injective matrixFinTwoZModSixEquiv
    rw [← centralCover_map, matrixFinTwoZModSixEquiv.apply_symm_apply,
      matrixFinTwoZModSixEquiv_ex3_5_e, centralCover_prod, centralCover_zero,
      centralCover_eq_one_of_ne_zero_of_isSimpleRing A.2]⟩
  left_inv M := by
    ext1
    have hcov := centralCover_map matrixFinTwoZModSixEquiv M.1
    rw [M.2, matrixFinTwoZModSixEquiv_ex3_5_e, centralCover_prod] at hcov
    have h2 : (matrixFinTwoZModSixEquiv M.1).2 = 0 :=
      centralCover_eq_zero_iff.mp (congrArg Prod.snd hcov)
    calc
      matrixFinTwoZModSixEquiv.symm ((matrixFinTwoZModSixEquiv M.1).1, 0)
        = matrixFinTwoZModSixEquiv.symm (matrixFinTwoZModSixEquiv M.1) := by
            congr 1; exact Prod.ext rfl h2.symm
      _ = M.1 := matrixFinTwoZModSixEquiv.symm_apply_apply M.1
  right_inv A := by ext1; simp

private lemma natCard_ne_zero_eq {α : Type*} [Fintype α] [Zero α] :
    Nat.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  classical
  let e : {x : α // x ≠ 0} ≃ {x : α // x ∈ (Finset.univ : Finset α).erase 0} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

private lemma card_matrix_fin_two (n : ℕ) [NeZero n] :
    Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod n)) = n ^ 4 := by
  have heq : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod n)) =
      Fintype.card (Fin 2 → Fin 2 → ZMod n) := rfl
  rw [heq, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- The central cover class $C_f$ of $f = \mathrm{diag}(4, 4)$ in $M_2(\mathbb{Z}_6)$ has
cardinality $80$. -/
theorem card_centralCoverClass_ex3_5_f :
    Nat.card (centralCoverClass ex3_5_f) = 80 := by
  rw [Nat.card_congr centralCoverClassEx3_5_fEquiv, natCard_ne_zero_eq, card_matrix_fin_two 3]; rfl

/-- The central cover class $C_e$ of $e = \mathrm{diag}(3, 3)$ in $M_2(\mathbb{Z}_6)$ has
cardinality $15$. -/
theorem card_centralCoverClass_ex3_5_e :
    Nat.card (centralCoverClass ex3_5_e) = 15 := by
  rw [Nat.card_congr centralCoverClassEx3_5_eEquiv, natCard_ne_zero_eq, card_matrix_fin_two 2]; rfl

/-- Every strong zero-divisor in $M_2(\mathbb{Z}_6)$ has central cover equal to `ex3_5_f` or
`ex3_5_e`. -/
theorem centralCover_eq_ex3_5_f_or_ex3_5_e
    {M : Matrix (Fin 2) (Fin 2) (ZMod 6)}
    (hM : M ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6))) :
    centralCover M = ex3_5_f ∨ centralCover M = ex3_5_e := by
  obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp hM
  have hcp : centralCover M ∈ ({0, 1, ex3_5_e, ex3_5_f} : Set (Matrix (Fin 2) (Fin 2) (ZMod 6))) :=
    centralProjections_matrix_fin_two_zmod_six ▸ centralCover_mem_centralProjections M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcp
  rcases hcp with h0 | h1 | he | hf
  · exact (hc0 h0).elim
  · exact (hc1 h1).elim
  · exact Or.inr he
  · exact Or.inl hf

/-- Explicit graph isomorphism $\Gamma_s^*(M_2(\mathbb{Z}_6)) \cong K_{80, 15}$ between the strong
zero-divisor graph of $M_2(\mathbb{Z}_6)$ and the complete bipartite graph on $C_f$ and $C_e$. -/
noncomputable def strongZeroDivisorGraphMatrixFinTwoZModSixIso :
    strongZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 6)) ≃g
      completeBipartiteGraph (centralCoverClass ex3_5_f) (centralCoverClass ex3_5_e) := by
  classical
  have hef_ne : ex3_5_f ≠ ex3_5_e := fun h ↦ by
    have hm := congrArg (Prod.fst ∘ matrixFinTwoZModSixEquiv) h
    simp [matrixFinTwoZModSixEquiv_ex3_5_f, matrixFinTwoZModSixEquiv_ex3_5_e] at hm
  exact SimpleGraph.Iso.symm
    { toFun := fun s ↦ match s with
        | .inl u => ⟨u.1, by
            rw [mem_strongZeroDivisorSet_iff_centralCover, mem_centralCoverClass.mp u.2]
            exact ⟨ex3_5_f_ne_zero, ex3_5_f_ne_one⟩⟩
        | .inr v => ⟨v.1, by
            rw [mem_strongZeroDivisorSet_iff_centralCover, mem_centralCoverClass.mp v.2]
            exact ⟨ex3_5_e_ne_zero, ex3_5_e_ne_one⟩⟩
      invFun := fun x ↦
        if hx : centralCover x.1 = ex3_5_f then .inl ⟨x.1, hx⟩
        else .inr ⟨x.1, (centralCover_eq_ex3_5_f_or_ex3_5_e x.2).resolve_left hx⟩
      left_inv := fun s ↦ by
        rcases s with u | v
        · have hu : centralCover u.1 = ex3_5_f := u.2; simp [hu]
        · have hv : centralCover v.1 ≠ ex3_5_f := fun h ↦ hef_ne (h.symm.trans v.2); simp [hv]
      right_inv := fun x ↦ by by_cases hx : centralCover x.1 = ex3_5_f <;> simp [hx]
      map_rel_iff' := fun {s t} ↦ by
        rcases s with u | v <;> rcases t with u' | v'
        · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (by simp at h)⟩
          have hmul := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp h
          change centralCover u.1 * centralCover u'.1 = 0 at hmul
          rw [mem_centralCoverClass.mp u.2, mem_centralCoverClass.mp u'.2,
            isCentralProjection_ex3_5_f.mul_self] at hmul
          exact ex3_5_f_ne_zero hmul
        · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          change centralCover u.1 * centralCover v'.1 = 0
          rw [mem_centralCoverClass.mp u.2, mem_centralCoverClass.mp v'.2,
            ← isCentralProjection_ex3_5_f.comm ex3_5_e, ex3_5_e_mul_ex3_5_f]
        · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          change centralCover v.1 * centralCover u'.1 = 0
          rw [mem_centralCoverClass.mp v.2, mem_centralCoverClass.mp u'.2, ex3_5_e_mul_ex3_5_f]
        · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (by simp at h)⟩
          have hmul := strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp h
          change centralCover v.1 * centralCover v'.1 = 0 at hmul
          rw [mem_centralCoverClass.mp v.2, mem_centralCoverClass.mp v'.2,
            isCentralProjection_ex3_5_e.mul_self] at hmul
          exact ex3_5_e_ne_zero hmul }

/-- Although `ex3_5_e` is an atom in $CP(M_2(\mathbb{Z}_6))$, it is not a cut vertex of
$\Gamma_s^*(M_2(\mathbb{Z}_6))$. -/
theorem not_isCutVertex_ex3_5_e :
    ¬(strongZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 6))).IsCutVertex
      ⟨ex3_5_e, ex3_5_e_mem_strongZeroDivisorSet⟩ := by
  intro hcut
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![0, 1], ![0, 0]]
  have hmem := twoSidedIdeal_pair_of_isCutVertex_aux hcut E01
  change ex3_5_e * E01 ∈ ({0, ex3_5_e} : Set (Matrix (Fin 2) (Fin 2) (ZMod 6))) at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h0 | he
  · have h01 := congrFun (congrFun h0 0) 1
    simp only [ex3_5_e_def, E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
      mul_one, mul_zero, add_zero] at h01
    exact absurd h01 (by decide)
  · have h01 := congrFun (congrFun he 0) 1
    simp only [ex3_5_e_def, E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero] at h01
    exact absurd h01 (by decide)

end MatrixFinTwoZModSix

/-! ### 5. Cut Vertices, Pendant Vertices, and Two-Element Right Annihilators -/

section PendantAndAnnihilatorCharacterization

section ForwardUnconditional

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then $1 - a$ belongs to
$V(\Gamma_s^*(R))$. -/
theorem one_sub_mem_strongZeroDivisorSet_of_isCutVertex {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    1 - (a : R) ∈ strongZeroDivisorSet R := by
  have ha_cp : IsCentralProjection (a : R) := isCentralProjection_of_isCutVertex ha
  have ha_cov : centralCover (a : R) = (a : R) := centralCover_eq_self_of_isCutVertex ha
  obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  rw [ha_cov] at hc0 hc1
  exact ha_cp.one_sub.mem_strongZeroDivisorSet (sub_ne_zero.mpr hc1.symm)
    (fun h ↦ hc0 (sub_eq_self.mp h))

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then $a$ is the unique
neighbor of $1 - a$ in $\Gamma_s^*(R)$. -/
theorem IsCutVertex.adj_one_sub_iff {a b : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    (strongZeroDivisorGraph R).Adj ⟨1 - (a : R),
      one_sub_mem_strongZeroDivisorSet_of_isCutVertex ha⟩ b ↔ b = a := by
  have ha_cp : IsCentralProjection (a : R) := isCentralProjection_of_isCutVertex ha
  have ha_cov : centralCover (a : R) = (a : R) := centralCover_eq_self_of_isCutVertex ha
  have hatom := (isAtom_centralProjections_iff _).mp (isAtom_centralProjections_of_isCutVertex ha)
  have hmax := (isProperlyMaximalAnnihilator_iff.mp
    (isProperlyMaximalAnnihilator_of_isCutVertex_aux ha)).2
  rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
  change centralCover (1 - (a : R)) * centralCover (b : R) = 0 ↔ b = a
  rw [centralCover_of_isCentralProjection ha_cp.one_sub]
  constructor
  · intro hmul
    rw [sub_mul, one_mul, sub_eq_zero] at hmul
    have hcb_le : centralCover (b : R) * (a : R) = centralCover (b : R) :=
      (ha_cp.comm (centralCover (b : R))).trans hmul.symm
    rcases hatom.2 (centralCover (b : R)) (isCentralProjection_centralCover (b : R)) hcb_le with
      hcb0 | hcba
    · exact ((mem_strongZeroDivisorSet_iff_centralCover.mp b.2).1 hcb0).elim
    · apply Subtype.ext
      by_contra hba
      refine hmax (b : R) b.2.1 hba ?_
      rw [← rightAnnihilator_principalRightIdealSet_centralCover (b : R), hcba]
  · rintro rfl
    rw [ha_cov, ha_cp.isStarProjection.one_sub_mul_self]

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then $1 - a$ is a
pendant vertex of $\Gamma_s^*(R)$. -/
theorem IsCutVertex.isPendantVertex_one_sub {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    IsPendantVertex (strongZeroDivisorGraph R)
      ⟨1 - (a : R), one_sub_mem_strongZeroDivisorSet_of_isCutVertex ha⟩ := by
  rw [isPendantVertex_iff]
  exact ⟨a, (IsCutVertex.adj_one_sub_iff ha).mpr rfl,
    fun b hb ↦ (IsCutVertex.adj_one_sub_iff ha).mp hb⟩

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then
$r_R(\{1 - a\}) = \{0, a\}$. -/
theorem IsCutVertex.rightAnnihilator_one_sub_eq {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    rightAnnihilator ({1 - (a : R)} : Set R) = {0, (a : R)} := by
  have ha_cp : IsCentralProjection (a : R) := isCentralProjection_of_isCutVertex ha
  ext x
  rw [rightAnnihilator_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rw [sub_mul, one_mul, sub_eq_zero] at hx
    exact hx ▸ twoSidedIdeal_pair_of_isCutVertex_aux ha x
  · rintro (rfl | rfl)
    · exact mul_zero _
    · exact ha_cp.isStarProjection.one_sub_mul_self

private noncomputable def pairZeroEquivBool {S : Type*} [Zero S] {x : S} (hx : x ≠ 0) :
    Bool ≃ ({0, x} : Set S) := by
  classical
  exact
    { toFun := fun b ↦ if b then ⟨x, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
      invFun := fun s ↦ decide ((s : S) = x)
      left_inv := fun b ↦ by cases b <;> simp [hx.symm]
      right_inv := by rintro ⟨s, rfl | rfl⟩ <;> simp [hx.symm] }

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then
$|r_R(\{1 - a\})| = 2$ in `ℕ∞`. -/
theorem IsCutVertex.enatCard_rightAnnihilator_one_sub {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    ENat.card (rightAnnihilator ({1 - (a : R)} : Set R)) = 2 := by
  rw [IsCutVertex.rightAnnihilator_one_sub_eq ha,
    ENat.card_congr (pairZeroEquivBool a.2.1).symm]
  simp

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$ in a p.q.-Baer $*$-ring $R$, then
`Nat.card` of $r_R(\{1 - a\})$ equals $2$. -/
theorem IsCutVertex.natCard_rightAnnihilator_one_sub {a : strongZeroDivisorSet R}
    (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    Nat.card (rightAnnihilator ({1 - (a : R)} : Set R)) = 2 := by
  rw [IsCutVertex.rightAnnihilator_one_sub_eq ha,
    Nat.card_congr (pairZeroEquivBool a.2.1).symm]
  simp

/-- Unconditional forward implication: if $\Gamma_s^*(R)$ has a cut vertex, then it has a pendant
vertex. -/
theorem exists_isPendantVertex_of_exists_isCutVertex :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) →
      ∃ b, IsPendantVertex (strongZeroDivisorGraph R) b :=
  fun ⟨_, ha⟩ ↦ ⟨_, IsCutVertex.isPendantVertex_one_sub ha⟩

/-- Unconditional forward implication: if $\Gamma_s^*(R)$ has a cut vertex, then there exists
$b \in R$ whose right annihilator has cardinality $2$ in `ℕ∞`. -/
theorem exists_card_rightAnnihilator_eq_two_of_exists_isCutVertex :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) →
      ∃ b : R, ENat.card (rightAnnihilator ({b} : Set R)) = 2 :=
  fun ⟨a, ha⟩ ↦ ⟨1 - (a : R), IsCutVertex.enatCard_rightAnnihilator_one_sub ha⟩

/-- Unconditional forward implication in `Nat.card`: if $\Gamma_s^*(R)$ has a cut vertex, then
there exists $b \in R$ with `Nat.card (rightAnnihilator {b}) = 2`. -/
theorem exists_natCard_rightAnnihilator_eq_two_of_exists_isCutVertex :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) →
      ∃ b : R, Nat.card (rightAnnihilator ({b} : Set R)) = 2 :=
  fun ⟨a, ha⟩ ↦ ⟨1 - (a : R), IsCutVertex.natCard_rightAnnihilator_one_sub ha⟩

end ForwardUnconditional

section CounterexamplesZModTwoProd

private lemma zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma centralProjections_zmod_two_prod_eq_univ :
    centralProjections (ZMod 2 × ZMod 2) = Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_centralProjections, Set.mem_univ, iff_true, isCentralProjection_prod_iff]
  exact ⟨(zmod_two_eq_zero_or_one x).elim (fun h ↦ h ▸ .zero) (fun h ↦ h ▸ .one),
    (zmod_two_eq_zero_or_one y).elim (fun h ↦ h ▸ .zero) (fun h ↦ h ▸ .one)⟩

private lemma strongZeroDivisorSet_zmod_two_prod_eq :
    strongZeroDivisorSet (ZMod 2 × ZMod 2) = {(1, 0), (0, 1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hcp : IsCentralProjection ((x, y) : ZMod 2 × ZMod 2) :=
    mem_centralProjections.mp (centralProjections_zmod_two_prod_eq_univ ▸ Set.mem_univ _)
  rw [mem_strongZeroDivisorSet_iff_centralCover, centralCover_of_isCentralProjection hcp]
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private lemma not_exists_isCutVertex_zmod_two_prod :
    ¬∃ a, (strongZeroDivisorGraph (ZMod 2 × ZMod 2)).IsCutVertex a := by
  rintro ⟨a, ha⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at ha
  obtain ⟨u, w, hua, hwa, -, hall⟩ := ha
  have hmem2 : ∀ v : strongZeroDivisorSet (ZMod 2 × ZMod 2),
      (v : ZMod 2 × ZMod 2) = (1, 0) ∨ (v : ZMod 2 × ZMod 2) = (0, 1) := fun v ↦ by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (strongZeroDivisorSet_zmod_two_prod_eq ▸ v.2 :
        (v : ZMod 2 × ZMod 2) ∈ ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)))
  have huw : u = w := by
    apply Subtype.ext
    rcases hmem2 a with ha' | ha' <;> rcases hmem2 u with hu' | hu' <;>
      rcases hmem2 w with hw' | hw'
    · exact (hua (Subtype.ext (hu'.trans ha'.symm))).elim
    · exact (hua (Subtype.ext (hu'.trans ha'.symm))).elim
    · exact (hwa (Subtype.ext (hw'.trans ha'.symm))).elim
    · exact hu'.trans hw'.symm
    · exact hu'.trans hw'.symm
    · exact (hwa (Subtype.ext (hw'.trans ha'.symm))).elim
    · exact (hua (Subtype.ext (hu'.trans ha'.symm))).elim
    · exact (hua (Subtype.ext (hu'.trans ha'.symm))).elim
  subst huw
  exact hua (List.mem_singleton.mp (hall .nil)).symm

/-- On $R = \mathbb{Z}_2 \times \mathbb{Z}_2$, $R$ is a p.q.-Baer $*$-ring with $|CP(R)| = 4$ and
$V(\Gamma_s^*(R))$ nonempty, and $\Gamma_s^*(R)$ contains a pendant vertex while having no cut
vertex. -/
theorem counterexample_thm3_6_zmod_two_prod :
    IsPQBaerStarRing (ZMod 2 × ZMod 2) ∧
      ENat.card (centralProjections (ZMod 2 × ZMod 2)) = 4 ∧
      Nonempty (strongZeroDivisorSet (ZMod 2 × ZMod 2)) ∧
      (∃ b, IsPendantVertex (strongZeroDivisorGraph (ZMod 2 × ZMod 2)) b) ∧
      ¬∃ a, (strongZeroDivisorGraph (ZMod 2 × ZMod 2)).IsCutVertex a := by
  have hb_mem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ strongZeroDivisorSet (ZMod 2 × ZMod 2) := by
    rw [strongZeroDivisorSet_zmod_two_prod_eq]; exact Or.inl rfl
  have hc_mem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ strongZeroDivisorSet (ZMod 2 × ZMod 2) := by
    rw [strongZeroDivisorSet_zmod_two_prod_eq]; exact Or.inr rfl
  refine ⟨inferInstance, ?_, ⟨⟨(1, 0), hb_mem⟩⟩, ?_, not_exists_isCutVertex_zmod_two_prod⟩
  · rw [centralProjections_zmod_two_prod_eq_univ, ENat.card_congr (Equiv.Set.univ _)]
    simp [ENat.card_eq_coe_fintype_card]
  · refine ⟨⟨(1, 0), hb_mem⟩, isPendantVertex_iff.mpr ⟨⟨(0, 1), hc_mem⟩, ?_, fun y hy ↦ ?_⟩⟩
    · change (strongZeroDivisorGraph (ZMod 2 × ZMod 2)).Adj ⟨(1, 0), hb_mem⟩ ⟨(0, 1), hc_mem⟩
      rw [strongZeroDivisorGraph_adj]
      exact ⟨fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h),
        fun ⟨_, _⟩ ↦ by ext <;> simp⟩
    · have hy_mem : (y : ZMod 2 × ZMod 2) ∈ ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)) :=
        strongZeroDivisorSet_zmod_two_prod_eq ▸ y.2
      rcases hy_mem with hy1 | hy2
      · exact (hy.ne (Subtype.ext hy1.symm)).elim
      · exact Subtype.ext hy2

/-- On $R = \mathbb{Z}_2 \times \mathbb{Z}_2$, $R$ is a p.q.-Baer $*$-ring with $|CP(R)| = 4$ and
$V(\Gamma_s^*(R))$ nonempty, and there exists $b \in R$ with $|r_R(\{b\})| = 2$ (both in `ℕ∞` and
`Nat.card`) while $\Gamma_s^*(R)$ has no cut vertex. -/
theorem counterexample_cor3_7_zmod_two_prod :
    IsPQBaerStarRing (ZMod 2 × ZMod 2) ∧
      ENat.card (centralProjections (ZMod 2 × ZMod 2)) = 4 ∧
      Nonempty (strongZeroDivisorSet (ZMod 2 × ZMod 2)) ∧
      (∃ b : ZMod 2 × ZMod 2,
        ENat.card (rightAnnihilator ({b} : Set (ZMod 2 × ZMod 2))) = 2 ∧
        Nat.card (rightAnnihilator ({b} : Set (ZMod 2 × ZMod 2))) = 2) ∧
      ¬∃ a, (strongZeroDivisorGraph (ZMod 2 × ZMod 2)).IsCutVertex a := by
  obtain ⟨h1, h2, h3, -, h5⟩ := counterexample_thm3_6_zmod_two_prod
  refine ⟨h1, h2, h3, ⟨(1, 0), ?_⟩, h5⟩
  have hann : rightAnnihilator ({((1 : ZMod 2), (0 : ZMod 2))} : Set (ZMod 2 × ZMod 2)) =
      {0, (0, 1)} := by
    ext ⟨x, y⟩
    rw [rightAnnihilator_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide
  have hne : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
  rw [hann]
  exact ⟨by rw [ENat.card_congr (pairZeroEquivBool hne).symm]; simp,
    by rw [Nat.card_congr (pairZeroEquivBool hne).symm]; simp⟩

end CounterexamplesZModTwoProd

section RepairedBiconditionals

variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- Sharp repaired biconditional: in any p.q.-Baer $*$-ring $R$ with $|V(\Gamma_s^*(R))| \ge 3$,
$\Gamma_s^*(R)$ contains a cut vertex if and only if it contains a pendant vertex. -/
theorem exists_isCutVertex_iff_exists_isPendantVertex
    (hcard : 3 ≤ ENat.card (strongZeroDivisorSet R)) :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) ↔
      ∃ b, IsPendantVertex (strongZeroDivisorGraph R) b := by
  refine ⟨exists_isPendantVertex_of_exists_isCutVertex, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨u, _, huniq⟩ := isPendantVertex_iff.mp hb
  let e : R := centralCover (b : R)
  have he : IsCentralProjection e := isCentralProjection_centralCover (b : R)
  obtain ⟨he0, he1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp b.2
  let w : strongZeroDivisorSet R := ⟨1 - e, he.one_sub.mem_strongZeroDivisorSet
    (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h))⟩
  have hbw : (strongZeroDivisorGraph R).Adj b w := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
    change e * centralCover (1 - e) = 0
    rw [centralCover_of_isCentralProjection he.one_sub, he.isStarProjection.mul_one_sub_self]
  have hw_eq : w = u := huniq w hbw
  have hb_only : ∀ y, (strongZeroDivisorGraph R).Adj b y → y = w :=
    fun y hy ↦ (huniq y hy).trans hw_eq.symm
  have hcard' : 2 < ENat.card (Set.univ : Set (strongZeroDivisorSet R)) := by
    rw [ENat.card_congr (Equiv.Set.univ _)]
    exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hcard
  obtain ⟨z, -, hzb, hzw⟩ := exists_ne_of_two_lt_enatCard hcard' b w
  have hconn := connected_of_nontrivial_centralProjection he he0 he1
  refine ⟨w, SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨b, z, hbw.ne, hzw, hconn.preconnected b z, fun p ↦ ?_⟩⟩
  match p with
  | .nil => exact (hzb rfl).elim
  | .cons (v := y) hadj q =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr ((hb_only y hadj) ▸ q.start_mem_support)

omit [StarRing R] [IsPQBaerStarRing R] in
private lemma eq_pair_zero_of_enatCard_eq_two {S : Set R} (h0 : (0 : R) ∈ S)
    (hcard : ENat.card S = 2) :
    ∃ x : R, x ≠ 0 ∧ S = {0, x} := by
  have _ : Nontrivial S := (ENat.one_lt_card_iff_nontrivial S).mp (by rw [hcard]; decide)
  obtain ⟨⟨x, hxS⟩, hx_ne⟩ := exists_ne (⟨0, h0⟩ : S)
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  refine ⟨x, hx0, ?_⟩
  ext y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hyS ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    let three : Fin 3 → S := ![⟨0, h0⟩, ⟨x, hxS⟩, ⟨y, hyS⟩]
    have hthree : Function.Injective three := by
      intro i j hij
      have hval : (three i : R) = (three j : R) := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [three, hx0, hx0.symm, hnot.1, hnot.1.symm,
        hnot.2, hnot.2.symm] at hval ⊢
    have hle := ENat.card_le_card_of_injective hthree
    rw [show ENat.card (Fin 3) = 3 by simp, hcard] at hle
    exact absurd hle (by decide)
  · rintro (rfl | rfl) <;> assumption

private lemma natCard_eq_two_iff_enatCard_eq_two {α : Type*} :
    Nat.card α = 2 ↔ ENat.card α = 2 := by
  constructor
  · intro h
    have _ : Finite α := by
      by_contra hinf
      have _ : Infinite α := not_finite_iff_infinite.mp hinf
      exact absurd (Nat.card_eq_zero_of_infinite (α := α)) (by omega)
    rw [ENat.card_eq_coe_natCard, h]; rfl
  · intro h
    have _ : Finite α := ENat.card_lt_top.mp (by rw [h]; decide)
    rw [ENat.card_eq_coe_natCard] at h
    exact Nat.cast_injective h

/-- Sharp repaired biconditional: in any p.q.-Baer $*$-ring $R$ with $|V(\Gamma_s^*(R))| \ge 3$,
$\Gamma_s^*(R)$ contains a cut vertex if and only if there exists $b \in R$ with
$|r_R(\{b\})| = 2$ in `ℕ∞`. -/
theorem exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two
    (hcard : 3 ≤ ENat.card (strongZeroDivisorSet R)) :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) ↔
      ∃ b : R, ENat.card (rightAnnihilator ({b} : Set R)) = 2 := by
  refine ⟨exists_card_rightAnnihilator_eq_two_of_exists_isCutVertex, ?_⟩
  rintro ⟨b, hb2⟩
  obtain ⟨x, hx0, hS⟩ := eq_pair_zero_of_enatCard_eq_two (zero_mem_rightAnnihilator _) hb2
  have hmem_iff : ∀ z : R, b * z = 0 ↔ z = 0 ∨ z = x := fun z ↦ by
    simpa using congrArg (z ∈ ·) hS
  have hbx : b * x = 0 := (hmem_iff x).mpr (Or.inr rfl)
  have hxR : ∀ r : R, x * r = 0 ∨ x * r = x := fun r ↦
    (hmem_iff (x * r)).mp (by rw [← mul_assoc, hbx, zero_mul])
  have hx_not_zero : ¬∀ r : R, x * r * star x = 0 :=
    fun h ↦ hx0 (eq_zero_of_mul_star_eq_zero h)
  push Not at hx_not_zero
  obtain ⟨r₀, hr₀⟩ := hx_not_zero
  have hxr₀ : x * r₀ = x := (hxR r₀).resolve_left fun h0 ↦ hr₀ (by rw [h0, zero_mul])
  have hx_star_eq : x * star x = x := (hxR (star x)).resolve_left (by rwa [hxr₀] at hr₀)
  have hsa : star x = x := by
    have h := congrArg star hx_star_eq
    rw [star_mul, star_star] at h
    exact h.symm.trans hx_star_eq
  have hidem : IsIdempotentElem x := by
    change x * x = x; nth_rw 2 [← hsa]; exact hx_star_eq
  have hRx : ∀ r : R, r * x = 0 ∨ r * x = x := fun r ↦ by
    rcases hxR (star r) with h0 | hx'
    · left; have h := congrArg star h0; rwa [star_mul, star_star, hsa, star_zero] at h
    · right; have h := congrArg star hx'; rwa [star_mul, star_star, hsa] at h
  have hx_center : x ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro r
    rcases hRx r with hl0 | hlx <;> rcases hxR r with hr0 | hrx
    · exact hl0.trans hr0.symm
    · exact (hx0 (hidem.eq.symm.trans ((congrArg (· * x) hrx.symm).trans
        ((mul_assoc x r x).trans (by rw [hl0, mul_zero]))))).elim
    · exact (hx0 (hidem.eq.symm.trans ((congrArg (x * ·) hlx.symm).trans
        ((mul_assoc x r x).symm.trans (by rw [hr0, zero_mul]))))).elim
    · exact hlx.trans hrx.symm
  have hx_cp : IsCentralProjection x := ⟨⟨hidem, hsa⟩, hx_center⟩
  have hx1 : x ≠ 1 := fun h1 ↦ by
    have hcp_triv : centralProjections R = {0, 1} := by
      ext e
      simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ ?_, ?_⟩
      · have heR := hxR e; rwa [h1, one_mul] at heR
      · rintro (rfl | rfl) <;> [exact IsCentralProjection.zero; exact IsCentralProjection.one]
    have hemp : IsEmpty (strongZeroDivisorSet R) :=
      isEmpty_strongZeroDivisorSet_iff_centralProjections_eq.mpr hcp_triv
    have hle := ENat.card_le_card_of_injective (α := strongZeroDivisorSet R) (β := Empty)
      (f := fun s ↦ (hemp.false s).elim) (fun s ↦ (hemp.false s).elim)
    rw [show ENat.card Empty = 0 by simp] at hle
    exact absurd (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 3) (hcard.trans hle)) (lt_irrefl _)
  let vx : strongZeroDivisorSet R := ⟨x, hx_cp.mem_strongZeroDivisorSet hx0 hx1⟩
  let v1mx : strongZeroDivisorSet R :=
    ⟨1 - x, hx_cp.one_sub.mem_strongZeroDivisorSet (sub_ne_zero.mpr hx1.symm)
      (fun h ↦ hx0 (sub_eq_self.mp h))⟩
  have hpendant : IsPendantVertex (strongZeroDivisorGraph R) v1mx := by
    rw [isPendantVertex_iff]
    refine ⟨vx, ?_, fun y hy ↦ ?_⟩
    · change (strongZeroDivisorGraph R).Adj v1mx vx
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
      change centralCover (1 - x) * centralCover x = 0
      rw [centralCover_of_isCentralProjection hx_cp.one_sub,
        centralCover_of_isCentralProjection hx_cp, hx_cp.isStarProjection.one_sub_mul_self]
    · change (strongZeroDivisorGraph R).Adj v1mx y at hy
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero] at hy
      change centralCover (1 - x) * centralCover (y : R) = 0 at hy
      rw [centralCover_of_isCentralProjection hx_cp.one_sub] at hy
      have hy_mul : (1 - x) * (y : R) = 0 := by
        rw [← centralCover_mul_self (y : R), ← mul_assoc, hy, zero_mul]
      rw [sub_mul, one_mul, sub_eq_zero] at hy_mul
      have hxy_ne : x * (y : R) ≠ 0 := fun h0 ↦ y.2.1 (hy_mul.trans h0)
      exact Subtype.ext (hy_mul.trans ((hxR (y : R)).resolve_left hxy_ne))
  exact (exists_isCutVertex_iff_exists_isPendantVertex hcard).mpr ⟨v1mx, hpendant⟩

/-- `Nat.card` version of the sharp repaired biconditional: in any p.q.-Baer $*$-ring $R$ with
$|V(\Gamma_s^*(R))| \ge 3$, $\Gamma_s^*(R)$ contains a cut vertex if and only if there exists
$b \in R$ with `Nat.card (rightAnnihilator {b}) = 2`. -/
theorem exists_isCutVertex_iff_exists_natCard_rightAnnihilator_eq_two
    (hcard : 3 ≤ ENat.card (strongZeroDivisorSet R)) :
    (∃ a, (strongZeroDivisorGraph R).IsCutVertex a) ↔
      ∃ b : R, Nat.card (rightAnnihilator ({b} : Set R)) = 2 := by
  simp_rw [natCard_eq_two_iff_enatCard_eq_two]
  exact exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two hcard

/-- Non-vacuity witness on the non-commutative p.q.-Baer $*$-ring
$R = \mathbb{Z}_2 \times M_2(\mathbb{Z}_2)$ verifying non-commutativity,
$3 \le |V(\Gamma_s^*(R))|$, and cut-vertex existence. -/
theorem nonvacuity_cutVertex_zmod_two_prod_matrix :
    IsPQBaerStarRing (ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (∃ x y : ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2), x * y ≠ y * x) ∧
      3 ≤ ENat.card (strongZeroDivisorSet (ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
      ∃ a, (strongZeroDivisorGraph (ZMod 2 × Matrix (Fin 2) (Fin 2) (ZMod 2))).IsCutVertex a := by
  let M₂ := Matrix (Fin 2) (Fin 2) (ZMod 2)
  let E01 : M₂ := Matrix.of ![![0, 1], ![0, 0]]
  let E10 : M₂ := Matrix.of ![![0, 0], ![1, 0]]
  have hnc : ((0 : ZMod 2), E01) * (0, E10) ≠ (0, E10) * (0, E01) := by decide
  have hmem_snd : ∀ A : M₂, A ≠ 0 →
      ((0 : ZMod 2), A) ∈ strongZeroDivisorSet (ZMod 2 × M₂) := fun A hA ↦
    mem_strongZeroDivisorSet_iff_exists.mpr
      ⟨fun h ↦ hA (congrArg Prod.snd h), (1, 0), by decide, fun _ ↦ Prod.ext (by simp) (by simp)⟩
  let v : Fin 3 → strongZeroDivisorSet (ZMod 2 × M₂) :=
    ![⟨(0, 1), hmem_snd 1 (by decide)⟩, ⟨(0, E01), hmem_snd E01 (by decide)⟩,
      ⟨(0, E10), hmem_snd E10 (by decide)⟩]
  have hmat_inj : Function.Injective ![(1 : M₂), E01, E10] := by decide
  have hv_inj : Function.Injective v := fun i j hij ↦ hmat_inj <| by
    have hM := congrArg (Prod.snd ∘ Subtype.val) hij
    fin_cases i <;> fin_cases j <;> exact hM
  have hcard3 : 3 ≤ ENat.card (strongZeroDivisorSet (ZMod 2 × M₂)) := by
    have hle := ENat.card_le_card_of_injective hv_inj
    rwa [show ENat.card (Fin 3) = 3 by simp] at hle
  have hann : rightAnnihilator ({((0 : ZMod 2), (1 : M₂))} : Set (ZMod 2 × M₂)) =
      {0, (1, 0)} := by
    ext ⟨x, A⟩
    rw [rightAnnihilator_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hA : A = 0 := by simpa using congrArg Prod.snd h
      subst hA
      rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (h0 | h1) <;> [rw [h0]; rw [h1]] <;> simp
  have hne10 : ((1 : ZMod 2), (0 : M₂)) ≠ 0 := by decide
  have hb2 : ENat.card (rightAnnihilator ({((0 : ZMod 2), (1 : M₂))} : Set (ZMod 2 × M₂))) = 2 := by
    rw [hann, ENat.card_congr (pairZeroEquivBool hne10).symm]; simp
  exact ⟨inferInstance, ⟨(0, E01), (0, E10), hnc⟩, hcard3,
    (exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two hcard3).mpr ⟨(0, 1), hb2⟩⟩

end RepairedBiconditionals

end PendantAndAnnihilatorCharacterization

/-! ### 6. The Set of Cut Vertices Forms a Complete Subgraph -/

section CutVerticesClique

/-- For any p.q.-Baer $*$-ring $R$, the set of cut vertices of $\Gamma_s^*(R)$ forms a clique in
$\Gamma_s^*(R)$. -/
theorem isClique_setOf_isCutVertex {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R] :
    (strongZeroDivisorGraph R).IsClique {a | (strongZeroDivisorGraph R).IsCutVertex a} := by
  intro e he f hf hef
  have he_cp : IsCentralProjection (e : R) := isCentralProjection_of_isCutVertex he
  have hf_cp : IsCentralProjection (f : R) := isCentralProjection_of_isCutVertex hf
  have he_cov : centralCover (e : R) = (e : R) := centralCover_eq_self_of_isCutVertex he
  have hf_cov : centralCover (f : R) = (f : R) := centralCover_eq_self_of_isCutVertex hf
  rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, he_cov, hf_cov]
  by_contra hmul
  have hg_cp : IsCentralProjection ((e : R) * (f : R)) := he_cp.mul hf_cp
  have hg1 : (e : R) * (f : R) ≠ 1 := fun h1 ↦ by
    have he1 : (e : R) = 1 := by
      calc
        (e : R) = (e : R) * ((e : R) * (f : R)) := by rw [h1, mul_one]
        _ = 1 := by rw [← mul_assoc, he_cp.mul_self, h1]
    exact (mem_strongZeroDivisorSet_iff_centralCover.mp e.2).2 (he_cov.trans he1)
  let g : strongZeroDivisorSet R := ⟨(e : R) * (f : R), hg_cp.mem_strongZeroDivisorSet hmul hg1⟩
  have hge : g = e := by
    apply (IsCutVertex.adj_one_sub_iff he).mp
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
    change centralCover (1 - (e : R)) * centralCover ((e : R) * (f : R)) = 0
    rw [centralCover_of_isCentralProjection he_cp.one_sub,
      centralCover_of_isCentralProjection hg_cp, ← mul_assoc,
      he_cp.isStarProjection.one_sub_mul_self, zero_mul]
  have hgf : g = f := by
    apply (IsCutVertex.adj_one_sub_iff hf).mp
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
    change centralCover (1 - (f : R)) * centralCover ((e : R) * (f : R)) = 0
    rw [centralCover_of_isCentralProjection hf_cp.one_sub,
      centralCover_of_isCentralProjection hg_cp, ← mul_assoc, ← hf_cp.one_sub.comm (e : R),
      mul_assoc, hf_cp.isStarProjection.one_sub_mul_self, mul_zero]
  exact hef (hge.symm.trans hgf)

end CutVerticesClique

end Papers.arxiv_2408_05949
