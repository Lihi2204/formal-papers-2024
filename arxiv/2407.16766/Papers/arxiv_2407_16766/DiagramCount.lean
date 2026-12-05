module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2407_16766.Diagram

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Enumeration of 2-Edge Diagrams, Realizability Boundaries, and Class Counts

Formalizes Example 2.5, Remark 2.6, and Lemma 2.7 from Section 2 of
`anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23): exact enumeration
of 2-edge groupoid diagrams, realizability of all 2-edge diagrams, realizability counterexample and
repaired non-realizability witness for 3-edge diagrams, equivalence-class cardinality bounds,
disjoint configuration counts, and binomial equivalence-class fiber sizes.

## Main declarations

- `Papers.arxiv_2407_16766.GroupoidDiagram.exists_unique_fin5_of_k_eq_two`,
  `Papers.arxiv_2407_16766.card_twoEdgePMGraph`,
  `Papers.arxiv_2407_16766.card_twoEdgeConnectedGraph`,
  `Papers.arxiv_2407_16766.card_twoEdgeUnlabelledGraphs`,
  `Papers.arxiv_2407_16766.card_twoEdgeDiagrams`:
  Example 2.5 (6 unlabelled 2-edge graphs and 294 labelled 2-edge diagrams).
- `Papers.arxiv_2407_16766.every_twoEdgeDiagram_realizable`,
  `Papers.arxiv_2407_16766.every_twoEdgeDiagram_realizable_of_four_le`,
  `Papers.arxiv_2407_16766.remark1Diagram`, `Papers.arxiv_2407_16766.remark1Op`,
  `Papers.arxiv_2407_16766.remark1_example_realizable`,
  `Papers.arxiv_2407_16766.nonRealizableTriangleDiagram`,
  `Papers.arxiv_2407_16766.not_realizable_triangle_aux`,
  `Papers.arxiv_2407_16766.exists_nonRealizable_threeEdgeDiagram`: Remark 2.6 (2-edge
  realizability, realizability of the paper's 3-edge example, and repaired non-realizable 3-edge
  witness).
- `Papers.arxiv_2407_16766.card_configQuotient_le`,
  `Papers.arxiv_2407_16766.card_disjointConfigQuotient_eq_zero_of_lt`,
  `Papers.arxiv_2407_16766.card_disjointConfigQuotient_eq_of_le`,
  `Papers.arxiv_2407_16766.quotientGamma`, `Papers.arxiv_2407_16766.QuotientIsDisjoint`,
  `Papers.arxiv_2407_16766.card_configClass_eq_choose`,
  `Papers.arxiv_2407_16766.card_disjointConfigClass_eq_choose`,
  `Papers.arxiv_2407_16766.quotientConfigEquivSum`,
  `Papers.arxiv_2407_16766.card_quotientConfig_eq_add`:
  Lemma 2.7 quotient bounds, disjoint counts, binomial class sizes, and quotient decomposition.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 2, Example 2.5 (lines 218--220): `GroupoidDiagram.exists_unique_fin5_of_k_eq_two`,
  `card_twoEdgePMGraph`, `card_twoEdgeConnectedGraph`, `card_twoEdgeUnlabelledGraphs`,
  `card_twoEdgeDiagrams`.
- Section 2, Remark 2.6 (`\label{Remark1}`, lines 222--223): `every_twoEdgeDiagram_realizable`,
  `every_twoEdgeDiagram_realizable_of_four_le`, `remark1_example_realizable`,
  `exists_nonRealizable_threeEdgeDiagram`.
- Section 2, Lemma 2.7 (lines 225--231): `card_configQuotient_le`,
  `card_disjointConfigQuotient_eq_of_le`, `card_disjointConfigQuotient_eq_zero_of_lt`,
  `card_configClass_eq_choose`, `card_disjointConfigClass_eq_choose`, `quotientConfigEquivSum`,
  `card_quotientConfig_eq_add`.

## Formalization Notes

- Section 2, Remark 2.6 (`\label{Remark1}`, `anotedef.tex`,
  lines 222--223, `arXiv:2407.16766v1`): First, the three edge labels all print as $\ell(\{a,b\})$
  instead of $\ell(\{a,b\})=T_1$, $\ell(\{b,c\})=T_4$, $\ell(\{a,c\})=T_7$. Second, the triangle
  diagram with labels $(T_1, T_4, T_7)$ on $(\{a,b\}, \{b,c\}, \{a,c\})$ is realizable on a
  3-element groupoid (`remark1_example_realizable`); the repaired witness $(T_7, T_7, T_1)$
  confirms that non-realizable 3-edge diagrams exist (`exists_nonRealizable_threeEdgeDiagram`).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Finset Function
open scoped Nat

/-! ### Private pair, Sym2, and finite linear-order helpers -/

private lemma pair_mem_eq_pair_eq {A : Type*} [DecidableEq A] {a b c d : A}
    (hab : a ≠ b) (heq : ({a, b} : Finset A) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset A) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset A) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact False.elim (hab (h1.trans h2.symm))
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact False.elim (hab (h1.trans h2.symm))

private lemma eq_of_pair_eq_of_lt {A : Type*} [LinearOrder A] {i₁ j₁ i₂ j₂ : A}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : ({i₁, j₁} : Finset A) = {i₂, j₂}) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rcases pair_mem_eq_pair_eq h₁.ne heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact False.elim (lt_asymm h₁ h₂)

private lemma sym2_mk_eq_of_pair_eq {A : Type*} [DecidableEq A] {a b c d : A}
    (hab : a ≠ b) (heq : ({a, b} : Finset A) = {c, d}) : s(a, b) = s(c, d) := by
  rcases pair_mem_eq_pair_eq hab heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]

private lemma sym2_eq_of_toFinset_eq {A : Type*} [DecidableEq A] {e₁ e₂ : Sym2 A}
    (h₁ : ¬ e₁.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := by simpa using h₁
  exact sym2_mk_eq_of_pair_eq hab (by
    ext z; simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp heq z)

private lemma image_toFinset_mk {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (a b : α) : (s(a, b) : Sym2 α).toFinset.image f = {f a, f b} := by
  ext x; simp [Sym2.mem_iff, eq_comm]

private lemma orderIso_eq_refl_of_finite {α : Type*} [LinearOrder α] [Finite α]
    (e : α ≃o α) : e = OrderIso.refl α := by
  have := Fintype.ofFinite α
  exact RelIso.ext fun x ↦ by
    have hwf : WellFounded (fun a b : α ↦
        (Finset.univ.filter (· < a)).card < (Finset.univ.filter (· < b)).card) :=
      (measure (fun y : α ↦ (Finset.univ.filter (· < y)).card)).wf
    induction x using WellFounded.induction hwf with
    | h x ih =>
      have hcard : ∀ z : α,
          (Finset.univ.filter (· < e z)).card = (Finset.univ.filter (· < z)).card := fun z ↦
        Finset.card_bij (fun y _ ↦ e.symm y)
          (fun y hy ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using e.symm.strictMono (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h ↦ e.symm.injective h)
          (fun y hy ↦ ⟨e y, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e.strictMono (Finset.mem_filter.mp hy).2⟩, e.symm_apply_apply y⟩)
      have hle : x ≤ e x := by
        by_contra hlt
        have hlt' : e x < x := lt_of_not_ge hlt
        have h1 : (Finset.univ.filter (· < e x)).card < (Finset.univ.filter (· < x)).card :=
          Finset.card_lt_card ⟨fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans hlt'⟩,
            Finset.not_subset.mpr ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, by simp⟩⟩
        rw [hcard x] at h1
        exact Nat.lt_irrefl _ h1
      have hle' : e x ≤ x := by
        by_contra hlt
        have hlt' : x < e x := lt_of_not_ge hlt
        have h1 : (Finset.univ.filter (· < x)).card < (Finset.univ.filter (· < e x)).card :=
          Finset.card_lt_card ⟨fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans hlt'⟩,
            Finset.not_subset.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, by simp⟩⟩
        rw [hcard x] at h1
        exact Nat.lt_irrefl _ h1
      exact le_antisymm hle' hle

private lemma pair_subset_eq_of_ne {A : Type*} {S₁ S₂ : Finset A}
    (h1c : S₁.card = 2) (h2c : S₂.card = 2) (hSne : S₁ ≠ S₂) {p q : A}
    (hp₁ : p ∈ S₁) (hq₁ : q ∈ S₁) (hp₂ : p ∈ S₂) (hq₂ : q ∈ S₂) : p = q := by
  classical
  by_contra hne
  have h1 : ({p, q} : Finset A) ⊆ S₁ :=
    Finset.insert_subset_iff.mpr ⟨hp₁, Finset.singleton_subset_iff.mpr hq₁⟩
  have h2 : ({p, q} : Finset A) ⊆ S₂ :=
    Finset.insert_subset_iff.mpr ⟨hp₂, Finset.singleton_subset_iff.mpr hq₂⟩
  have hc : ({p, q} : Finset A).card = 2 := Finset.card_pair hne
  exact hSne ((Finset.eq_of_subset_of_card_le h1 (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le h2 (by omega)))

/-! ### Example 1: Enumeration of 2-edge diagrams -/

section Example1

private lemma twoEdge_card_bounds {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) (hk : G.k = 2) : Nat.card V = 3 ∨ Nat.card V = 4 := by
  have hv1 : Nat.card V ≤ 4 := by
    have := G.v_le_two_mul_k; rw [GroupoidDiagram.v_def, hk] at this; omega
  have hv2 : 2 ≤ (Nat.card V).choose 2 := by
    have := G.k_le_v_choose_two; rwa [hk, GroupoidDiagram.v_def] at this
  have hge : 3 ≤ Nat.card V := by
    by_contra hlt; have hlt' : Nat.card V < 3 := Nat.lt_of_not_le hlt
    interval_cases Nat.card V <;> simp at hv2
  omega

/-- Every finite 2-edge groupoid diagram is equivalent to a unique canonical diagram on `Fin v`
with `v : Fin 5`. -/
theorem GroupoidDiagram.exists_unique_fin5_of_k_eq_two {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) (hk : G.k = 2) :
    ∃! rep : Σ v : Fin 5, {H : GroupoidDiagram (Fin v.1) // H.k = 2},
      Nonempty (G.Equiv rep.2.1) := by
  classical
  have := Fintype.ofFinite V
  have hvlt : Fintype.card V < 5 := by
    have h := twoEdge_card_bounds G hk; rw [Nat.card_eq_fintype_card] at h
    rcases h with h | h <;> omega
  let v₀ : Fin 5 := ⟨Fintype.card V, hvlt⟩; let H₀ : GroupoidDiagram (Fin v₀.1) := G.toFinDiagram
  refine ⟨⟨v₀, ⟨H₀, ((G.equivToFinDiagram).k_eq.symm).trans hk⟩⟩, ⟨G.equivToFinDiagram⟩, ?_⟩
  rintro ⟨v₁, ⟨H₁, _⟩⟩ ⟨eqv⟩
  have hvEq : v₁ = v₀ := Fin.ext (by
    have he := eqv.v_eq; rw [G.v_eq_card, H₁.v_eq_card, Fintype.card_fin] at he; exact he.symm)
  subst hvEq
  have hrep : H₀ = H₁ :=
    GroupoidDiagram.nonempty_equiv_iff_eq_fin.mp ⟨(G.equivToFinDiagram).symm.trans eqv⟩
  cases hrep; rfl

/-- There are 3 unlabelled 2-edge perfect-matching graphs (on 4 vertices). -/
theorem card_twoEdgePMGraph :
    Nat.card {g : SimpleGraph (Fin 4) // ∀ x, ∃! y, g.Adj x y} = 3 := by
  classical
  let toDiag (g : {g : SimpleGraph (Fin 4) // ∀ x, ∃! y, g.Adj x y}) :
      GroupoidDiagram (Fin 4) :=
    ⟨g.1, fun x ↦ ⟨(g.2 x).choose, (g.2 x).choose_spec.1⟩, fun _ ↦ 0⟩
  let e : TauCeti.PerfectMatching (Fin 4) ≃
      {g : SimpleGraph (Fin 4) // ∀ x, ∃! y, g.Adj x y} :=
    { toFun := fun M ↦ ⟨pmGraph M, fun x ↦ ⟨M.val x, rfl, fun _ hy ↦
        (pmGraph_adj M x _).mp hy |>.symm⟩⟩
      invFun := fun g ↦ toPerfectMatching (toDiag g) ((toDiag g).isPerfectMatching_iff.mpr g.2)
      left_inv := fun M ↦ Subtype.ext (Equiv.ext fun x ↦ by
        exact (toPerfectMatching_val_eq_iff (toDiag ⟨pmGraph M, _⟩) _ x (M.val x)).mpr rfl)
      right_inv := fun g ↦ by
        ext u v
        exact (pmGraph_adj _ u v).trans
          (toPerfectMatching_val_eq_iff (toDiag g) ((toDiag g).isPerfectMatching_iff.mpr g.2) u v) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card,
    TauCeti.card_perfectMatching (Fin 4) (show Fintype.card (Fin 4) = 2 * 2 by simp)]
  decide

private lemma fin3_connected_of_card_edgeSet_eq_two (g : SimpleGraph (Fin 3))
    (hc : Nat.card g.edgeSet = 2) : g.Connected ∧ ∀ x, ∃ y, g.Adj x y := by
  classical
  have hfc : g.edgeFinset.card = 2 := by
    rwa [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card]
  have htop : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
  have hdiff : ((⊤ : SimpleGraph (Fin 3)).edgeFinset \ g.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top), htop, hfc]
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hdiff
  have he₀mem : e₀ ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset \ g.edgeFinset :=
    he₀ ▸ Finset.mem_singleton_self e₀
  obtain ⟨a, b⟩ := e₀
  have hab : a ≠ b := (⊤ : SimpleGraph (Fin 3)).ne_of_adj
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₀mem).1)
  have hother : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide
  obtain ⟨c, hca, hcb⟩ := hother
  have hadj : ∀ u v : Fin 3, u ≠ v → s(u, v) ≠ s(a, b) → g.Adj u v := fun u v huv hne ↦ by
    by_contra hnot
    have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset \ g.edgeFinset :=
      Finset.mem_sdiff.mpr ⟨by simp [huv], by simp [hnot]⟩
    rw [he₀, Finset.mem_singleton] at hmem; exact hne hmem
  have hac : g.Adj a c := hadj a c hca.symm (fun h ↦ by
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hcb h2; exact hca h2])
  have hbc : g.Adj b c := hadj b c hcb.symm (fun h ↦ by
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hcb h2; exact hca h2])
  have hcase : ∀ x : Fin 3, x = c ∨ x = a ∨ x = b := fun x ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
  have hreach_c : ∀ x : Fin 3, g.Reachable c x := fun x ↦ by
    rcases hcase x with rfl | rfl | rfl <;>
      [exact SimpleGraph.Reachable.rfl; exact hac.symm.reachable; exact hbc.symm.reachable]
  refine ⟨⟨fun u v ↦ (hreach_c u).symm.trans (hreach_c v)⟩, fun x ↦ ?_⟩
  rcases hcase x with rfl | rfl | rfl <;> [exact ⟨a, hac.symm⟩; exact ⟨c, hac⟩; exact ⟨c, hbc⟩]

/-- There are 3 unlabelled 2-edge connected graphs (on 3 vertices). -/
theorem card_twoEdgeConnectedGraph :
    Nat.card {g : SimpleGraph (Fin 3) // g.Connected ∧ Nat.card g.edgeSet = 2} = 3 := by
  classical
  let e : {g : SimpleGraph (Fin 3) // g.Connected ∧ Nat.card g.edgeSet = 2} ≃
      ↥((⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2) :=
    { toFun := fun g ↦ ⟨g.1.edgeFinset, Finset.mem_powersetCard.mpr
        ⟨SimpleGraph.edgeFinset_mono le_top, by
          rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card]; exact g.2.2⟩⟩
      invFun := fun s ↦
        let g := SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 (Fin 3)))
        have hs : Disjoint (s.1 : Set (Sym2 (Fin 3))) Sym2.diagSet := by
          rw [Set.disjoint_left]; intro x hx hdiag
          exact (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet
            (SimpleGraph.mem_edgeFinset.mp ((Finset.mem_powersetCard.mp s.2).1 hx)) hdiag
        have hcard : Nat.card g.edgeSet = 2 := by
          rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
          have hedge : g.edgeFinset = s.1 := by
            rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset]
            exact (SimpleGraph.edgeSet_eq_iff g _).mpr ⟨rfl, hs⟩
          rw [hedge]; exact (Finset.mem_powersetCard.mp s.2).2
        ⟨g, (fin3_connected_of_card_edgeSet_eq_two g hcard).1, hcard⟩
      left_inv := fun g ↦ by ext u v; simp
      right_inv := fun s ↦ by
        ext1; dsimp only
        rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
        ext x; simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
        intro hx hdiag
        exact (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet
          (SimpleGraph.mem_edgeFinset.mp ((Finset.mem_powersetCard.mp s.2).1 hx)) hdiag }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

private lemma fin4_pm_iff_no_isolated_card_two (g : SimpleGraph (Fin 4)) :
    (∀ x, ∃! y, g.Adj x y) ↔ (∀ x, ∃ y, g.Adj x y) ∧ Nat.card g.edgeSet = 2 := by
  classical
  constructor
  · intro h; refine ⟨fun x ↦ ⟨(h x).choose, (h x).choose_spec.1⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    have hdeg : ∀ x : Fin 4, g.degree x = 1 := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree g x, Finset.card_eq_one]
      exact ⟨(h x).choose, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(g.mem_neighborFinset x _).mpr (h x).choose_spec.1,
         fun y hy ↦ (h x).choose_spec.2 y ((g.mem_neighborFinset x y).mp hy)⟩⟩
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges g
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · rintro ⟨hiso, hcard⟩; rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcard
    have hge : ∀ x : Fin 4, 1 ≤ g.degree x := fun x ↦
      SimpleGraph.degree_pos_iff_nonempty.mpr (hiso x)
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges g
    have hsum0 : ∑ x : Fin 4, (g.degree x - 1) = 0 := by
      have hsplit : ∑ x : Fin 4, g.degree x =
          (∑ x : Fin 4, (g.degree x - 1)) + ∑ _x : Fin 4, 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by have := hge x; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hsplit
      omega
    have hdeg1 : ∀ x : Fin 4, g.degree x = 1 := fun x ↦ by
      have hx0 : g.degree x - 1 = 0 := Finset.sum_eq_zero_iff.mp hsum0 x (Finset.mem_univ x)
      have := hge x; omega
    intro x
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree g x, hdeg1 x])
    exact ⟨y, (g.mem_neighborFinset x y).mp (hy ▸ Finset.mem_singleton_self y),
      fun z hz ↦ Finset.mem_singleton.mp (hy ▸ (g.mem_neighborFinset x z).mpr hz)⟩

/-- There are 6 unlabelled 2-edge graphs without isolated vertices (3 connected graphs on 3
vertices and 3 perfect matchings on 4 vertices). -/
theorem card_twoEdgeUnlabelledGraphs :
    Nat.card {p : Σ v : Fin 5, SimpleGraph (Fin v.1) //
      (∀ x, ∃ y, p.2.Adj x y) ∧ Nat.card p.2.edgeSet = 2} = 6 := by
  classical
  let fib (v : Fin 5) :=
    {g : SimpleGraph (Fin v.1) // (∀ x, ∃ y, g.Adj x y) ∧ Nat.card g.edgeSet = 2}
  let e : {p : Σ v : Fin 5, SimpleGraph (Fin v.1) //
      (∀ x, ∃ y, p.2.Adj x y) ∧ Nat.card p.2.edgeSet = 2} ≃ Σ v : Fin 5, fib v :=
    ⟨fun ⟨⟨v, g⟩, h⟩ ↦ ⟨v, ⟨g, h⟩⟩, fun ⟨v, ⟨g, h⟩⟩ ↦ ⟨⟨v, g⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_five]
  have hle2 : ∀ {m : ℕ} (hm : m < 5) (hch : m.choose 2 < 2),
      Fintype.card (fib ⟨m, hm⟩) = 0 := fun {m} hm hch ↦
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨g, _, hc⟩ ↦ by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hc
      have hle := g.card_edgeFinset_le_card_choose_two
      dsimp only at hle hc; rw [Fintype.card_fin] at hle; omega⟩
  have h1m : ∀ {m : ℕ} (hm : m < 5), m = 1 → Fintype.card (fib ⟨m, hm⟩) = 0 := by
    rintro m hm rfl
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨g, hiso, _⟩ ↦ by
      obtain ⟨y, hy⟩ := hiso 0; exact g.irrefl (Subsingleton.elim y 0 ▸ hy)⟩
  have h1 : Fintype.card (fib 1) = 0 := h1m (by decide) rfl
  have h3 : Fintype.card (fib 3) = 3 := by
    let e3 : fib 3 ≃ {g : SimpleGraph (Fin 3) // g.Connected ∧ Nat.card g.edgeSet = 2} :=
      ⟨fun g ↦ ⟨g.1, (fin3_connected_of_card_edgeSet_eq_two g.1 g.2.2).1, g.2.2⟩,
       fun g ↦ ⟨g.1, (fin3_connected_of_card_edgeSet_eq_two g.1 g.2.2).2, g.2.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e3, ← Nat.card_eq_fintype_card, card_twoEdgeConnectedGraph]
  have h4 : Fintype.card (fib 4) = 3 := by
    let e4 : fib 4 ≃ {g : SimpleGraph (Fin 4) // ∀ x, ∃! y, g.Adj x y} :=
      ⟨fun g ↦ ⟨g.1, (fin4_pm_iff_no_isolated_card_two g.1).mpr g.2⟩,
       fun g ↦ ⟨g.1, (fin4_pm_iff_no_isolated_card_two g.1).mp g.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e4, ← Nat.card_eq_fintype_card, card_twoEdgePMGraph]
  rw [hle2 (by omega) (by decide), h1, hle2 (by omega) (by decide), h3, h4]

/-- There are $7 \cdot 7 \cdot 6 = 294$ equivalence classes of 2-edge groupoid diagrams. -/
theorem card_twoEdgeDiagrams :
    Fintype.card (Σ v : Fin 5, {G : GroupoidDiagram (Fin v.1) // G.k = 2}) = 294 := by
  classical
  let base := {p : Σ v : Fin 5, SimpleGraph (Fin v.1) //
    (∀ x, ∃ y, p.2.Adj x y) ∧ Nat.card p.2.edgeSet = 2}
  let e : (Σ v : Fin 5, {G : GroupoidDiagram (Fin v.1) // G.k = 2}) ≃
      Σ p : base, (p.1.2.edgeSet → Fin 7) :=
    ⟨fun ⟨v, ⟨G, hk⟩⟩ ↦ ⟨⟨⟨v, G.graph⟩, G.no_isolated, hk⟩, G.label⟩,
     fun ⟨⟨⟨v, g⟩, hiso, hk⟩, lbl⟩ ↦ ⟨v, ⟨⟨g, hiso, lbl⟩, hk⟩⟩,
     fun ⟨_, ⟨⟨_, _, _⟩, _⟩⟩ ↦ rfl, fun ⟨⟨⟨_, _⟩, _, _⟩, _⟩ ↦ rfl⟩
  have hfib : ∀ p : base, Fintype.card (p.1.2.edgeSet → Fin 7) = 49 := fun p ↦ by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, p.2.2]; norm_num
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun p _ ↦ hfib p,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_twoEdgeUnlabelledGraphs, smul_eq_mul]

end Example1

/-! ### Shared diagram-to-configuration lifting and Remark 1 -/

private def patVal {A : Type*} (t : Fin 7) (x y : A) (a b : Fin 2) : A :=
  if properTypePattern t a b = 0 then x else y

private lemma hasProperType_of_patVal {A : Type*} [LinearOrder A] (op : A → A → A)
    {u v x y : A} (huv : u < v) (hxy : x ≠ y) (t : Fin 7)
    (h00 : op u u = patVal t x y 0 0) (h01 : op u v = patVal t x y 0 1)
    (h10 : op v u = patVal t x y 1 0) (h11 : op v v = patVal t x y 1 1) :
    HasProperType op {u, v} t := by
  rw [hasProperType_iff]; exact ⟨u, v, huv, rfl, x, y, fun _ ↦ hxy, h00, h01, h10, h11⟩

private noncomputable def configOfFinDiagram {m k n : ℕ} (G : GroupoidDiagram (Fin m))
    (hk : G.k = k) (hm : m ≤ n)
    (hop : ∃ op : Fin n → Fin n → Fin n,
      ∀ (a b : Fin m) (h : G.graph.Adj a b),
        HasProperType op {Fin.castLE hm a, Fin.castLE hm b} (G.label ⟨s(a, b), h⟩)) :
    Config k n := by
  classical
  let ι : Fin m ↪o Fin n := Fin.castLEOrderEmb hm
  let edges : Finset (Finset (Fin n)) := G.graph.edgeFinset.image (fun e ↦ e.toFinset.image ι)
  have hinj : Function.Injective (fun e : Sym2 (Fin m) ↦ e.toFinset.image ι) := fun e₁ e₂ h ↦ by
    have heq := Finset.image_injective ι.injective h
    by_cases h1 : e₁.IsDiag
    · induction e₁ using Sym2.ind with | _ a b =>
      have hab : a = b := by simpa using h1
      subst hab; have hcard : e₂.toFinset.card = 1 := by rw [← heq, Sym2.toFinset_mk_eq]; simp
      induction e₂ using Sym2.ind with | _ c d =>
      have hcd : c = d := by
        by_contra hne; have : ({c, d} : Finset (Fin m)).card = 2 := Finset.card_pair hne
        simp [Sym2.toFinset_mk_eq] at hcard; omega
      subst hcd
      have hmem : a ∈ ({c} : Finset (Fin m)) := by
        have := Finset.ext_iff.mp heq a; simpa [Sym2.mem_toFinset] using this
      rw [Finset.mem_singleton.mp hmem]
    · exact sym2_eq_of_toFinset_eq h1 heq
  have hcard : edges.card = k := by
    rw [Finset.card_image_of_injective _ hinj, ← SimpleGraph.card_edgeSet,
      ← Nat.card_eq_fintype_card, ← GroupoidDiagram.k_def, hk]
  have htwo : ∀ D ∈ edges, D.card = 2 := fun D hD ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hD
    rw [Finset.card_image_of_injective _ ι.injective]
    exact SimpleGraph.card_toFinset_mem_edgeFinset ⟨e, he⟩
  have hexEdge : ∀ D ∈ edges, ∃ e : G.graph.edgeSet, e.1.toFinset.image ι = D := fun D hD ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mp he⟩, rfl⟩
  let label : edges → Fin 7 := fun D ↦ G.label (hexEdge D.1 D.2).choose
  refine ⟨edges, hcard, htwo, label, ?_⟩
  obtain ⟨op, hop'⟩ := hop; refine ⟨op, fun D hD ↦ ?_⟩
  have hespec := (hexEdge D hD).choose_spec
  rcases hch : (hexEdge D hD).choose with ⟨e, heMem⟩; induction e using Sym2.ind with | _ a b =>
  have hDab : D = {ι a, ι b} := by rw [← hespec, hch, image_toFinset_mk]
  change HasProperType op D (G.label (hexEdge D hD).choose)
  rw [hch, hDab]; exact hop' a b heMem

private lemma configOfFinDiagram_equiv {m k n : ℕ} (G : GroupoidDiagram (Fin m)) (hk : G.k = k)
    (hm : m ≤ n)
    (hop : ∃ op : Fin n → Fin n → Fin n,
      ∀ (a b : Fin m) (h : G.graph.Adj a b),
        HasProperType op {Fin.castLE hm a, Fin.castLE hm b} (G.label ⟨s(a, b), h⟩)) :
    Nonempty ((configOfFinDiagram G hk hm hop).diagram.Equiv G) := by
  classical
  let C := configOfFinDiagram G hk hm hop; let ι : Fin m ↪o Fin n := Fin.castLEOrderEmb hm
  have hmemSup : ∀ a : Fin m, ι a ∈ C.support := fun a ↦ by
    obtain ⟨b, hab⟩ := G.no_isolated a
    exact Config.mem_support_iff.mpr ⟨{ι a, ι b}, Finset.mem_image.mpr
      ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, image_toFinset_mk _ _ _⟩,
      Finset.mem_insert_self _ _⟩
  have hsupEq : C.support = Finset.univ.image ι := by
    ext x; simp only [Config.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨D, hD, hxD⟩; obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxD; exact ⟨y, rfl⟩
    · rintro ⟨a, rfl⟩; exact Config.mem_support_iff.mp (hmemSup a)
  have hsupImg : ∀ x : ↥C.support, x.1 ∈ Finset.univ.image ι := fun x ↦ by
    rw [← hsupEq]; exact x.2
  let toSup : Fin m ≃o ↥C.support :=
    { toFun := fun a ↦ ⟨ι a, hmemSup a⟩
      invFun := fun x ↦ (Finset.mem_image.mp (hsupImg x)).choose
      left_inv := fun a ↦ ι.injective (Finset.mem_image.mp (hsupImg ⟨ι a, hmemSup a⟩)).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp (hsupImg x)).choose_spec.2
      map_rel_iff' := fun {_ _} ↦ ι.le_iff_le }
  refine ⟨GroupoidDiagram.Equiv.symm { toOrderIso := toSup, map_adj_iff := ?_, map_label := ?_ }⟩
  · intro a b; rw [Config.diagram_adj_iff]; constructor
    · intro hmem; obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
      have hpair : ({(toSup a).1, (toSup b).1} : Finset (Fin n)) =
          ({a, b} : Finset (Fin m)).image ι := by
        ext z; simp [toSup]
      have hsub : e.toFinset = {a, b} :=
        Finset.image_injective ι.injective (heq.trans hpair)
      induction e using Sym2.ind with | _ u v =>
      have huv : G.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hpair' : ({u, v} : Finset (Fin m)) = {a, b} := by
        ext z; simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp hsub z
      rcases pair_mem_eq_pair_eq (G.graph.ne_of_adj huv) hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact huv; exact huv.symm]
    · intro hab; exact Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab,
        image_toFinset_mk _ _ _⟩
  · intro e he; induction e using Sym2.ind with | _ a b =>
    have hadj : G.graph.Adj a b := G.graph.mem_edgeSet.mp he
    have hadjC : C.diagram.graph.Adj (toSup a) (toSup b) :=
      Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj, image_toFinset_mk _ _ _⟩
    change C.diagram.label ⟨s(toSup a, toSup b), hadjC⟩ = G.label ⟨s(a, b), hadj⟩
    rw [Config.diagram_label_mk]; dsimp only [C, configOfFinDiagram]
    have hex : ∃ e' : G.graph.edgeSet,
        e'.1.toFinset.image ι = {(toSup a).1, (toSup b).1} :=
      ⟨⟨s(a, b), hadj⟩, image_toFinset_mk _ _ _⟩
    have hspec := hex.choose_spec
    have hinj : hex.choose.1 = s(a, b) := sym2_eq_of_toFinset_eq
      (G.graph.not_isDiag_of_mem_edgeSet hex.choose.2)
      (Finset.image_injective ι.injective (hspec.trans (image_toFinset_mk ι a b).symm))
    exact congrArg G.label (Subtype.ext hinj)

section Remark1

private lemma exists_patVal_diag_eq {n : ℕ} (hn : 2 ≤ n) (t : Fin 7) (idx : Fin 2) :
    ∃ x y : Fin n, x ≠ y ∧ patVal t x y idx idx = ⟨0, by omega⟩ := by
  let x0 : Fin n := ⟨0, by omega⟩; let y0 : Fin n := ⟨1, by omega⟩
  have hne : x0 ≠ y0 := fun h ↦ by have := congrArg Fin.val h; simp [x0, y0] at this
  by_cases hpat : properTypePattern t idx idx = 0
  · exact ⟨x0, y0, hne, by dsimp only [patVal]; split_ifs <;> [rfl; contradiction]⟩
  · exact ⟨y0, x0, hne.symm, by dsimp only [patVal]; split_ifs <;> [contradiction; rfl]⟩

/-- Every 2-edge diagram `G` is realizable by a 2-configuration on `Fin n` whenever `G.v ≤ n`. -/
theorem every_twoEdgeDiagram_realizable {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) (hk : G.k = 2) {n : ℕ} (hn : G.v ≤ n) :
    ∃ C : Config 2 n, Nonempty (C.diagram.Equiv G) := by
  classical
  have := Fintype.ofFinite V
  let m := Fintype.card V; let G₀ : GroupoidDiagram (Fin m) := G.toFinDiagram
  have hk₀ : G₀.k = 2 := (G.equivToFinDiagram.k_eq.symm).trans hk
  have hm : m ≤ n := by change Fintype.card V ≤ n; rwa [← G.v_eq_card]
  have hmBounds := twoEdge_card_bounds G hk
  have hn2 : 2 ≤ n := by
    rw [Nat.card_eq_fintype_card] at hmBounds; rcases hmBounds with h | h <;> omega
  have hop : ∃ op : Fin n → Fin n → Fin n,
      ∀ (a b : Fin m) (h : G₀.graph.Adj a b),
        HasProperType op {Fin.castLE hm a, Fin.castLE hm b} (G₀.label ⟨s(a, b), h⟩) := by
    have heCard : G₀.graph.edgeFinset.card = 2 := by rwa [← G₀.k_eq_edgeFinset_card]
    obtain ⟨e₁, e₂, he12, heSet⟩ := Finset.card_eq_two.mp heCard
    have he₁mem : e₁ ∈ G₀.graph.edgeSet := SimpleGraph.mem_edgeFinset.mp (heSet ▸ by simp)
    have he₂mem : e₂ ∈ G₀.graph.edgeSet := SimpleGraph.mem_edgeFinset.mp (heSet ▸ by simp)
    have ex_lt : ∀ e ∈ G₀.graph.edgeSet, ∃ a b : Fin m, a < b ∧ e = s(a, b) := fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rcases lt_or_gt_of_ne (G₀.graph.ne_of_adj he) with h | h <;>
        [exact ⟨x, y, h, rfl⟩; exact ⟨y, x, h, Sym2.eq_swap⟩]
    obtain ⟨a₁, b₁, ha₁b₁, rfl⟩ := ex_lt e₁ he₁mem
    obtain ⟨a₂, b₂, ha₂b₂, rfl⟩ := ex_lt e₂ he₂mem
    let ι : Fin m ↪o Fin n := Fin.castLEOrderEmb hm
    let t₁ := G₀.label ⟨s(a₁, b₁), he₁mem⟩; let t₂ := G₀.label ⟨s(a₂, b₂), he₂mem⟩
    let S₁ : Finset (Fin m) := {a₁, b₁}; let S₂ : Finset (Fin m) := {a₂, b₂}
    have hSne : S₁ ≠ S₂ := fun h ↦ he12 (sym2_mk_eq_of_pair_eq ha₁b₁.ne h)
    have h1c : S₁.card = 2 := Finset.card_pair ha₁b₁.ne
    have h2c : S₂.card = 2 := Finset.card_pair ha₂b₂.ne
    let x0 : Fin n := ⟨0, by omega⟩; let y0 : Fin n := ⟨1, by omega⟩
    have hxy0 : x0 ≠ y0 := fun h ↦ by have := congrArg Fin.val h; simp [x0, y0] at this
    have hassign : ∃ (x₁ y₁ x₂ y₂ : Fin n), x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ ∀ p ∈ S₁ ∩ S₂,
        patVal t₁ x₁ y₁ (if p = a₁ then 0 else 1) (if p = a₁ then 0 else 1) =
        patVal t₂ x₂ y₂ (if p = a₂ then 0 else 1) (if p = a₂ then 0 else 1) := by
      by_cases hInt : (S₁ ∩ S₂).Nonempty
      · obtain ⟨s, hs⟩ := hInt
        obtain ⟨x₁, y₁, hxy₁, hdiag₁⟩ := exists_patVal_diag_eq hn2 t₁ (if s = a₁ then 0 else 1)
        obtain ⟨x₂, y₂, hxy₂, hdiag₂⟩ := exists_patVal_diag_eq hn2 t₂ (if s = a₂ then 0 else 1)
        refine ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, fun p hp ↦ ?_⟩
        have hps : p = s := pair_subset_eq_of_ne h1c h2c hSne (Finset.mem_inter.mp hp).1
          (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hs).2
        subst hps; exact hdiag₁.trans hdiag₂.symm
      · exact ⟨x0, y0, x0, y0, hxy0, hxy0, fun p hp ↦ False.elim (hInt ⟨p, hp⟩)⟩
    obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, hagree⟩ := hassign
    let f1 (p q : Fin n) : Fin n :=
      patVal t₁ x₁ y₁ (if p = ι a₁ then 0 else 1) (if q = ι a₁ then 0 else 1)
    let f2 (p q : Fin n) : Fin n :=
      patVal t₂ x₂ y₂ (if p = ι a₂ then 0 else 1) (if q = ι a₂ then 0 else 1)
    let op (p q : Fin n) : Fin n :=
      if p ∈ S₁.image ι ∧ q ∈ S₁.image ι then f1 p q
      else if p ∈ S₂.image ι ∧ q ∈ S₂.image ι then f2 p q else x0
    refine ⟨op, fun a b hadj ↦ ?_⟩
    have hmem : s(a, b) ∈ G₀.graph.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    rw [heSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hs | hs
    · have hpair : ({a, b} : Finset (Fin m)) = {a₁, b₁} := by
        ext z; simpa [Sym2.mem_iff] using congrArg (z ∈ ·) hs
      have hD : ({ι a, ι b} : Finset (Fin n)) = {ι a₁, ι b₁} := by
        rcases pair_mem_eq_pair_eq (G₀.graph.ne_of_adj hadj) hpair with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Finset.pair_comm _ _]
      change HasProperType op {ι a, ι b} (G₀.label ⟨s(a, b), hadj⟩)
      rw [hD, show G₀.label ⟨s(a, b), hadj⟩ = t₁ from congrArg G₀.label (Subtype.ext hs)]
      refine hasProperType_of_patVal op (ι.strictMono ha₁b₁) hxy₁ t₁ ?_ ?_ ?_ ?_ <;>
        simp [op, f1, S₁, ha₁b₁.ne, ha₁b₁.ne.symm, ι.injective.eq_iff]
    · have hpair : ({a, b} : Finset (Fin m)) = {a₂, b₂} := by
        ext z; simpa [Sym2.mem_iff] using congrArg (z ∈ ·) hs
      have hD : ({ι a, ι b} : Finset (Fin n)) = {ι a₂, ι b₂} := by
        rcases pair_mem_eq_pair_eq (G₀.graph.ne_of_adj hadj) hpair with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Finset.pair_comm _ _]
      change HasProperType op {ι a, ι b} (G₀.label ⟨s(a, b), hadj⟩)
      rw [hD, show G₀.label ⟨s(a, b), hadj⟩ = t₂ from congrArg G₀.label (Subtype.ext hs)]
      have hop2 : ∀ p ∈ S₂.image ι, ∀ q ∈ S₂.image ι, op p q = f2 p q := fun p hp q hq ↦ by
        dsimp only [op]; split_ifs with h1 h2
        · obtain ⟨p₀, hp₀1, rfl⟩ := Finset.mem_image.mp h1.1
          obtain ⟨p₁, hp₁2, hpEq⟩ := Finset.mem_image.mp hp
          obtain ⟨q₀, hq₀1, rfl⟩ := Finset.mem_image.mp h1.2
          obtain ⟨q₁, hq₁2, hqEq⟩ := Finset.mem_image.mp hq
          have hp2 : p₀ ∈ S₂ := (ι.injective hpEq) ▸ hp₁2
          have hq2 : q₀ ∈ S₂ := (ι.injective hqEq) ▸ hq₁2
          have hpq : p₀ = q₀ := pair_subset_eq_of_ne h1c h2c hSne hp₀1 hq₀1 hp2 hq2
          subst hpq
          simpa [f1, f2, ι.injective.eq_iff] using hagree p₀ (Finset.mem_inter.mpr ⟨hp₀1, hp2⟩)
        · rfl
        · exact False.elim (h2 ⟨hp, hq⟩)
      refine hasProperType_of_patVal op (ι.strictMono ha₂b₂) hxy₂ t₂ ?_ ?_ ?_ ?_ <;>
        simp [hop2, f2, S₂, ha₂b₂.ne, ha₂b₂.ne.symm, ι.injective.eq_iff]
  obtain ⟨eqv⟩ := configOfFinDiagram_equiv G₀ hk₀ hm hop
  exact ⟨configOfFinDiagram G₀ hk₀ hm hop, ⟨eqv.trans G.equivToFinDiagram.symm⟩⟩

/-- Uniform 2-edge realizability: for `4 ≤ n`, every finite 2-edge diagram is realizable on
`Fin n`. -/
theorem every_twoEdgeDiagram_realizable_of_four_le {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) (hk : G.k = 2) {n : ℕ} (hn : 4 ≤ n) :
    ∃ C : Config 2 n, Nonempty (C.diagram.Equiv G) := by
  have hv : G.v ≤ n := by have := G.v_le_two_mul_k; rw [hk] at this; omega
  exact every_twoEdgeDiagram_realizable G hk hv

/-- The 3-edge triangle diagram on `Fin 3` with `{0,1} ↦ T₁`, `{1,2} ↦ T₄`, `{0,2} ↦ T₇`. -/
def remark1Diagram : GroupoidDiagram (Fin 3) where
  graph := ⊤
  no_isolated v := by
    fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  label e := if e.1 = s(0, 1) then 0 else if e.1 = s(1, 2) then 3 else 6

/-- Counterexample groupoid operation on `Fin 3` realizing `remark1Diagram`. -/
def remark1Op : Fin 3 → Fin 3 → Fin 3 :=
  fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 0 else 1

/-- Realizability witness on `Fin 3`: `remark1Diagram` is realized by `remark1Op`. -/
theorem remark1_example_realizable :
    ∃ C : Config 3 3, C.Realizes remark1Op ∧ Nonempty (C.diagram.Equiv remark1Diagram) := by
  let edges : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  have h01 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have h02 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have hcard : edges.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
  have htwo : ∀ D ∈ edges, D.card = 2 := fun D hD ↦ by
    simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> decide
  let lbl : edges → Fin 7 := fun D ↦
    if D.1 = {0, 1} then 0 else if D.1 = {1, 2} then 3 else 6
  have hreal : ∀ D (hD : D ∈ edges), HasProperType remark1Op D (lbl ⟨D, hD⟩) := fun D hD ↦ by
    simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · simp only [lbl, ite_true, hasProperType_iff]
      exact ⟨0, 1, by decide, rfl, (hasPairType_one_iff remark1Op 0 1).mpr
        ⟨0, 1, by decide, rfl, rfl, rfl, rfl⟩⟩
    · simp only [lbl, h01.symm, ite_false, ite_true, hasProperType_iff]
      exact ⟨1, 2, by decide, rfl, (hasPairType_four_iff remark1Op 1 2).mpr
        ⟨0, 1, by decide, rfl, rfl, rfl, rfl⟩⟩
    · simp only [lbl, h02.symm, h12.symm, ite_false, hasProperType_iff]
      exact ⟨0, 2, by decide, rfl, (hasPairType_seven_iff remark1Op 0 2).mpr
        ⟨0, 1, by decide, rfl, rfl, rfl, rfl⟩⟩
  let C : Config 3 3 := ⟨edges, hcard, htwo, lbl, ⟨remark1Op, hreal⟩⟩
  have hsup : ∀ x : Fin 3, x ∈ C.support := fun x ↦ by
    fin_cases x <;> [exact Config.mem_support_iff.mpr ⟨{0, 1}, by simp [C, edges], by simp⟩;
      exact Config.mem_support_iff.mpr ⟨{0, 1}, by simp [C, edges], by simp⟩;
      exact Config.mem_support_iff.mpr ⟨{1, 2}, by simp [C, edges], by simp⟩]
  let iso : ↥C.support ≃o Fin 3 :=
    { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, hsup x⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hadj_iff : ∀ u v : Fin 3,
      remark1Diagram.graph.Adj u v ↔ ({u, v} : Finset (Fin 3)) ∈ edges := by
    intro u v; dsimp only [remark1Diagram]; fin_cases u <;> fin_cases v <;> decide
  refine ⟨C, hreal, ⟨{ toOrderIso := iso, map_adj_iff := ?_, map_label := ?_ }⟩⟩
  · intro ⟨u, _⟩ ⟨v, _⟩; exact hadj_iff u v
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have hadj : C.diagram.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := he
    have huv : u ≠ v := fun h ↦ C.diagram.graph.ne_of_adj hadj (Subtype.ext h)
    change remark1Diagram.label ⟨s(u, v), _⟩ = C.diagram.label ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩
    rw [Config.diagram_label_mk]; dsimp only [remark1Diagram, C, lbl]
    fin_cases u <;> fin_cases v <;>
      first | exact False.elim (huv rfl) | simp [Finset.ext_iff, Fin.forall_fin_succ]

/-- Repaired non-realizable 3-edge triangle diagram on `Fin 3` with labels
`{0,1} ↦ T₇`, `{1,2} ↦ T₇`, `{0,2} ↦ T₁`. -/
def nonRealizableTriangleDiagram : GroupoidDiagram (Fin 3) where
  graph := ⊤
  no_isolated v := by
    fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  label e := if e.1 = s(0, 2) then 0 else 6

/-- No groupoid operation on any linearly ordered type `A` can simultaneously give `{a, b}` type
$T_7$, `{b, c}` type $T_7$, and `{a, c}` type $T_1$ for $a < b < c$. -/
theorem not_realizable_triangle_aux {A : Type*} [LinearOrder A] (op : A → A → A)
    {a b c : A} (hab : a < b) (hbc : b < c) :
    HasProperType op {a, b} 6 → HasProperType op {b, c} 6 → ¬ HasProperType op {a, c} 0 := by
  simp only [hasProperType_iff]
  rintro ⟨i₁, j₁, hij₁, heq₁, hp₁⟩ ⟨i₂, j₂, hij₂, heq₂, hp₂⟩ ⟨i₃, j₃, hij₃, heq₃, hp₃⟩
  obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hab hij₁ heq₁
  obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hbc hij₂ heq₂
  obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt (hab.trans hbc) hij₃ heq₃
  obtain ⟨x₁, y₁, _, h1aa, _, _, h1bb⟩ := (hasPairType_seven_iff op a b).mp hp₁
  obtain ⟨x₂, y₂, _, h2bb, _, _, h2cc⟩ := (hasPairType_seven_iff op b c).mp hp₂
  obtain ⟨x₃, y₃, hxy₃, h3aa, _, _, h3cc⟩ := (hasPairType_one_iff op a c).mp hp₃
  exact hxy₃ (h3aa.symm.trans (((h1aa.trans h1bb.symm).trans (h2bb.trans h2cc.symm)).trans h3cc))

/-- There exists a 3-edge groupoid diagram not realizable by any configuration on any `Fin n`. -/
theorem exists_nonRealizable_threeEdgeDiagram :
    ∃ G : GroupoidDiagram (Fin 3), G.k = 3 ∧
      ∀ (n : ℕ) (C : Config 3 n), IsEmpty (C.diagram.Equiv G) := by
  refine ⟨nonRealizableTriangleDiagram, ?_, fun n C ↦ ⟨fun eqv ↦ ?_⟩⟩
  · have hg : nonRealizableTriangleDiagram.graph = ⊤ := rfl
    rw [GroupoidDiagram.k_def, hg, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  · obtain ⟨op, hop⟩ := C.realizable
    let u := (eqv.toOrderIso.symm 0).1; let v := (eqv.toOrderIso.symm 1).1
    let w := (eqv.toOrderIso.symm 2).1
    have huv : u < v := eqv.toOrderIso.symm.strictMono (by decide : (0 : Fin 3) < 1)
    have hvw : v < w := eqv.toOrderIso.symm.strictMono (by decide : (1 : Fin 3) < 2)
    have hEdge : ∀ i j : Fin 3, (hij : i ≠ j) →
        let D : Finset (Fin n) := {(eqv.toOrderIso.symm i).1, (eqv.toOrderIso.symm j).1}
        D ∈ C.edges ∧
          ∀ hmem : D ∈ C.edges,
            C.label ⟨D, hmem⟩ = nonRealizableTriangleDiagram.label ⟨s(i, j), hij⟩ := by
      intro i j hij
      have hadj : C.diagram.graph.Adj (eqv.toOrderIso.symm i) (eqv.toOrderIso.symm j) := by
        have h := (eqv.map_adj_iff (eqv.toOrderIso.symm i) (eqv.toOrderIso.symm j)).mp
        rw [eqv.toOrderIso.apply_symm_apply, eqv.toOrderIso.apply_symm_apply] at h
        exact h hij
      refine ⟨hadj, fun hmem ↦ ?_⟩
      have hlbl := eqv.map_label s(eqv.toOrderIso.symm i, eqv.toOrderIso.symm j) hadj
      rw [Config.diagram_label_mk] at hlbl
      exact hlbl.symm.trans (congrArg nonRealizableTriangleDiagram.label
        (Subtype.ext (by simp [eqv.toOrderIso.apply_symm_apply])))
    obtain ⟨huvE, huvL⟩ := hEdge 0 1 (by decide)
    obtain ⟨hvwE, hvwL⟩ := hEdge 1 2 (by decide)
    obtain ⟨huwE, huwL⟩ := hEdge 0 2 (by decide)
    have htuv : HasProperType op {u, v} 6 := by have := hop {u, v} huvE; rwa [huvL huvE] at this
    have htvw : HasProperType op {v, w} 6 := by have := hop {v, w} hvwE; rwa [hvwL hvwE] at this
    have htuw : HasProperType op {u, w} 0 := by
      have := hop {u, w} huwE
      have h0 :
          nonRealizableTriangleDiagram.label ⟨s(0, 2), (by decide : (0 : Fin 3) ≠ 2)⟩ = 0 := by
        simp [nonRealizableTriangleDiagram]
      rwa [huwL huwE, h0] at this
    exact not_realizable_triangle_aux op huv hvw htuv htvw htuw

end Remark1

/-! ### Lemma 2: Equivalence class bounds, disjoint counts, and fiber sizes -/

section Lemma2

private lemma choose_two_mul (k : ℕ) : (2 * k).choose 2 = 2 * k ^ 2 - k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hmul : 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
    have hk : 2 * (k + 1) ^ 2 ≥ k + 1 := by nlinarith
    zify [hk]; ring

private lemma card_simpleGraph_fin (m : ℕ) :
    Fintype.card (SimpleGraph (Fin m)) = 2 ^ (m.choose 2) := by
  classical
  let e : SimpleGraph (Fin m) ≃ ((⊤ : SimpleGraph (Fin m)).edgeSet → Bool) :=
    { toFun := fun g f ↦ decide (f.1 ∈ g.edgeSet)
      invFun := fun b ↦ SimpleGraph.fromEdgeSet
        {f : Sym2 (Fin m) | ∃ h : f ∈ (⊤ : SimpleGraph (Fin m)).edgeSet, b ⟨f, h⟩}
      left_inv := fun g ↦ by
        ext u v; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_eq]
        exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h,
          fun huv ↦ ⟨⟨by simpa using g.ne_of_adj huv, huv⟩, g.ne_of_adj huv⟩⟩
      right_inv := fun b ↦ funext fun ⟨f, hf⟩ ↦ by
        induction f using Sym2.ind with | _ u v =>
        have huv : u ≠ v := (⊤ : SimpleGraph (Fin m)).ne_of_adj hf; simp [huv] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma finDiagram_pair_injective {k : ℕ} {v₁ v₂ : {v : ℕ // v ≤ 2 * k}}
    {G₁ : GroupoidDiagram (Fin v₁.1)} {G₂ : GroupoidDiagram (Fin v₂.1)}
    (hF₁ : Fintype G₁.graph.edgeSet) (hF₂ : Fintype G₂.graph.edgeSet)
    (hk₁ : G₁.k = k) (hk₂ : G₂.k = k)
    (hg : G₁.graph.map (Fin.castLEOrderEmb v₁.2).toEmbedding =
          G₂.graph.map (Fin.castLEOrderEmb v₂.2).toEmbedding)
    (hl : (fun i : Fin k ↦ G₁.label ((@Fintype.equivFinOfCardEq _ hF₁ _
              ((@GroupoidDiagram.k_eq_card_edgeSet _ _ G₁ hF₁).symm.trans hk₁)).symm i)) =
          (fun i : Fin k ↦ G₂.label ((@Fintype.equivFinOfCardEq _ hF₂ _
              ((@GroupoidDiagram.k_eq_card_edgeSet _ _ G₂ hF₂).symm.trans hk₂)).symm i))) :
    v₁ = v₂ ∧ HEq G₁ G₂ := by
  have hsup : ∀ {v : ℕ} (hv : v ≤ 2 * k) (G : GroupoidDiagram (Fin v)),
      Nat.card (G.graph.map (Fin.castLEOrderEmb hv).toEmbedding).support = v := fun {v} hv G ↦ by
    have hguniv : G.graph.support = Set.univ := Set.eq_univ_of_forall fun x ↦ G.no_isolated x
    rw [SimpleGraph.support_map, hguniv, Set.image_univ]
    have hinj : Function.Injective (Fin.castLEOrderEmb hv).toEmbedding :=
      (Fin.castLEOrderEmb hv).toEmbedding.injective
    rw [Nat.card_congr (Equiv.ofInjective (fun x : Fin v ↦
        (Fin.castLEOrderEmb hv).toEmbedding x) hinj).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hvEq : v₁.1 = v₂.1 := by
    calc v₁.1 = Nat.card (G₁.graph.map (Fin.castLEOrderEmb v₁.2).toEmbedding).support :=
          (hsup v₁.2 G₁).symm
      _ = Nat.card (G₂.graph.map (Fin.castLEOrderEmb v₂.2).toEmbedding).support := by rw [hg]
      _ = v₂.1 := hsup v₂.2 G₂
  rcases v₁ with ⟨v₁, hv₁⟩; rcases v₂ with ⟨v₂, hv₂⟩
  dsimp only at hvEq hg hl; subst hvEq
  refine ⟨rfl, heq_of_eq ?_⟩
  have hgraph : G₁.graph = G₂.graph :=
    SimpleGraph.map_injective (Fin.castLEOrderEmb hv₁).toEmbedding hg
  rcases G₁ with ⟨gr₁, iso₁, l₁⟩; rcases G₂ with ⟨gr₂, iso₂, l₂⟩
  dsimp only at hgraph hl; subst hgraph
  have hFi : hF₁ = hF₂ := Subsingleton.elim _ _
  subst hFi; congr; funext e
  let eqv := @Fintype.equivFinOfCardEq _ hF₁ _
    (Nat.card_eq_fintype_card (α := gr₁.edgeSet) |>.symm.trans hk₁)
  have heq := congrFun hl (eqv e); dsimp only at heq
  rwa [Equiv.symm_apply_apply] at heq

private lemma equiv_of_finDiagram_heq {k n : ℕ} {C₁ C₂ : Config k n}
    {v₁ v₂ : ℕ} (h₁ : Fintype.card ↥C₁.support = v₁) (h₂ : Fintype.card ↥C₂.support = v₂)
    (hv : v₁ = v₂)
    (hG : HEq (C₁.diagram.toFinDiagramOfCardEq h₁) (C₂.diagram.toFinDiagramOfCardEq h₂)) :
    Nonempty (C₁.diagram.Equiv C₂.diagram) := by
  subst hv
  exact (GroupoidDiagram.toFinDiagramOfCardEq_eq_iff h₁ h₂ C₁.diagram C₂.diagram).mp (eq_of_heq hG)

/-- Upper bound on configuration equivalence classes:
$|\mathcal{C}_{k,n} / {\sim}| \le 7^k 2^{2k^2 - k}$. -/
theorem card_configQuotient_le (k n : ℕ) :
    Fintype.card (Quotient (configSetoid k n)) ≤ 7 ^ k * 2 ^ (2 * k ^ 2 - k) := by
  classical
  let Rep := Σ v : {v : ℕ // v ≤ 2 * k}, {G : GroupoidDiagram (Fin v.1) // G.k = k}
  let toRep (C : Config k n) : Rep :=
    let G := C.diagram.toFinDiagramOfCardEq (show Fintype.card ↥C.support = C.gamma from
      C.gamma_def.symm ▸ Fintype.card_coe _)
    ⟨⟨C.gamma, C.gamma_le_two_mul⟩,
      ⟨G, ((C.diagram.equivToFinDiagramOfCardEq _).k_eq.symm).trans C.diagram_k_eq⟩⟩
  have hwd : ∀ C₁ C₂ : Config k n, configSetoid k n C₁ C₂ → toRep C₁ = toRep C₂ := by
    intro C₁ C₂ h; have hv : C₁.gamma = C₂.gamma := Config.gamma_eq_of_equiv h; obtain ⟨eqv⟩ := h
    have hEq : ∀ (v₁ v₂ : ℕ) (hv₁ : v₁ ≤ 2 * k) (hv₂ : v₂ ≤ 2 * k)
        (h₁ : Fintype.card ↥C₁.support = v₁) (h₂ : Fintype.card ↥C₂.support = v₂),
        v₁ = v₂ → Nonempty ((C₁.diagram.toFinDiagramOfCardEq h₁).Equiv
          (C₂.diagram.toFinDiagramOfCardEq h₂)) →
        (⟨⟨v₁, hv₁⟩, ⟨C₁.diagram.toFinDiagramOfCardEq h₁,
          ((C₁.diagram.equivToFinDiagramOfCardEq h₁).k_eq.symm).trans C₁.diagram_k_eq⟩⟩ : Rep) =
          ⟨⟨v₂, hv₂⟩, ⟨C₂.diagram.toFinDiagramOfCardEq h₂,
          ((C₂.diagram.equivToFinDiagramOfCardEq h₂).k_eq.symm).trans C₂.diagram_k_eq⟩⟩ := by
      intro v₁ v₂ hv₁ hv₂ h₁ h₂ hveq heqv; subst hveq
      have hG := GroupoidDiagram.nonempty_equiv_iff_eq_fin.mp heqv; congr 2
    exact hEq C₁.gamma C₂.gamma C₁.gamma_le_two_mul C₂.gamma_le_two_mul _ _ hv
      ⟨((C₁.diagram.equivToFinDiagramOfCardEq _).symm.trans eqv).trans
        (C₂.diagram.equivToFinDiagramOfCardEq _)⟩
  let f : Quotient (configSetoid k n) → SimpleGraph (Fin (2 * k)) × (Fin k → Fin 7) :=
    Quotient.lift (fun C ↦ let r := toRep C
      (r.2.1.graph.map (Fin.castLEOrderEmb r.1.2).toEmbedding,
       fun i ↦ r.2.1.label ((Fintype.equivFinOfCardEq
         (r.2.1.k_eq_card_edgeSet.symm.trans r.2.2)).symm i)))
      (fun C₁ C₂ h ↦ by rw [hwd C₁ C₂ h])
  have hinj : Function.Injective f := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ hq ↦ by
      dsimp only [f, Quotient.lift_mk] at hq
      obtain ⟨hvEq, hGEq⟩ := finDiagram_pair_injective _ _ (toRep C₁).2.2 (toRep C₂).2.2
        (congrArg Prod.fst hq) (congrArg Prod.snd hq)
      exact Quotient.sound (equiv_of_finDiagram_heq
        (show Fintype.card ↥C₁.support = C₁.gamma from C₁.gamma_def.symm ▸ Fintype.card_coe _)
        (show Fintype.card ↥C₂.support = C₂.gamma from C₂.gamma_def.symm ▸ Fintype.card_coe _)
        (congrArg Subtype.val hvEq) hGEq)) hq
  calc Fintype.card (Quotient (configSetoid k n))
      ≤ Fintype.card (SimpleGraph (Fin (2 * k)) × (Fin k → Fin 7)) :=
        Fintype.card_le_of_injective f hinj
    _ = 7 ^ k * 2 ^ (2 * k ^ 2 - k) := by
        rw [Fintype.card_prod, card_simpleGraph_fin, choose_two_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- When `n < 2 * k`, there are `0` disjoint configuration equivalence classes. -/
theorem card_disjointConfigQuotient_eq_zero_of_lt {k n : ℕ} (h : n < 2 * k) :
    Fintype.card (Quotient (disjointConfigSetoid k n)) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun q ↦ Quotient.inductionOn q fun C ↦ ?_⟩
  have hcard : C.1.gamma = 2 * k := C.2.gamma_eq
  have hle : C.1.support.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ C.1.support
  rw [Config.gamma_def] at hcard; omega

/-- For `2 * k ≤ n`, the number of disjoint configuration equivalence classes is
$|\mathcal{D}_{k,n} / {\sim}| = 7^k (2k - 1)!!$. -/
theorem card_disjointConfigQuotient_eq_of_le {k n : ℕ} (h : 2 * k ≤ n) :
    Fintype.card (Quotient (disjointConfigSetoid k n)) = 7 ^ k * (2 * k - 1)‼ := by
  classical
  let ι : Fin (2 * k) ↪o Fin n := Fin.castLEOrderEmb h
  let mkConfig (G : {G : GroupoidDiagram (Fin (2 * k)) // G.IsPerfectMatching}) :
      {C : {C : Config k n // C.IsDisjoint} // Nonempty (C.1.diagram.Equiv G.1)} :=
    have hop : ∃ op : Fin n → Fin n → Fin n,
        ∀ (a b : Fin (2 * k)) (hadj : G.1.graph.Adj a b),
          HasProperType op {Fin.castLE h a, Fin.castLE h b} (G.1.label ⟨s(a, b), hadj⟩) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨fun x _ ↦ x, fun a ↦ Fin.elim0 a⟩
      · have hn2 : 2 ≤ n := by omega
        let x0 : Fin n := ⟨0, by omega⟩; let y0 : Fin n := ⟨1, by omega⟩
        have hxy0 : x0 ≠ y0 := fun heq ↦ by have := congrArg Fin.val heq; simp [x0, y0] at this
        let pred (p q : Fin n) : Prop := ∃ a b : Fin (2 * k), a < b ∧ G.1.graph.Adj a b ∧
          p ∈ ({ι a, ι b} : Finset (Fin n)) ∧ q ∈ ({ι a, ι b} : Finset (Fin n))
        let op (p q : Fin n) : Fin n :=
          if hpq : pred p q then
            let a := hpq.choose; let b := hpq.choose_spec.choose
            patVal (G.1.label ⟨s(a, b), hpq.choose_spec.choose_spec.2.1⟩) x0 y0
              (if p = ι a then 0 else 1) (if q = ι a then 0 else 1)
          else x0
        have huniq : ∀ {a₁ b₁ a₂ b₂ : Fin (2 * k)} {p : Fin n},
            a₁ < b₁ → G.1.graph.Adj a₁ b₁ → p ∈ ({ι a₁, ι b₁} : Finset (Fin n)) →
            a₂ < b₂ → G.1.graph.Adj a₂ b₂ → p ∈ ({ι a₂, ι b₂} : Finset (Fin n)) →
            a₁ = a₂ ∧ b₁ = b₂ := fun {a₁ b₁ a₂ b₂ p} hlt1 hadj1 hp1 hlt2 hadj2 hp2 ↦ by
          have hpair : ({a₁, b₁} : Finset (Fin (2 * k))) = {a₂, b₂} := by
            rcases Finset.mem_insert.mp hp1 with hp1' | hp1' <;>
              rcases Finset.mem_insert.mp hp2 with hp2' | hp2'
            · have ha : a₁ = a₂ := ι.injective (hp1'.symm.trans hp2'); subst ha
              obtain ⟨_, _, hu⟩ := G.2 a₁; rw [(hu b₁ hadj1).trans (hu b₂ hadj2).symm]
            · have ha : a₁ = b₂ := ι.injective (hp1'.symm.trans (Finset.mem_singleton.mp hp2'))
              subst ha; obtain ⟨_, _, hu⟩ := G.2 a₁
              rw [(hu b₁ hadj1).trans (hu a₂ hadj2.symm).symm, Finset.pair_comm]
            · have hb : b₁ = a₂ := ι.injective ((Finset.mem_singleton.mp hp1').symm.trans hp2')
              subst hb; obtain ⟨_, _, hu⟩ := G.2 b₁
              rw [(hu a₁ hadj1.symm).trans (hu b₂ hadj2).symm, Finset.pair_comm]
            · have hb : b₁ = b₂ := ι.injective
                ((Finset.mem_singleton.mp hp1').symm.trans (Finset.mem_singleton.mp hp2'))
              subst hb; obtain ⟨_, _, hu⟩ := G.2 b₁
              rw [(hu a₁ hadj1.symm).trans (hu a₂ hadj2.symm).symm]
          exact eq_of_pair_eq_of_lt hlt1 hlt2 hpair
        have hop_cell : ∀ {a b : Fin (2 * k)} (hlt : a < b) (hadj : G.1.graph.Adj a b)
            (p q : Fin n), p ∈ ({ι a, ι b} : Finset (Fin n)) → q ∈ ({ι a, ι b} : Finset (Fin n)) →
            op p q = patVal (G.1.label ⟨s(a, b), hadj⟩) x0 y0
              (if p = ι a then 0 else 1) (if q = ι a then 0 else 1) := by
          intro a b hlt hadj p q hp hq; have hpq : pred p q := ⟨a, b, hlt, hadj, hp, hq⟩
          dsimp only [op]; rw [dite_eq_left_of_eq_true (eq_true hpq)]
          obtain ⟨h1, h2⟩ := huniq hpq.choose_spec.choose_spec.1 hpq.choose_spec.choose_spec.2.1
            hpq.choose_spec.choose_spec.2.2.1 hlt hadj hp
          have hs : s(hpq.choose, hpq.choose_spec.choose) = s(a, b) := by congr 1
          have hlbl : G.1.label ⟨s(hpq.choose, hpq.choose_spec.choose),
              hpq.choose_spec.choose_spec.2.1⟩ = G.1.label ⟨s(a, b), hadj⟩ :=
            congrArg G.1.label (Subtype.ext hs)
          rw [hlbl, h1]
        have hop_lt : ∀ {a b : Fin (2 * k)} (hlt : a < b) (hadj : G.1.graph.Adj a b),
            HasProperType op {ι a, ι b} (G.1.label ⟨s(a, b), hadj⟩) := fun {a b} hlt hadj ↦ by
          have h00 := hop_cell hlt hadj (ι a) (ι a) (by simp) (by simp)
          have h01 := hop_cell hlt hadj (ι a) (ι b) (by simp) (by simp)
          have h10 := hop_cell hlt hadj (ι b) (ι a) (by simp) (by simp)
          have h11 := hop_cell hlt hadj (ι b) (ι b) (by simp) (by simp)
          simp only [ι.injective.eq_iff, hlt.ne.symm, ↓reduceIte] at h00 h01 h10 h11
          exact hasProperType_of_patVal op (ι.strictMono hlt) hxy0 _ h00 h01 h10 h11
        refine ⟨op, fun a b hadj ↦ ?_⟩
        change HasProperType op {ι a, ι b} (G.1.label ⟨s(a, b), hadj⟩)
        rcases lt_or_gt_of_ne (G.1.graph.ne_of_adj hadj) with hlt | hlt
        · exact hop_lt hlt hadj
        · rw [Finset.pair_comm (ι a) (ι b),
            show G.1.label ⟨s(a, b), hadj⟩ = G.1.label ⟨s(b, a), hadj.symm⟩ from
              congrArg G.1.label (Subtype.ext Sym2.eq_swap)]
          exact hop_lt hlt hadj.symm
    let C := configOfFinDiagram G.1 G.2.k_eq_half_card h hop
    have heqv := configOfFinDiagram_equiv G.1 G.2.k_eq_half_card h hop
    have hdisj : C.IsDisjoint := by
      rw [← C.diagram_isPerfectMatching_iff_isDisjoint]
      obtain ⟨eqv⟩ := heqv; exact eqv.isPerfectMatching_iff.mpr G.2
    ⟨⟨C, hdisj⟩, heqv⟩
  let toPM (C : {C : Config k n // C.IsDisjoint}) :
      {G : GroupoidDiagram (Fin (2 * k)) // G.IsPerfectMatching} :=
    have hcard : Fintype.card ↥C.1.support = 2 * k := by
      rw [Fintype.card_coe, ← Config.gamma_def, C.2.gamma_eq]
    ⟨C.1.diagram.toFinDiagramOfCardEq hcard,
      (C.1.diagram.equivToFinDiagramOfCardEq hcard).isPerfectMatching_iff.mp
        (C.1.diagram_isPerfectMatching_iff_isDisjoint.mpr C.2)⟩
  let e : Quotient (disjointConfigSetoid k n) ≃
      {G : GroupoidDiagram (Fin (2 * k)) // G.IsPerfectMatching} :=
    { toFun := Quotient.lift toPM (fun C₁ C₂ ⟨eqv⟩ ↦ Subtype.ext
        ((GroupoidDiagram.toFinDiagramOfCardEq_eq_iff _ _ C₁.1.diagram C₂.1.diagram).mpr ⟨eqv⟩))
      invFun := fun G ↦ Quotient.mk (disjointConfigSetoid k n) (mkConfig G).1
      left_inv := fun q ↦ Quotient.inductionOn q fun C ↦ Quotient.sound (by
        obtain ⟨eqv⟩ := (mkConfig (toPM C)).2
        exact ⟨eqv.trans (C.1.diagram.equivToFinDiagramOfCardEq _).symm⟩)
      right_inv := fun G ↦ Subtype.ext (by
        rw [← GroupoidDiagram.nonempty_equiv_iff_eq_fin]
        obtain ⟨eqv⟩ := (mkConfig G).2
        exact ⟨((mkConfig G).1.1.diagram.equivToFinDiagramOfCardEq _).symm.trans eqv⟩) }
  rw [Fintype.card_congr e, card_perfectMatchingDiagram]

/-- The support cardinality $\gamma(\widetilde{C})$ of a configuration equivalence class. -/
def quotientGamma {k n : ℕ} (q : Quotient (configSetoid k n)) : ℕ :=
  Quotient.liftOn q Config.gamma fun _ _ h ↦ Config.gamma_eq_of_equiv h

/-- Evaluation of `quotientGamma` on a quotient representative. -/
@[simp]
theorem quotientGamma_mk {k n : ℕ} (C : Config k n) :
    quotientGamma (Quotient.mk (configSetoid k n) C) = C.gamma := rfl

/-- Whether an equivalence class consists of disjoint configurations. -/
def QuotientIsDisjoint {k n : ℕ} (q : Quotient (configSetoid k n)) : Prop :=
  Quotient.liftOn q Config.IsDisjoint fun _ _ h ↦ propext (Config.isDisjoint_iff_of_equiv h)

/-- Evaluation of `QuotientIsDisjoint` on a quotient representative. -/
@[simp]
theorem quotientIsDisjoint_mk {k n : ℕ} (C : Config k n) :
    QuotientIsDisjoint (Quotient.mk (configSetoid k n) C) ↔ C.IsDisjoint := Iff.rfl

private lemma config_eq_of_equiv_of_support_eq {k n : ℕ} {C₁ C₂ : Config k n}
    (hrel : configSetoid k n C₁ C₂) (hsup : C₁.support = C₂.support) : C₁ = C₂ := by
  obtain ⟨eqv⟩ := hrel
  let eSup : ↥C₁.support ≃o ↥C₂.support :=
    { toFun := fun x ↦ ⟨x.1, hsup ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, hsup.symm ▸ y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hid : eqv.toOrderIso.trans eSup.symm = OrderIso.refl ↥C₁.support :=
    orderIso_eq_refl_of_finite _
  have hfix : ∀ x : ↥C₁.support, (eqv.toOrderIso x).1 = x.1 := fun x ↦ by
    simpa [eSup] using congrArg Subtype.val (congrFun (congrArg DFunLike.coe hid) x)
  have hedges : C₁.edges = C₂.edges := by
    ext D; refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
    · obtain ⟨a, b, _, rfl⟩ := exists_pair_lt_of_card_eq_two (C₁.edge_card_two D hD)
      let ha : a ∈ C₁.support := Config.mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩
      let hb : b ∈ C₁.support := Config.mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩
      simpa [Config.diagram_adj_iff, hfix] using (eqv.map_adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hD
    · obtain ⟨a, b, _, rfl⟩ := exists_pair_lt_of_card_eq_two (C₂.edge_card_two D hD)
      let ha : a ∈ C₁.support := hsup ▸ Config.mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩
      let hb : b ∈ C₁.support := hsup ▸ Config.mem_support_iff.mpr ⟨{a, b}, hD, by simp⟩
      have hpa : eqv.toOrderIso ⟨a, ha⟩ = ⟨a, hsup ▸ ha⟩ := Subtype.ext (hfix ⟨a, ha⟩)
      have hpb : eqv.toOrderIso ⟨b, hb⟩ = ⟨b, hsup ▸ hb⟩ := Subtype.ext (hfix ⟨b, hb⟩)
      have hadj2 : C₂.diagram.graph.Adj (eqv.toOrderIso ⟨a, ha⟩) (eqv.toOrderIso ⟨b, hb⟩) := by
        rw [hpa, hpb]; exact hD
      exact (eqv.map_adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mp hadj2
  refine Config.ext hedges fun D h₁ _ ↦ ?_
  obtain ⟨a, b, _, rfl⟩ := exists_pair_lt_of_card_eq_two (C₁.edge_card_two D h₁)
  let ha : a ∈ C₁.support := Config.mem_support_iff.mpr ⟨{a, b}, h₁, by simp⟩
  let hb : b ∈ C₁.support := Config.mem_support_iff.mpr ⟨{a, b}, h₁, by simp⟩
  have hadj₁ : C₁.diagram.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := h₁
  have hlbl := (eqv.map_label s(⟨a, ha⟩, ⟨b, hb⟩) hadj₁).symm
  have hadj₂ : C₂.diagram.graph.Adj (eqv.toOrderIso ⟨a, ha⟩) (eqv.toOrderIso ⟨b, hb⟩) :=
    (eqv.map_adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj₁
  rw [Config.diagram_label_mk C₁ hadj₁] at hlbl
  have hlbl' : C₁.label ⟨{a, b}, h₁⟩ =
      C₂.diagram.label ⟨s(eqv.toOrderIso ⟨a, ha⟩, eqv.toOrderIso ⟨b, hb⟩), hadj₂⟩ := hlbl
  rw [Config.diagram_label_mk C₂ hadj₂] at hlbl'
  exact hlbl'.trans (congrArg C₂.label (Subtype.ext (by simp [hfix])))

private def pushFwd {A : Type*} [LinearOrder A] {S₁ S₂ : Finset A} (eqv : ↥S₁ ≃o ↥S₂) (x : A) :
    A := if hx : x ∈ S₁ then (eqv ⟨x, hx⟩).1 else x

private def pushBwd {A : Type*} [LinearOrder A] {S₁ S₂ : Finset A} (eqv : ↥S₁ ≃o ↥S₂) (y : A) :
    A := if hy : y ∈ S₂ then (eqv.symm ⟨y, hy⟩).1 else y

private lemma pushBwd_pushFwd {A : Type*} [LinearOrder A] {S₁ S₂ : Finset A}
    (eqv : ↥S₁ ≃o ↥S₂) {x : A} (hx : x ∈ S₁) : pushBwd eqv (pushFwd eqv x) = x := by
  have hm : pushFwd eqv x ∈ S₂ := by
    simp only [pushFwd, dite_eq_left_of_eq_true (eq_true hx)]; exact (eqv ⟨x, hx⟩).2
  simp only [pushBwd, dite_eq_left_of_eq_true (eq_true hm)]
  rw [show (⟨pushFwd eqv x, hm⟩ : ↥S₂) = eqv ⟨x, hx⟩ from
    Subtype.ext (by simp [pushFwd, hx]), eqv.symm_apply_apply]

private lemma pushFwd_pushBwd {A : Type*} [LinearOrder A] {S₁ S₂ : Finset A}
    (eqv : ↥S₁ ≃o ↥S₂) {y : A} (hy : y ∈ S₂) : pushFwd eqv (pushBwd eqv y) = y := by
  have hm : pushBwd eqv y ∈ S₁ := by
    simp only [pushBwd, dite_eq_left_of_eq_true (eq_true hy)]; exact (eqv.symm ⟨y, hy⟩).2
  simp only [pushFwd, dite_eq_left_of_eq_true (eq_true hm)]
  rw [show (⟨pushBwd eqv y, hm⟩ : ↥S₁) = eqv.symm ⟨y, hy⟩ from
    Subtype.ext (by simp [pushBwd, hy]), eqv.apply_symm_apply]

private lemma pushRound {k n : ℕ} (C₀ : Config k n) {S : Finset (Fin n)}
    (eqv : ↥C₀.support ≃o ↥S) {D : Finset (Fin n)} (hD : D ∈ C₀.edges) :
    (D.image (pushFwd eqv)).image (pushBwd eqv) = D := by
  ext x; simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [pushBwd_pushFwd eqv (Config.mem_support_iff.mpr ⟨D, hD, hz⟩)]
  · intro hx
    exact ⟨pushFwd eqv x, ⟨x, hx, rfl⟩,
      pushBwd_pushFwd eqv (Config.mem_support_iff.mpr ⟨D, hD, hx⟩)⟩

private noncomputable def pushConfig {k n : ℕ} (C₀ : Config k n) {S : Finset (Fin n)}
    (eqv : ↥C₀.support ≃o ↥S) : Config k n := by
  let edges' := C₀.edges.image (Finset.image (pushFwd eqv))
  have hinjE : Set.InjOn (Finset.image (pushFwd eqv)) C₀.edges := fun D₁ h₁ D₂ h₂ heq ↦ by
    rw [← pushRound C₀ eqv h₁, ← pushRound C₀ eqv h₂, heq]
  have hfwd_inj : Set.InjOn (pushFwd eqv) C₀.support := fun x hx y hy hxy ↦ by
    rw [← pushBwd_pushFwd eqv hx, ← pushBwd_pushFwd eqv hy, hxy]
  let label' : edges' → Fin 7 := fun D' ↦
    C₀.label ⟨D'.1.image (pushBwd eqv), by
      obtain ⟨D, hD, hDeq⟩ := Finset.mem_image.mp D'.2
      rw [← hDeq, pushRound C₀ eqv hD]; exact hD⟩
  refine ⟨edges', by rw [Finset.card_image_of_injOn hinjE, C₀.card_edges], fun D' hD' ↦ ?_,
    label', ?_⟩
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hD'
    rw [Finset.card_image_of_injOn (hfwd_inj.mono fun x hx ↦
      Config.mem_support_iff.mpr ⟨D, hD, hx⟩), C₀.edge_card_two D hD]
  · obtain ⟨op₀, hop₀⟩ := C₀.realizable
    refine ⟨fun u v ↦ op₀ (pushBwd eqv u) (pushBwd eqv v), fun D' hD' ↦ ?_⟩
    obtain ⟨D, hD, hDeq⟩ := Finset.mem_image.mp hD'
    have hsub : D'.image (pushBwd eqv) = D := by rw [← hDeq, pushRound C₀ eqv hD]
    have hlbl : label' ⟨D', hD'⟩ = C₀.label ⟨D, hD⟩ := congrArg C₀.label (Subtype.ext hsub)
    rw [hlbl]; obtain ⟨i, j, hij, rfl⟩ := exists_pair_lt_of_card_eq_two (C₀.edge_card_two D hD)
    have hi : i ∈ C₀.support := Config.mem_support_iff.mpr ⟨{i, j}, hD, by simp⟩
    have hj : j ∈ C₀.support := Config.mem_support_iff.mpr ⟨{i, j}, hD, by simp⟩
    have hlt : pushFwd eqv i < pushFwd eqv j := by
      have hst := eqv.strictMono (show (⟨i, hi⟩ : ↥C₀.support) < ⟨j, hj⟩ from hij)
      simpa [pushFwd, hi, hj] using hst
    have h0 := hop₀ {i, j} hD; rw [hasProperType_iff] at h0 ⊢
    obtain ⟨i', j', hij', heq, x, y, hxy, h00, h01, h10, h11⟩ := h0
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hij hij' heq
    rw [show D' = {pushFwd eqv i, pushFwd eqv j} from by rw [← hDeq]; ext z; simp]
    exact ⟨pushFwd eqv i, pushFwd eqv j, hlt, rfl, x, y, hxy,
      by simpa [pushBwd_pushFwd eqv hi] using h00,
      by simpa [pushBwd_pushFwd eqv hi, pushBwd_pushFwd eqv hj] using h01,
      by simpa [pushBwd_pushFwd eqv hi, pushBwd_pushFwd eqv hj] using h10,
      by simpa [pushBwd_pushFwd eqv hj] using h11⟩

private lemma pushConfig_support {k n : ℕ} (C₀ : Config k n) {S : Finset (Fin n)}
    (eqv : ↥C₀.support ≃o ↥S) : (pushConfig C₀ eqv).support = S := by
  ext y; simp only [pushConfig, Config.mem_support_iff]
  constructor
  · rintro ⟨_, hDe, hy⟩; obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hDe
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxs := Config.mem_support_iff.mpr ⟨D, hD, hx⟩
    simp only [pushFwd, dite_eq_left_of_eq_true (eq_true hxs)]; exact (eqv ⟨x, hxs⟩).2
  · intro hy
    have hxb : pushBwd eqv y ∈ C₀.support := by
      simp only [pushBwd, dite_eq_left_of_eq_true (eq_true hy)]; exact (eqv.symm ⟨y, hy⟩).2
    obtain ⟨D, hD, hbx⟩ := Config.mem_support_iff.mp hxb
    exact ⟨D.image (pushFwd eqv), Finset.mem_image.mpr ⟨D, hD, rfl⟩,
      Finset.mem_image.mpr ⟨pushBwd eqv y, hbx, pushFwd_pushBwd eqv hy⟩⟩

private lemma pushConfig_equiv {k n : ℕ} (C₀ : Config k n) {S : Finset (Fin n)}
    (eqv : ↥C₀.support ≃o ↥S) : Nonempty ((pushConfig C₀ eqv).diagram.Equiv C₀.diagram) := by
  let C' := pushConfig C₀ eqv
  have hsup : C'.support = S := pushConfig_support C₀ eqv
  let iso : ↥C₀.support ≃o ↥C'.support :=
    { toFun := fun x ↦ ⟨pushFwd eqv x.1, by
        rw [hsup]; simp only [pushFwd, dite_eq_left_of_eq_true (eq_true x.2)]; exact (eqv x).2⟩
      invFun := fun y ↦ ⟨pushBwd eqv y.1, by
        have hy : y.1 ∈ S := hsup ▸ y.2
        simp only [pushBwd, dite_eq_left_of_eq_true (eq_true hy)]; exact (eqv.symm ⟨y.1, hy⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (pushBwd_pushFwd eqv x.2)
      right_inv := fun y ↦ Subtype.ext (pushFwd_pushBwd eqv (hsup ▸ y.2))
      map_rel_iff' := fun {a b} ↦ by
        change pushFwd eqv a.1 ≤ pushFwd eqv b.1 ↔ a ≤ b
        simp only [pushFwd, dite_eq_left_of_eq_true (eq_true a.2),
          dite_eq_left_of_eq_true (eq_true b.2)]
        exact eqv.le_iff_le }
  refine ⟨GroupoidDiagram.Equiv.symm { toOrderIso := iso, map_adj_iff := ?_, map_label := ?_ }⟩
  · intro u v; rw [Config.diagram_adj_iff, Config.diagram_adj_iff]
    change ({(iso u).1, (iso v).1} : Finset (Fin n)) ∈
        C₀.edges.image (Finset.image (pushFwd eqv)) ↔ _
    constructor
    · intro hmem; obtain ⟨D, hD, hDeq⟩ := Finset.mem_image.mp hmem
      have h1 : ({u.1, v.1} : Finset (Fin n)) = D := by
        rw [← pushRound C₀ eqv hD, hDeq]
        ext z; simp [iso, pushBwd_pushFwd eqv u.2, pushBwd_pushFwd eqv v.2]
      exact h1 ▸ hD
    · intro hmem; exact Finset.mem_image.mpr ⟨{u.1, v.1}, hmem, by ext z; simp [iso]⟩
  · intro e he; induction e using Sym2.ind with | _ u v =>
    have hadj : C₀.diagram.graph.Adj u v := he
    have hadj' : C'.diagram.graph.Adj (iso u) (iso v) :=
      Finset.mem_image.mpr ⟨{u.1, v.1}, hadj, by ext z; simp [iso]⟩
    change C'.diagram.label ⟨s(iso u, iso v), hadj'⟩ = C₀.diagram.label ⟨s(u, v), hadj⟩
    rw [Config.diagram_label_mk, Config.diagram_label_mk]
    change C₀.label ⟨({(iso u).1, (iso v).1} : Finset (Fin n)).image (pushBwd eqv), _⟩ = _
    congr 1; ext1; ext z; simp [iso, pushBwd_pushFwd eqv u.2, pushBwd_pushFwd eqv v.2]

/-- Every configuration equivalence class $\widetilde{C}$ has exact cardinality
$\binom{n}{\gamma(\widetilde{C})}$. -/
theorem card_configClass_eq_choose {k n : ℕ} (q : Quotient (configSetoid k n)) :
    Fintype.card {C : Config k n // Quotient.mk (configSetoid k n) C = q} =
      n.choose (quotientGamma q) := by
  classical
  induction q using Quotient.inductionOn with | h C₀ =>
  rw [quotientGamma_mk]
  let mkIso (S : Finset (Fin n)) (hS : S.card = C₀.gamma) : ↥C₀.support ≃o ↥S :=
    (C₀.support.orderIsoOfFin rfl).symm.trans (S.orderIsoOfFin hS)
  let e : {C : Config k n // Quotient.mk (configSetoid k n) C = Quotient.mk (configSetoid k n) C₀} ≃
      ↥((Finset.univ : Finset (Fin n)).powersetCard C₀.gamma) :=
    { toFun := fun C ↦ ⟨C.1.support, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Config.gamma_eq_of_equiv (Quotient.exact (s := configSetoid k n) C.2)⟩⟩
      invFun := fun S ↦ ⟨pushConfig C₀ (mkIso S.1 (Finset.mem_powersetCard.mp S.2).2),
        Quotient.sound (pushConfig_equiv C₀ (mkIso S.1 (Finset.mem_powersetCard.mp S.2).2))⟩
      left_inv := fun C ↦ Subtype.ext (by
        have hsup : C.1.support.card = C₀.gamma :=
          Config.gamma_eq_of_equiv (Quotient.exact (s := configSetoid k n) C.2)
        exact config_eq_of_equiv_of_support_eq
          (Quotient.exact (s := configSetoid k n)
            ((Quotient.sound (pushConfig_equiv C₀ (mkIso C.1.support hsup))).trans C.2.symm))
          (pushConfig_support C₀ (mkIso C.1.support hsup)))
      right_inv := fun S ↦ Subtype.ext (pushConfig_support C₀ (mkIso S.1 _)) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Every disjoint configuration equivalence class has exact size $\binom{n}{2k}$. -/
theorem card_disjointConfigClass_eq_choose {k n : ℕ}
    (q : Quotient (disjointConfigSetoid k n)) :
    Fintype.card {C : {C : Config k n // C.IsDisjoint} //
      Quotient.mk (disjointConfigSetoid k n) C = q} = n.choose (2 * k) := by
  induction q using Quotient.inductionOn with | h C₀ =>
  let q' := Quotient.mk (configSetoid k n) C₀.1
  let e : {C : {C : Config k n // C.IsDisjoint} //
      Quotient.mk (disjointConfigSetoid k n) C = Quotient.mk (disjointConfigSetoid k n) C₀} ≃
      {C : Config k n // Quotient.mk (configSetoid k n) C = q'} :=
    { toFun := fun ⟨⟨C, _⟩, hq⟩ ↦
        ⟨C, Quotient.sound (s := configSetoid k n)
          (Quotient.exact (s := disjointConfigSetoid k n) hq)⟩
      invFun := fun ⟨C, hq⟩ ↦
        ⟨⟨C, (Config.isDisjoint_iff_of_equiv
            (Quotient.exact (s := configSetoid k n) hq)).mpr C₀.2⟩,
          Quotient.sound (s := disjointConfigSetoid k n)
            (Quotient.exact (s := configSetoid k n) hq)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, card_configClass_eq_choose q', quotientGamma_mk, C₀.2.gamma_eq]

/-- Equivalence splitting configuration equivalence classes into non-disjoint and disjoint classes:
$\mathcal{C}_{k,n} / {\sim} \simeq
(\overline{\mathcal{C}}_{k,n} / {\sim}) \sqcup (\mathcal{D}_{k,n} / {\sim})$. -/
def quotientConfigEquivSum (k n : ℕ) :
    Quotient (configSetoid k n) ≃
      Quotient (nonDisjointConfigSetoid k n) ⊕ Quotient (disjointConfigSetoid k n) where
  toFun := Quotient.lift (fun C ↦
    if h : C.IsDisjoint then Sum.inr (Quotient.mk (disjointConfigSetoid k n) ⟨C, h⟩)
    else Sum.inl (Quotient.mk (nonDisjointConfigSetoid k n) ⟨C, h⟩)) fun C₁ C₂ hrel ↦ by
      have hiff := Config.isDisjoint_iff_of_equiv hrel
      split_ifs with h1 h2 h2
      · exact congrArg Sum.inr (Quotient.sound (s := disjointConfigSetoid k n) hrel)
      · exact False.elim (h2 (hiff.mp h1))
      · exact False.elim (h1 (hiff.mpr h2))
      · exact congrArg Sum.inl (Quotient.sound (s := nonDisjointConfigSetoid k n) hrel)
  invFun := Sum.elim
    (Quotient.lift (fun C ↦ Quotient.mk (configSetoid k n) C.1)
      fun _ _ h ↦ Quotient.sound (s := configSetoid k n)
        (configSetoid_iff.mpr (nonDisjointConfigSetoid_iff.mp h)))
    (Quotient.lift (fun C ↦ Quotient.mk (configSetoid k n) C.1)
      fun _ _ h ↦ Quotient.sound (s := configSetoid k n)
        (configSetoid_iff.mpr (disjointConfigSetoid_iff.mp h)))
  left_inv := fun q ↦ Quotient.inductionOn q fun C ↦ by
    rw [Quotient.lift_mk (s := configSetoid k n)]
    by_cases hC : C.IsDisjoint
    · simp only [hC, ↓reduceDIte, Sum.elim_inr]
      exact Quotient.lift_mk (s := disjointConfigSetoid k n) _ _ _
    · simp only [hC, ↓reduceDIte, Sum.elim_inl]
      exact Quotient.lift_mk (s := nonDisjointConfigSetoid k n) _ _ _
  right_inv := fun s ↦ by
    rcases s with q | q <;> refine Quotient.inductionOn q fun ⟨C, hC⟩ ↦ ?_
    · rw [Sum.elim_inl, Quotient.lift_mk (s := nonDisjointConfigSetoid k n),
        Quotient.lift_mk (s := configSetoid k n)]
      simp [hC]
    · rw [Sum.elim_inr, Quotient.lift_mk (s := disjointConfigSetoid k n),
        Quotient.lift_mk (s := configSetoid k n)]
      simp [hC]

/-- The number of all configuration equivalence classes splits as the sum of non-disjoint and
disjoint equivalence class counts. -/
theorem card_quotientConfig_eq_add (k n : ℕ) :
    Fintype.card (Quotient (configSetoid k n)) =
      Fintype.card (Quotient (nonDisjointConfigSetoid k n)) +
        Fintype.card (Quotient (disjointConfigSetoid k n)) := by
  rw [Fintype.card_congr (quotientConfigEquivSum k n), Fintype.card_sum]

end Lemma2

end Papers.arxiv_2407_16766
