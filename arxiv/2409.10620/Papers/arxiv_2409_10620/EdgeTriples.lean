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

public import Papers.arxiv_2409_10620.PentagonCount

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Incident Pentagons (Corollary 1) and Small-Span Edge Triples

This module formalizes Corollary 1 (`\label{corollary1}`) and defines the small-span edge-triple
sets ($e_4$ and $e_5$) of Reimbay Reimbayev, *"The Lower Bound for Number of Hexagons in
Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`).

## Main declarations

- `edgePentagons`, `edgePentagons_def`, `IsUniqueTriangleQuad.card_edgePentagons`: Corollary 1,
  proving every edge $ab \in E(G)$ belongs to $2(k-2)(k-4)$ induced pentagons.
- `edgeTriplesOnLeFour`, `edgeTriplesOnLeFour_def`: 3-edge subsets spanning $\le 4$ vertices
  ($e_4$).
- `edgeTriplesOnFive`, `edgeTriplesOnFive_def`: 3-edge subsets spanning $= 5$ vertices ($e_5$).

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Corollary 1 (`\label{corollary1}`, lines 177--185): `edgePentagons`,
    `IsUniqueTriangleQuad.card_edgePentagons`.
  - Proposition 4 (lines 212--219): `edgeTriplesOnLeFour`, `edgeTriplesOnFive` (counted in
    `EdgeTripleCounts.lean`).
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Corollary 1: Pentagons Containing a Fixed Edge -/

section EdgePentagons

variable {V : Type*}

/-- The finset of induced pentagons (5-element vertex subsets inducing `cycleGraph 5`)
containing both endpoints of an edge `e`. -/
noncomputable def edgePentagons [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard 5).filter fun S : Finset V ↦
    Nonempty (cycleGraph 5 ≃g G.induce (S : Set V)) ∧ ∀ x ∈ e, x ∈ S

/-- Definitional unfolding of `edgePentagons`. -/
theorem edgePentagons_def [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    [DecidablePred fun S : Finset V ↦
      Nonempty (cycleGraph 5 ≃g G.induce (S : Set V)) ∧ ∀ x ∈ e, x ∈ S] :
    edgePentagons G e = ((Finset.univ : Finset V).powersetCard 5).filter fun S : Finset V ↦
      Nonempty (cycleGraph 5 ≃g G.induce (S : Set V)) ∧ ∀ x ∈ e, x ∈ S := by
  unfold edgePentagons
  congr!

private noncomputable def cycleFiveIso' [DecidableEq V] {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hna02 : ¬ G.Adj v₀ v₂) (hna03 : ¬ G.Adj v₀ v₃)
    (hna13 : ¬ G.Adj v₁ v₃) (hna14 : ¬ G.Adj v₁ v₄) (hna24 : ¬ G.Adj v₂ v₄)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne24 : v₂ ≠ v₄) :
    cycleGraph 5 ≃g G.induce (({v₀, v₁, v₂, v₃, v₄} : Finset V) : Set V) := by
  let S₀ : Finset V := {v₀, v₁, v₂, v₃, v₄}
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne04 : v₀ ≠ v₄ := h40.ne.symm
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  let f : Fin 5 ≃ (S₀ : Set V) :=
    { toFun := ![⟨v₀, by simp [S₀]⟩, ⟨v₁, by simp [S₀]⟩, ⟨v₂, by simp [S₀]⟩,
        ⟨v₃, by simp [S₀]⟩, ⟨v₄, by simp [S₀]⟩]
      invFun := fun x ↦
        if x.1 = v₀ then 0 else if x.1 = v₁ then 1 else if x.1 = v₂ then 2 else
        if x.1 = v₃ then 3 else 4
      left_inv := fun i ↦ by
        fin_cases i <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm,
            hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm] }
  change cycleGraph 5 ≃g G.induce (S₀ : Set V)
  refine ⟨f, fun {i j} ↦ ?_⟩
  have hna20 : ¬ G.Adj v₂ v₀ := fun h ↦ hna02 h.symm
  have hna30 : ¬ G.Adj v₃ v₀ := fun h ↦ hna03 h.symm
  have hna31 : ¬ G.Adj v₃ v₁ := fun h ↦ hna13 h.symm
  have hna41 : ¬ G.Adj v₄ v₁ := fun h ↦ hna14 h.symm
  have hna42 : ¬ G.Adj v₄ v₂ := fun h ↦ hna24 h.symm
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    first
    | exact iff_of_true (by
        simp [f, comap_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
          h34, h34.symm, h40, h40.symm]) (by decide)
    | exact iff_of_false (by
        simp [f, comap_adj, hna02, hna20, hna03, hna30, hna13, hna31,
          hna14, hna41, hna24, hna42]) (by decide)

private lemma cycleFive_rotate_edge (ia ib : Fin 5) (hiab : (cycleGraph 5).Adj ia ib) :
    ∃ i0 i1 i2 i3 i4 : Fin 5, i0 = ia ∧ i1 = ib ∧
      (cycleGraph 5).Adj i0 i1 ∧ (cycleGraph 5).Adj i1 i2 ∧
      (cycleGraph 5).Adj i2 i3 ∧ (cycleGraph 5).Adj i3 i4 ∧
      (cycleGraph 5).Adj i4 i0 ∧
      ¬ (cycleGraph 5).Adj i0 i2 ∧ ¬ (cycleGraph 5).Adj i0 i3 ∧
      ¬ (cycleGraph 5).Adj i1 i3 ∧ ¬ (cycleGraph 5).Adj i1 i4 ∧
      ¬ (cycleGraph 5).Adj i2 i4 ∧
      ∀ k : Fin 5, k = i0 ∨ k = i1 ∨ k = i2 ∨ k = i3 ∨ k = i4 := by
  fin_cases ia <;> fin_cases ib <;> revert hiab <;> decide

/-- Every edge `ab` of a `k`-regular graph satisfying `IsUniqueTriangleQuad` belongs to
`2 * (k - 2) * (k - 4)` induced pentagons. -/
theorem IsUniqueTriangleQuad.card_edgePentagons [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {a b : V} (hab : G.Adj a b) :
    (edgePentagons G s(a, b)).card = 2 * (k - 2) * (k - 4) := by
  classical
  have : Nontrivial V := ⟨⟨a, b, hab.ne⟩⟩
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  let c := hG.uniqueTrianglePartner hab
  let Na := G.neighborFinset a \ {b, c}
  let Nb := G.neighborFinset b \ {a, c}
  have hNa_card : Na.card = k - 2 := by
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset a x).mpr hab
      · exact (G.mem_neighborFinset a c).mpr (hG.adj_left_uniqueTrianglePartner hab)
    rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_pair (hG.adj_right_uniqueTrianglePartner hab).ne,
      G.card_neighborFinset_eq_degree, hreg a]
  have hNb_card : Nb.card = k - 2 := by
    have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset b x).mpr hab.symm
      · exact (G.mem_neighborFinset b c).mpr (hG.adj_right_uniqueTrianglePartner hab)
    rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_pair (hG.adj_left_uniqueTrianglePartner hab).ne,
      G.card_neighborFinset_eq_degree, hreg b]
  let f := hG.neighborEquivOfAdj hab
  let ValidTriples : Finset (V × V × V) :=
    Na.biUnion fun x ↦
      (Nb.filter fun y ↦ ¬ G.Adj x y).biUnion fun y ↦
        ((G.commonNeighbors x y).toFinset.filter fun z ↦ ¬ G.Adj z a ∧ ¬ G.Adj z b).image
          fun z ↦ (x, y, z)
  have hvalid_card : ValidTriples.card = 2 * (k - 2) * (k - 4) := by
    rw [Finset.card_biUnion (fun x₁ _ x₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, h12⟩ := h2
      exact hne (Prod.mk.inj h12).1.symm)]
    have heach_x : ∀ x ∈ Na,
        ((Nb.filter fun y ↦ ¬ G.Adj x y).biUnion fun y ↦
          ((G.commonNeighbors x y).toFinset.filter fun z ↦ ¬ G.Adj z a ∧ ¬ G.Adj z b).image
            fun z ↦ (x, y, z)).card = 2 * (k - 4) := by
      intro x hx
      have hx_props := Finset.mem_sdiff.mp hx
      have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx_props.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_props
      have hxb : x ≠ b := fun h ↦ hx_props.2 (Or.inl h)
      have hxc : x ≠ c := fun h ↦ hx_props.2 (Or.inr h)
      have hnab_x : ¬ G.Adj b x := fun hbx ↦
        hxc (hG.uniqueTrianglePartner_eq hab hax hbx)
      have hnx_b : ¬ G.Adj x b := fun hxb_adj ↦ hnab_x hxb_adj.symm
      let fx := (f ⟨x, hx⟩).1
      have hfx_Nb : fx ∈ Nb := (f ⟨x, hx⟩).2
      have hfx_props := Finset.mem_sdiff.mp hfx_Nb
      have hbfx : G.Adj b fx := (G.mem_neighborFinset b fx).mp hfx_props.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfx_props
      have hfx_ne_a : fx ≠ a := fun h ↦ hfx_props.2 (Or.inl h)
      have hfx_ne_c : fx ≠ c := fun h ↦ hfx_props.2 (Or.inr h)
      have hna_afx : ¬ G.Adj a fx := fun hafx ↦
        hfx_ne_c (hG.uniqueTrianglePartner_eq hab hafx hbfx)
      have hxfx : G.Adj x fx :=
        (hG.neighborEquivOfAdj_eq_iff hab hx hfx_Nb).mp rfl
      have hfilt_y : (Nb.filter fun y ↦ ¬ G.Adj x y) = Nb.erase fx := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hy, hna⟩ ↦ ⟨?_, hy⟩, fun ⟨hne, hy⟩ ↦ ⟨hy, ?_⟩⟩
        · rintro rfl; exact hna hxfx
        · intro hxy
          exact hne ((hG.neighborEquivOfAdj_eq_iff hab hx hy).mpr hxy).symm
      rw [hfilt_y]
      let AllYZ : Finset (V × V) :=
        (Nb.erase fx).biUnion fun y ↦ (G.commonNeighbors x y).toFinset.image fun z ↦ (y, z)
      have hAllYZ_card : AllYZ.card = 2 * (k - 3) := by
        rw [Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦ by
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1
          obtain ⟨_, _, h12⟩ := h2
          exact hne (Prod.mk.inj h12).1.symm)]
        have heach_y : ∀ y ∈ Nb.erase fx,
            ((G.commonNeighbors x y).toFinset.image fun z ↦ (y, z)).card = 2 := by
          intro y hy
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
          have hy_er := Finset.mem_erase.mp hy
          have hy_Nb := Finset.mem_sdiff.mp hy_er.2
          have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hy_Nb.1
          have hnay : ¬ G.Adj a y := fun hay ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_Nb
            exact hy_Nb.2 (Or.inr (hG.uniqueTrianglePartner_eq hab hay hby))
          have hnxy : ¬ G.Adj x y := fun hxy ↦
            hy_er.1 ((hG.neighborEquivOfAdj_eq_iff hab hx hy_er.2).mpr hxy).symm
          have hxy_ne : x ≠ y := fun h ↦ hnay (h ▸ hax)
          rw [Set.toFinset_card, hG.card_commonNeighbors_eq_two hxy_ne hnxy]
        rw [Finset.sum_congr rfl heach_y, Finset.sum_const,
          Finset.card_erase_of_mem hfx_Nb, hNb_card, smul_eq_mul, mul_comm]
        omega
      let z₁ := hG.uniqueTrianglePartner hax
      have haz₁ : G.Adj a z₁ := hG.adj_left_uniqueTrianglePartner hax
      have hxz₁ : G.Adj x z₁ := hG.adj_right_uniqueTrianglePartner hax
      have hz1b_ne : z₁ ≠ b := fun h ↦ hnab_x (h ▸ hxz₁.symm)
      have hnaz1_b : ¬ G.Adj z₁ b := fun hz1b ↦ by
        have cz1 : z₁ = c := hG.uniqueTrianglePartner_eq hab haz₁ hz1b.symm
        have hac := hG.adj_left_uniqueTrianglePartner hab
        have hbc := hG.adj_right_uniqueTrianglePartner hab
        have cb : b = hG.uniqueTrianglePartner hac :=
          hG.uniqueTrianglePartner_eq hac hab hbc.symm
        have hcx : G.Adj c x := (cz1 ▸ hxz₁).symm
        have cx : x = hG.uniqueTrianglePartner hac :=
          hG.uniqueTrianglePartner_eq hac hax hcx
        exact hxb (cx.trans cb.symm)
      have ha_cm_z1b : a ∈ G.commonNeighbors z₁ b :=
        (mem_commonNeighbors G).mpr ⟨haz₁.symm, hab.symm⟩
      let y₁ := hG.uniqueQuadPartner hz1b_ne hnaz1_b ha_cm_z1b
      have hy1_spec := hG.uniqueQuadPartner_spec hz1b_ne hnaz1_b ha_cm_z1b
      have hy1_cm : G.Adj z₁ y₁ ∧ G.Adj b y₁ := (mem_commonNeighbors G).mp hy1_spec.1
      have hy1_ne_fx : y₁ ≠ fx := by
        intro hEq
        have hfxz1 : G.Adj z₁ fx := hEq ▸ hy1_cm.1
        have t1 := hG.uniqueTrianglePartner_eq hxz₁ hax.symm haz₁.symm
        have t2 := hG.uniqueTrianglePartner_eq hxz₁ hxfx hfxz1
        exact hfx_ne_a (t2.trans t1.symm)
      have hy1_ne_c : y₁ ≠ c := by
        intro hEq
        have hz1c : G.Adj z₁ c := hEq ▸ hy1_cm.1
        have hac := hG.adj_left_uniqueTrianglePartner hab
        have hbc := hG.adj_right_uniqueTrianglePartner hab
        have t1 := hG.uniqueTrianglePartner_eq hac hab hbc.symm
        have t2 := hG.uniqueTrianglePartner_eq hac haz₁ hz1c.symm
        exact hz1b_ne (t2.trans t1.symm)
      have hy1_mem : (y₁, z₁) ∈ AllYZ := by
        simp only [AllYZ, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
          Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq]
        refine ⟨y₁, ⟨hy1_ne_fx, ⟨hy1_cm.2, ?_⟩⟩, z₁, ⟨hxz₁, hy1_cm.1.symm⟩, rfl, rfl⟩
        rintro (h | h)
        · exact hy1_spec.2.1 h
        · exact hy1_ne_c h
      let z₂ := fx
      let y₂ := hG.uniqueTrianglePartner hbfx
      have hby₂ : G.Adj b y₂ := hG.adj_left_uniqueTrianglePartner hbfx
      have hfxy₂ : G.Adj fx y₂ := hG.adj_right_uniqueTrianglePartner hbfx
      have hy2_ne_a : y₂ ≠ a := fun h ↦ hna_afx (h ▸ hfxy₂.symm)
      have hy2_ne_c : y₂ ≠ c := by
        intro hEq
        have hfxc : G.Adj fx c := hEq ▸ hfxy₂
        have hbc := hG.adj_right_uniqueTrianglePartner hab
        have t1 := hG.uniqueTrianglePartner_eq hbc hab.symm
          (hG.adj_left_uniqueTrianglePartner hab).symm
        have t2 := hG.uniqueTrianglePartner_eq hbc hbfx hfxc.symm
        exact hfx_ne_a (t2.trans t1.symm)
      have hy2_mem : (y₂, z₂) ∈ AllYZ := by
        simp only [AllYZ, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
          Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq]
        refine ⟨y₂, ⟨hfxy₂.ne.symm, ⟨hby₂, ?_⟩⟩, z₂, ⟨hxfx, hfxy₂.symm⟩, rfl, rfl⟩
        rintro (h | h)
        · exact hy2_ne_a h
        · exact hy2_ne_c h
      have hp12_ne : (y₁, z₁) ≠ (y₂, z₂) := by
        intro h
        have hz12 : z₁ = fx := (Prod.mk.inj h).2
        exact hna_afx (hz12 ▸ haz₁)
      have hsub_yz :
          ((Nb.erase fx).biUnion fun y ↦
            ((G.commonNeighbors x y).toFinset.filter fun z ↦ ¬ G.Adj z a ∧ ¬ G.Adj z b).image
              fun z ↦ (x, y, z)).card =
            (AllYZ.filter fun p : V × V ↦ ¬ G.Adj p.2 a ∧ ¬ G.Adj p.2 b).card := by
        refine Finset.card_bij (fun (t : V × V × V) _ ↦ (t.2.1, t.2.2)) ?_ ?_ ?_
        · intro ⟨x', y', z'⟩ ht
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Prod.mk.injEq] at ht
          obtain ⟨y, hy, z, ⟨hz_cm, hza, hzb⟩, rfl, rfl, rfl⟩ := ht
          simp only [AllYZ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨⟨y, hy, z, hz_cm, rfl, rfl⟩, hza, hzb⟩
        · intro ⟨x₁, y₁', z₁'⟩ h1 ⟨x₂, y₂', z₂'⟩ h2 hEq
          simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
          obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := h1
          obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := h2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          rfl
        · intro ⟨y, z⟩ hp
          simp only [AllYZ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
            Prod.mk.injEq] at hp
          obtain ⟨⟨y', hy', z', hz_cm, rfl, rfl⟩, hza, hzb⟩ := hp
          refine ⟨(x, y', z'), ?_, rfl⟩
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
          exact ⟨y', hy', z', ⟨hz_cm, hza, hzb⟩, trivial, rfl, rfl⟩
      have hfilt_yz :
          (AllYZ.filter fun p : V × V ↦ ¬ G.Adj p.2 a ∧ ¬ G.Adj p.2 b) =
            (AllYZ.erase (y₁, z₁)).erase (y₂, z₂) := by
        ext ⟨y, z⟩
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hp, hza, hzb⟩
          refine ⟨?_, ?_, hp⟩
          · intro hEq
            have hz : z = fx := (Prod.mk.inj hEq).2
            exact hzb (hz ▸ hbfx.symm)
          · intro hEq
            have hz : z = z₁ := (Prod.mk.inj hEq).2
            exact hza (hz ▸ haz₁.symm)
        · rintro ⟨hne2, hne1, hp⟩
          refine ⟨hp, ?_, ?_⟩
          · intro hza
            simp only [AllYZ, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
              Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
              Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq] at hp
            obtain ⟨y', ⟨_, ⟨hby', hy'ac⟩⟩, z', ⟨hxz', hy'z'⟩, rfl, rfl⟩ := hp
            push Not at hy'ac
            have hz_eq : z' = z₁ :=
              hG.uniqueTrianglePartner_eq hax hza.symm hxz'
            have hy_eq : y' = y₁ := by
              have hcm : y' ∈ G.commonNeighbors z₁ b :=
                (mem_commonNeighbors G).mpr ⟨hz_eq ▸ hy'z'.symm, hby'⟩
              exact (hy1_spec.2.2 y' hcm).resolve_left hy'ac.1
            exact hne1 (Prod.ext hy_eq hz_eq)
          · intro hzb
            simp only [AllYZ, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
              Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
              Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq] at hp
            obtain ⟨y', ⟨_, ⟨hby', hy'ac⟩⟩, z', ⟨hxz', hy'z'⟩, rfl, rfl⟩ := hp
            push Not at hy'ac
            have hza_no : z' ≠ a := fun h ↦ hy'ac.2 (by
              have : G.Adj a y' := h ▸ hy'z'.symm
              exact hG.uniqueTrianglePartner_eq hab this hby')
            have ha_cm_xb : a ∈ G.commonNeighbors x b :=
              (mem_commonNeighbors G).mpr ⟨hax.symm, hab.symm⟩
            have hspec_xb := hG.uniqueQuadPartner_spec hxb hnx_b ha_cm_xb
            have hz_cm_xb : z' ∈ G.commonNeighbors x b :=
              (mem_commonNeighbors G).mpr ⟨hxz', hzb.symm⟩
            have hfx_cm_xb : fx ∈ G.commonNeighbors x b :=
              (mem_commonNeighbors G).mpr ⟨hxfx, hbfx⟩
            have hfx_eq_qp : fx = hG.uniqueQuadPartner hxb hnx_b ha_cm_xb :=
              (hspec_xb.2.2 fx hfx_cm_xb).resolve_left hfx_ne_a
            have hz_eq : z' = fx := by
              have := (hspec_xb.2.2 z' hz_cm_xb).resolve_left hza_no
              exact this.trans hfx_eq_qp.symm
            have hy_eq : y' = y₂ :=
              hG.uniqueTrianglePartner_eq hbfx hby' (hz_eq ▸ hy'z'.symm)
            exact hne2 (Prod.ext hy_eq hz_eq)
      rw [hsub_yz, hfilt_yz,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp12_ne.symm, hy2_mem⟩),
        Finset.card_erase_of_mem hy1_mem, hAllYZ_card]
      omega
    rw [Finset.sum_congr rfl heach_x, Finset.sum_const, hNa_card, smul_eq_mul]
    ring
  rw [← hvalid_card]
  refine (Finset.card_bij (fun (t : V × V × V) _ ↦ ({a, b, t.1, t.2.1, t.2.2} : Finset V))
    ?_ ?_ ?_).symm
  · intro ⟨x, y, z⟩ ht
    simp only [ValidTriples, Na, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq] at ht
    obtain ⟨x', ⟨hax, hxac⟩, y', ⟨⟨hby, hybc⟩, hnxy⟩, z', ⟨⟨hxz, hyz⟩, hnza, hnzb⟩,
      rfl, rfl, rfl⟩ := ht
    push Not at hxac hybc
    have hnay : ¬ G.Adj a y' := fun hay ↦ hybc.2 (hG.uniqueTrianglePartner_eq hab hay hby)
    have hnbx : ¬ G.Adj b x' := fun hbx ↦ hxac.2 (hG.uniqueTrianglePartner_eq hab hax hbx)
    have hxy : x' ≠ y' := fun h ↦ hnay (h ▸ hax)
    have hza : z' ≠ a := fun h ↦ hnay (h ▸ hyz.symm)
    have hzb : z' ≠ b := fun h ↦ hnbx (h ▸ hxz.symm)
    have hzx : z' ≠ x' := hxz.ne.symm
    have hzy : z' ≠ y' := hyz.ne.symm
    have hcard5 : ({a, b, x', y', z'} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hax.ne, hybc.1.symm, hza.symm]),
        Finset.card_insert_of_notMem (by simp [hxac.1.symm, hby.ne, hzb.symm]),
        Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
        Finset.card_pair hzy.symm]
    have hS_eq : ({a, b, x', y', z'} : Finset V) = {a, x', z', y', b} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    rw [edgePentagons_def]
    simp only [Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    refine ⟨hcard5, ?_, by simp, by simp⟩
    rw [hS_eq]
    exact ⟨cycleFiveIso' hax hxz hyz.symm hby.symm hab.symm
      (fun h ↦ hnza h.symm) hnay (fun h ↦ hnxy h) (fun h ↦ hnbx h.symm)
      hnzb
      hza.symm hybc.1.symm hxy hxac.1 hzb⟩
  · intro ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 hEq
    simp only [ValidTriples, Na, Nb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq] at h1 h2
    obtain ⟨x₁', ⟨hax1, hx1ac⟩, y₁', ⟨⟨hby1, hy1bc⟩, _⟩, z₁',
      ⟨⟨hxz1, hyz1⟩, hnza1, hnzb1⟩, rfl, rfl, rfl⟩ := h1
    obtain ⟨x₂', ⟨hax2, hx2ac⟩, y₂', ⟨⟨hby2, hy2bc⟩, _⟩, z₂',
      ⟨⟨hxz2, hyz2⟩, hnza2, hnzb2⟩, rfl, rfl, rfl⟩ := h2
    dsimp only at hEq
    push Not at hx1ac hy1bc hx2ac hy2bc
    have hx2_in : x₂' ∈ ({a, b, x₁', y₁', z₁'} : Finset V) := by
      have : x₂' ∈ ({a, b, x₂', y₂', z₂'} : Finset V) := by simp
      rwa [← hEq] at this
    have hx2_eq : x₂' = x₁' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_in
      rcases hx2_in with rfl | rfl | rfl | rfl | rfl
      · exact absurd hax2 G.irrefl
      · exact absurd rfl hx2ac.1
      · rfl
      · exact absurd (hG.uniqueTrianglePartner_eq hab hax2 hby1) hy1bc.2
      · exact absurd hax2.symm hnza1
    subst hx2_eq
    have hy2_in : y₂' ∈ ({a, b, x₂', y₁', z₁'} : Finset V) := by
      have : y₂' ∈ ({a, b, x₂', y₂', z₂'} : Finset V) := by simp
      rwa [← hEq] at this
    have hy2_eq : y₂' = y₁' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2_in
      rcases hy2_in with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy2bc.1
      · exact absurd hby2 G.irrefl
      · exact absurd hby2 (fun hbx ↦ hx2ac.2 (hG.uniqueTrianglePartner_eq hab hax2 hbx))
      · rfl
      · exact absurd hby2.symm hnzb1
    subst hy2_eq
    have hz2_in : z₂' ∈ ({a, b, x₂', y₂', z₁'} : Finset V) := by
      have : z₂' ∈ ({a, b, x₂', y₂', z₂'} : Finset V) := by simp
      rwa [← hEq] at this
    have hz2_eq : z₂' = z₁' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2_in
      rcases hz2_in with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hG.uniqueTrianglePartner_eq hab hyz2.symm hby2) hy2bc.2
      · exact absurd (hG.uniqueTrianglePartner_eq hab hax2 hxz2.symm) hx2ac.2
      · exact absurd hxz2 G.irrefl
      · exact absurd hyz2 G.irrefl
      · rfl
    subst hz2_eq
    rfl
  · intro S hS
    rw [edgePentagons_def] at hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hS
    obtain ⟨hcardS, ⟨φ⟩, haS, hbS⟩ := hS
    have hinj : Function.Injective (fun i : Fin 5 ↦ (φ i).1) :=
      Subtype.val_injective.comp φ.injective
    have hadj : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔ G.Adj (φ i).1 (φ j).1 :=
      fun i j ↦ φ.map_adj_iff.symm
    have hS_eq : S = Finset.univ.image (fun i : Fin 5 ↦ (φ i).1) := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (φ i).2
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcardS]
    rw [hS_eq, Finset.mem_image] at haS hbS
    obtain ⟨ia, _, hia⟩ := haS
    obtain ⟨ib, _, hib⟩ := hbS
    have hiab : (cycleGraph 5).Adj ia ib :=
      (hadj ia ib).mpr (by rw [hia, hib]; exact hab)
    obtain ⟨i0, i1, i2, i3, i4, rfl, rfl, h01, h12, h23, h34, h40,
      hna02, hna03, hna13, hna14, hna24, hcov⟩ := cycleFive_rotate_edge ia ib hiab
    let x := (φ i4).1
    let y := (φ i2).1
    let z := (φ i3).1
    have hax : G.Adj a x := by rw [← hia]; exact ((hadj i4 i0).mp h40).symm
    have hby : G.Adj b y := by rw [← hib]; exact (hadj i1 i2).mp h12
    have hxz : G.Adj x z := ((hadj i3 i4).mp h34).symm
    have hyz : G.Adj y z := (hadj i2 i3).mp h23
    have hnza : ¬ G.Adj z a := fun h ↦ hna03 ((hadj i0 i3).mpr (by rw [hia]; exact h.symm))
    have hnzb : ¬ G.Adj z b := fun h ↦ hna13 ((hadj i1 i3).mpr (by rw [hib]; exact h.symm))
    have hnxy : ¬ G.Adj x y := fun h ↦ hna24 ((hadj i2 i4).mpr h.symm)
    have hx_Na : x ∈ Na := by
      simp only [Na, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hax, ?_⟩
      rintro (hEq | hEq)
      · have h41 : i4 = i1 := hinj (hEq.trans hib.symm)
        exact hna13 (h41 ▸ h34).symm
      · have hbx : G.Adj b x := hEq.symm ▸ hG.adj_right_uniqueTrianglePartner hab
        exact hna14 ((hadj i1 i4).mpr (by rw [hib]; exact hbx))
    have hy_Nb : y ∈ Nb := by
      simp only [Nb, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hby, ?_⟩
      rintro (hEq | hEq)
      · have h20 : i2 = i0 := hinj (hEq.trans hia.symm)
        exact hna03 (h20 ▸ h23)
      · have hay : G.Adj a y := hEq.symm ▸ hG.adj_left_uniqueTrianglePartner hab
        exact hna02 ((hadj i0 i2).mpr (by rw [hia]; exact hay))
    refine ⟨(x, y, z), ?_, ?_⟩
    · simp only [ValidTriples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Set.mem_toFinset, mem_commonNeighbors, Prod.mk.injEq]
      exact ⟨x, hx_Na, y, ⟨hy_Nb, hnxy⟩, z, ⟨⟨hxz, hyz⟩, hnza, hnzb⟩, rfl, rfl, rfl⟩
    · refine Eq.trans ?_ hS_eq.symm
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, ← hia, ← hib, x, y, z]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      · rintro ⟨m, rfl⟩
        rcases hcov m with rfl | rfl | rfl | rfl | rfl <;> simp

end EdgePentagons

/-! ### 2. Proposition 4: Edge Triples Spanning at Most 4 or Exactly 5 Vertices -/

section EdgeTriplesSection

variable {V : Type*}

/-- The finset of 3-edge subsets of `G` whose endpoints span at most `4` vertices (`e_4`). -/
noncomputable def edgeTriplesOnLeFour [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (G.edgeFinset.powersetCard 3).filter fun T ↦
    (T.biUnion Sym2.toFinset).card ≤ 4

/-- Definitional unfolding of `edgeTriplesOnLeFour`. -/
theorem edgeTriplesOnLeFour_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeTriplesOnLeFour G = (G.edgeFinset.powersetCard 3).filter fun T ↦
      (T.biUnion Sym2.toFinset).card ≤ 4 := by
  unfold edgeTriplesOnLeFour
  congr!

/-- The finset of 3-edge subsets of `G` whose endpoints span exactly `5` vertices (`e_5`). -/
noncomputable def edgeTriplesOnFive [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (G.edgeFinset.powersetCard 3).filter fun T ↦
    (T.biUnion Sym2.toFinset).card = 5

/-- Definitional unfolding of `edgeTriplesOnFive`. -/
theorem edgeTriplesOnFive_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeTriplesOnFive G = (G.edgeFinset.powersetCard 3).filter fun T ↦
      (T.biUnion Sym2.toFinset).card = 5 := by
  unfold edgeTriplesOnFive
  congr!

end EdgeTriplesSection

end Papers.arxiv_2409_10620

