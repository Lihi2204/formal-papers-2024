module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedGlobalBounds
public import Papers.arxiv_2406_17820.ConstrainedExtraGadgets
public import Papers.arxiv_2406_17820.EdgeBounds

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Maximizer Reductions, Coalescence Isomorphisms, and `X₃` Peeling

Shared Section 4 reductions and `partX3` peeling infrastructure for Theorem 1.2 in Xu and Zhou
(`arXiv:2406.17820`, under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Small-`n` Bounds, Maximizer Connectedness, and Spectral Comparisons -/

section MaximizerReductions

/-- For `1 ≤ |V| ≤ 4`, `ρ(G) ≤ dcc1SpectralBound |V| = |V| - 1`, with equality iff
`G ≃g K_{|V|}`. -/
theorem adjSpectralRadius_le_dcc1SpectralBound_of_card_le_four {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 4) :
    G.adjSpectralRadius ≤ dcc1SpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = dcc1SpectralBound (Fintype.card V) ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  classical
  have _ : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [dcc1SpectralBound_of_le_four hcard]
  have htop : (⊤ : SimpleGraph V).adjSpectralRadius = (Fintype.card V : ℝ) - 1 :=
    adjSpectralRadius_top
  refine ⟨(adjSpectralRadius_mono le_top).trans_eq htop, fun heq ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · rw [← htop, (connected_top (V := V)).adjSpectralRadius_eq_iff_eq_of_le_right le_top] at heq
    subst heq; exact ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }⟩
  · rw [iso.adjSpectralRadius_eq, adjSpectralRadius_top, Fintype.card_fin]

/-- Any spectral-radius maximizer among `DCC₁`-free graphs on `V` is connected. -/
theorem connected_of_max_dcc1Free {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDCC1 G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius) :
    G.Connected := by
  classical
  by_contra hnot
  let r : V := Classical.arbitrary V
  let c₀ := G.connectedComponentMk r
  let rep : G.ConnectedComponent → V := fun c ↦ (Quot.exists_rep c).choose
  have hrep : ∀ c, G.connectedComponentMk (rep c) = c := fun c ↦ (Quot.exists_rep c).choose_spec
  let bridges : SimpleGraph V :=
    { Adj := fun x y ↦ (x = r ∧ ∃ c ≠ c₀, y = rep c) ∨ (y = r ∧ ∃ c ≠ c₀, x = rep c)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim
        (fun ⟨hx, c, hc, hrc⟩ ↦ hc ((hrep c).symm.trans (congrArg _ (hx ▸ hrc).symm)))
        (fun ⟨hx, c, hc, hrc⟩ ↦ hc ((hrep c).symm.trans (congrArg _ (hx ▸ hrc).symm)))⟩ }
  let G' : SimpleGraph V := G ⊔ bridges
  have hG_lt : G < G' := lt_of_le_of_ne le_sup_left fun heq ↦ by
    obtain ⟨z, hz⟩ : ∃ z : V, ¬ G.Reachable r z := by
      by_contra! hall; exact hnot (G.connected_iff_exists_forall_reachable.mpr ⟨r, hall⟩)
    have hcz : G.connectedComponentMk z ≠ c₀ := fun h ↦ hz (ConnectedComponent.eq.mp h.symm)
    have hb : G'.Adj r (rep (G.connectedComponentMk z)) := Or.inr (Or.inl ⟨rfl, _, hcz, rfl⟩)
    rw [← heq] at hb
    exact hcz ((hrep _).symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj hb).symm)
  have hG'_conn : G'.Connected := G'.connected_iff_exists_forall_reachable.mpr ⟨r, fun x ↦ by
    by_cases hcx : G.connectedComponentMk x = c₀
    · exact (ConnectedComponent.eq.mp hcx.symm).mono le_sup_left
    · exact (Adj.reachable (G := G') (Or.inr (Or.inl ⟨rfl, _, hcx, rfl⟩))).trans
        ((ConnectedComponent.eq.mp (hrep _)).mono le_sup_left)⟩
  have hG'_notDCC1 : ¬ HasDCC1 G' := fun hDCC ↦ by
    obtain ⟨u, p, hp⟩ := hasDCC1_iff.mp hDCC
    have hcyc := (isDoublyChordedCycle_iff.mp hp.isDoublyChordedCycle).1
    have hno_b : ∀ x ∈ p.support, ∀ y ∈ p.support, ¬ bridges.Adj x y := fun x hx y hy hbr ↦ by
      have hsplit : ∀ c ≠ c₀, (∀ z ∈ p.support, G.connectedComponentMk z ≠ c) ∨
          (∀ z ∈ p.support, G.connectedComponentMk z = c) := fun c hc ↦
        cycle_support_subset_of_at_most_one_bridge (A := {z : V | G.connectedComponentMk z ≠ c})
          (B := {z : V | G.connectedComponentMk z = c})
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2) (fun _ ↦ ne_or_eq _ c) r (rep c)
          (fun {a b} hadj ↦ by
            rcases hadj with ha | ⟨rfl, c', _, rfl⟩ | ⟨rfl, c', _, rfl⟩
            · have heq := ConnectedComponent.connectedComponentMk_eq_of_adj ha
              exact if hac : G.connectedComponentMk a = c
                then Or.inr (Or.inl ⟨hac, heq.symm.trans hac⟩)
                else Or.inl ⟨hac, fun h ↦ hac (heq.trans h)⟩
            · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ rfl))
                else Or.inl ⟨hc.symm, fun h ↦ hc' ((hrep c').symm.trans h)⟩
            · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ Sym2.eq_swap))
                else Or.inl ⟨fun h ↦ hc' ((hrep c').symm.trans h), hc.symm⟩) hcyc
      rcases hbr with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ <;>
        exact (hsplit c hc).elim (fun hA ↦ hA (rep c) (by assumption) (hrep c))
          (fun hB ↦ hc.symm (hB r (by assumption)))
    let S : Set V := {z | z ∈ p.support}
    let iso : G'.induce S ≃g G.induce S :=
      { toEquiv := Equiv.refl S, map_rel_iff' := fun {a b} ↦ ⟨Or.inl, fun h ↦
          (by exact h : G.Adj a.1 b.1 ∨ bridges.Adj a.1 b.1).elim id
            (fun hb ↦ absurd hb (hno_b a.1 a.2 b.1 b.2))⟩ }
    exact hG <| HasDCC1.of_embedding (.induce S) <| (Iso.hasDCC1_iff iso).mp <| hasDCC1_iff.mpr
      ⟨⟨u, p.start_mem_support⟩, p.induce S fun _ h ↦ h, (isDCC1_induce_iff fun _ h ↦ h).mpr hp⟩
  exact absurd (hmax G' inferInstance hG'_notDCC1)
    (not_le_of_gt (hG'_conn.adjSpectralRadius_lt_of_lt_right hG_lt))

/-- Convenience wrapper for `not_isCutVertex_of_max_adjSpectralRadius`. -/
theorem not_isCutVertex_of_max_dcc1Free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {u : V} {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hx_max : ∀ v, x v ≤ x u)
    {v : V} (hvu : v ≠ u) : ¬ IsCutVertex G v :=
  not_isCutVertex_of_max_adjSpectralRadius hDCC1 hmax hx_pos hx_eig hx_max hvu

/-- Any equal-order `DCC₁`-free graph `G'` with larger spectral radius contradicts maximality. -/
theorem false_of_lt_adjSpectralRadius_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hcard : Fintype.card W = Fintype.card V) (hG' : ¬ HasDCC1 G')
    (hlt : G.adjSpectralRadius < G'.adjSpectralRadius) : False := by
  classical
  let e : W ≃ V := (Fintype.equivFinOfCardEq hcard).trans (Fintype.equivFin V).symm
  have hiso : G' ≃g G'.map e.toEmbedding := Iso.map e G'
  have hle := hmax _ inferInstance (fun h ↦ hG' ((Iso.hasDCC1_iff hiso).mpr h))
  rw [← hiso.adjSpectralRadius_eq] at hle; exact not_le_of_gt hlt hle

/-- At `n = 7`, `ρ(K₁ ∨ 2K₃) = 1 + √7 < 37 / 10 < 1 / 2 + √(41 / 4) = dcc1SpectralBound 7`. -/
theorem windmillGraph_two_adjSpectralRadius_lt_dcc1SpectralBound_seven :
    (windmillGraph 2).adjSpectralRadius < dcc1SpectralBound 7 := by
  rw [adjSpectralRadius_windmillGraph (by omega),
    dcc1SpectralBound_of_six_le_le_nine (by omega) (by omega)]
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 27 / 10)).mpr
      (by norm_num : 3 * ((2 : ℕ) : ℝ) + 1 < (27 / 10) ^ 2),
    Real.lt_sqrt_of_sq_lt (by norm_num : (16 / 5 : ℝ) ^ 2 < 2 * ((7 : ℕ) : ℝ) - 15 / 4)]

/-- At `n = 5`, `ρ(K_{3,2}) = √6 < 30861 / 10000 < ρ(F₁) = dcc1SpectralBound 5`. -/
theorem adjSpectralRadius_graphK3_five_lt_dcc1SpectralBound_five :
    (graphK3 5).adjSpectralRadius < dcc1SpectralBound 5 := by
  rw [adjSpectralRadius_graphK3_of_three_le (by omega), dcc1SpectralBound_five]
  linarith [graphF1_adjSpectralRadius_bounds.1,
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr
      (by norm_num : 3 * (((5 : ℕ) : ℝ) - 3) < (3 : ℝ) ^ 2)]

/-- At `n = 5`, `ρ(K_{1,1,3}) = 3 < 30861 / 10000 < ρ(F₁) = dcc1SpectralBound 5`. -/
theorem adjSpectralRadius_graphK11_five_lt_dcc1SpectralBound_five :
    (graphK11 5).adjSpectralRadius < dcc1SpectralBound 5 := by
  rw [adjSpectralRadius_graphK11 (by omega), dccSpectralBound_def, dcc1SpectralBound_five]
  linarith [graphF1_adjSpectralRadius_bounds.1,
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 51 / 20)).mpr
      (by norm_num : 2 * ((5 : ℕ) : ℝ) - 15 / 4 < (51 / 20) ^ 2)]

end MaximizerReductions

/-! ### 2. Coalescence Isomorphisms and `X₃` Peeling Infrastructure -/

section CoalescenceAndX3

private noncomputable def isoInduceOfBijectiveSymm {V W : Type*} {G : SimpleGraph V} {S : Set V}
    {H : SimpleGraph W} (toF : W → S) (hbij : Function.Bijective toF)
    (hadj : ∀ a b : W, G.Adj (toF a).1 (toF b).1 ↔ H.Adj a b) : G.induce S ≃g H where
  toEquiv := (Equiv.ofBijective toF hbij).symm
  map_rel_iff' := fun {x y} ↦ by
    obtain ⟨a, rfl⟩ := hbij.2 x; obtain ⟨b, rfl⟩ := hbij.2 y
    simp only [Equiv.ofBijective_symm_apply_apply]; exact (hadj a b).symm

/-- Congruence of graph isomorphisms on `coalesce G₁ G₂ u₁ u₂`. -/
def iso_coalesce_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (hu : e₁ u₁ = v₁) (hv : e₂ u₂ = v₂) :
    coalesce G₁ G₂ u₁ u₂ ≃g coalesce H₁ H₂ v₁ v₂ where
  toFun | .inl x => .inl (e₁ x)
        | .inr y => .inr ⟨e₂ y.1, fun h ↦ y.2 (e₂.injective (h.trans hv.symm))⟩
  invFun | .inl x => .inl (e₁.symm x)
         | .inr y => .inr ⟨e₂.symm y.1, fun h ↦ y.2 <| by
             have h' := congrArg e₂ h; rwa [e₂.apply_symm_apply, hv] at h'⟩
  left_inv := by rintro (x | y) <;> simp
  right_inv := by rintro (x | y) <;> simp
  map_rel_iff' := by
    rintro (x₁ | y₁) (x₂ | y₂) <;> dsimp only [RelIso.coe_fn_toEquiv, Equiv.coe_fn_mk]
    · simp only [coalesce_adj_inl_inl, e₁.map_adj_iff]
    · simp only [coalesce_adj_inl_inr, ← hu, e₁.injective.eq_iff, ← hv, e₂.map_adj_iff]
    · simp only [coalesce_adj_inr_inl, ← hu, e₁.injective.eq_iff, ← hv, e₂.map_adj_iff]
    · simp only [coalesce_adj_inr_inr, e₂.map_adj_iff]

@[simp]
lemma iso_coalesce_congr_inl {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (hu : e₁ u₁ = v₁) (hv : e₂ u₂ = v₂) (x : V₁) :
    iso_coalesce_congr e₁ e₂ hu hv (Sum.inl x) = Sum.inl (e₁ x) := by dsimp [iso_coalesce_congr]

@[simp]
lemma iso_coalesce_congr_inr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (hu : e₁ u₁ = v₁) (hv : e₂ u₂ = v₂)
    (y : {y : V₂ // y ≠ u₂}) :
    iso_coalesce_congr e₁ e₂ hu hv (Sum.inr y) =
      Sum.inr ⟨e₂ y.1, fun h ↦ y.2 (e₂.injective (h.trans hv.symm))⟩ := by
  dsimp [iso_coalesce_congr]

/-- If `A ∪ B = univ`, `A ∩ B = {u}`, and every edge lies inside `A` or `B`, then `G` is
isomorphic to `coalesce (G.induce A) (G.induce B) ⟨u, _⟩ ⟨u, _⟩`. -/
noncomputable def iso_coalesce_of_subsingleton_inter {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {u : V} (hAB : A ∪ B = Set.univ) (hinter : A ∩ B = {u})
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    G ≃g coalesce (G.induce A) (G.induce B)
      ⟨u, ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).1⟩
      ⟨u, ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).2⟩ := by
  classical
  have huB : u ∈ B := ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).2
  have hinter_eq : ∀ {x : V}, x ∈ A → x ∈ B → x = u := fun {x} hxA hxB ↦
    Set.mem_singleton_iff.mp (hinter ▸ Set.mem_inter hxA hxB)
  let toFun : V → A ⊕ {y : B // y ≠ ⟨u, huB⟩} := fun x ↦
    if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr
      ⟨⟨x, ((Set.mem_union x A B).mp (hAB ▸ Set.mem_univ x)).resolve_left hx⟩,
       fun h ↦ hx ((Subtype.mk.inj h).symm ▸
         ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).1)⟩
  let invFun : A ⊕ {y : B // y ≠ ⟨u, huB⟩} → V | .inl x => x.1 | .inr y => y.1.1
  refine ⟨⟨toFun, invFun, fun x ↦ by dsimp [toFun, invFun]; split_ifs <;> rfl, by
    rintro (⟨x, hx⟩ | ⟨⟨y, hyB⟩, hyu⟩)
    · dsimp [toFun, invFun]; simp [hx]
    · have hyA : y ∉ A := fun hyA ↦ hyu (Subtype.ext (hinter_eq hyA hyB))
      dsimp [toFun, invFun]; simp [hyA]⟩, fun {x y} ↦ by
    dsimp [toFun]; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp [hx, hy]
    · simp only [hx, ↓reduceDIte, hy, coalesce_adj_inl_inr, Subtype.ext_iff, induce_adj]
      exact ⟨fun ⟨hxu, huy⟩ ↦ hxu ▸ huy, fun hxy ↦ (hsep hxy).elim (fun ⟨_, h⟩ ↦ absurd h hy)
        (fun ⟨hxB, _⟩ ↦ ⟨hinter_eq hx hxB, hinter_eq hx hxB ▸ hxy⟩)⟩
    · simp only [hx, ↓reduceDIte, hy, coalesce_adj_inr_inl, Subtype.ext_iff, induce_adj]
      exact ⟨fun ⟨hyu, hxu⟩ ↦ hyu ▸ hxu, fun hxy ↦ (hsep hxy).elim (fun ⟨h, _⟩ ↦ absurd h hx)
        (fun ⟨_, hyB⟩ ↦ ⟨hinter_eq hy hyB, hinter_eq hy hyB ▸ hxy⟩)⟩
    · simp [hx, hy]⟩

/-- Anchor property of `iso_coalesce_of_subsingleton_inter` at the overlap vertex `u`. -/
lemma iso_coalesce_of_subsingleton_inter_anchor {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {u : V} (hAB : A ∪ B = Set.univ) (hinter : A ∩ B = {u})
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    iso_coalesce_of_subsingleton_inter hAB hinter hsep u =
      Sum.inl ⟨u, ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).1⟩ := by
  classical
  have huA : u ∈ A := ((Set.mem_inter_iff u A B).mp (hinter ▸ Set.mem_singleton u)).1
  dsimp [iso_coalesce_of_subsingleton_inter]; simp [huA]

/-- In a `DCC₁`-free graph, every `X`-neighbor of `v ∈ partX3 G X` also lies in `partX3 G X`. -/
theorem mem_partX3_of_adj_mem_partX3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u v w : V}
    (hv : v ∈ partX3 G (G.neighborFinset u)) (hw : w ∈ G.neighborFinset u) (hvw : G.Adj v w) :
    w ∈ partX3 G (G.neighborFinset u) := by
  obtain ⟨a, ha, b, hb, _, _, hfv, _, _⟩ :=
    exists_triangle_of_mem_partX3 (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hv
  rcases Finset.mem_insert.mp (hfv ▸ Finset.mem_filter.mpr ⟨hw, hvw⟩) with rfl | hwb
  · exact ha
  · exact Finset.mem_singleton.mp hwb ▸ hb

/-- When no vertex outside `u` is a cut vertex, every `G`-neighbor of `v ∈ partX3 G X` lies in
`insert u (partX3 G X)`. -/
theorem adj_mem_insert_partX3_of_mem_partX3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {v w : V}
    (hv : v ∈ partX3 G (G.neighborFinset u)) (hvw : G.Adj v w) :
    w = u ∨ w ∈ partX3 G (G.neighborFinset u) := by
  by_cases hwu : w = u
  · exact Or.inl hwu
  · by_cases hwX : w ∈ G.neighborFinset u
    · exact Or.inr (mem_partX3_of_adj_mem_partX3 hDCC1 hv hwX hvw)
    · exact absurd hvw
        (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hv) w
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu, hwX]⟩))

/-- In a `DCC₁`-free graph, the subgraph induced on `{u} ∪ partX3 G X` is isomorphic to
`windmillGraph ((partX3 G X).card / 3)` via an isomorphism mapping `⟨u, _⟩` to `Sum.inl ()`. -/
noncomputable def induce_insert_partX3_iso_windmillGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    G.induce {z : V | z = u ∨ z ∈ partX3 G (G.neighborFinset u)} ≃g
      windmillGraph ((partX3 G (G.neighborFinset u)).card / 3) := by
  classical
  set X := G.neighborFinset u; set X3 := partX3 G X; set r := X3.card / 3
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  let tri : V → Finset V := fun v ↦ insert v (X.filter (G.Adj v))
  have htri_mem : ∀ {v : V}, v ∈ X3 →
      (tri v).card = 3 ∧ tri v ⊆ X3 ∧ (∀ w ∈ tri v, tri w = tri v ∧ w ∈ X3) ∧
      (∀ x ∈ tri v, ∀ y ∈ tri v, x ≠ y → G.Adj x y) := by
    intro v hv
    obtain ⟨a, ha3, b, hb3, _, hab, hfv, hfa, hfb⟩ := exists_triangle_of_mem_partX3 hP4 hv
    have htv : tri v = {v, a, b} := by simp [tri, hfv]
    have hva : G.Adj v a := (Finset.mem_filter.mp (hfv ▸ Finset.mem_insert_self a {b})).2
    have hvb : G.Adj v b :=
      (Finset.mem_filter.mp (hfv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    refine ⟨by rw [Finset.card_insert_of_notMem (by simp), ← degIn_apply,
        (mem_partX3_iff.mp hv).2.1], fun z hz ↦ ?_, fun w hw ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [htv, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [htv, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> first | exact ⟨rfl, hv⟩ |
        exact ⟨by ext z; simp [tri, hfv, hfa]; tauto, ha3⟩ |
        exact ⟨by ext z; simp [tri, hfv, hfb]; tauto, hb3⟩
    · simp only [htv, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | exact hva | exact hvb | exact hab |
          exact hva.symm | exact hvb.symm | exact hab.symm
  let Ts : Finset (Finset V) := X3.image tri
  have hbiU : Ts.biUnion id = X3 := by
    ext w; simp only [Ts, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ ((htri_mem hv).2.2.1 w hw).2,
      fun hw ↦ ⟨tri w, ⟨w, hw, rfl⟩, Finset.mem_insert_self _ _⟩⟩
  have hdisj : Set.PairwiseDisjoint (Ts : Set (Finset V)) id := fun _ h₁ _ h₂ hne ↦
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne <| by
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp h₂
      exact ((htri_mem hv₁).2.2.1 w hw1).1.symm.trans ((htri_mem hv₂).2.2.1 w hw2).1
  have hTs_card : Ts.card = r := by
    have hsum : X3.card = ∑ _T ∈ Ts, 3 := by
      conv_lhs => rw [← hbiU, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun T hT ↦
        let ⟨v, hv, h⟩ := Finset.mem_image.mp hT; h ▸ (htri_mem hv).1
    rw [Finset.sum_const, smul_eq_mul] at hsum; dsimp [r]; omega
  let eT : Fin r ≃ Ts := (Fintype.equivFinOfCardEq (by simp [hTs_card])).symm
  let eV : ∀ k : Fin r, Fin 3 ≃ (eT k).1 := fun k ↦ (Fintype.equivFinOfCardEq <| by
    obtain ⟨v, hv, hvT⟩ := Finset.mem_image.mp (eT k).2
    rw [Fintype.card_coe, ← hvT, (htri_mem hv).1]).symm
  have heV_mem : ∀ k j, (eV k j).1 ∈ X3 := fun k j ↦ by
    obtain ⟨v, hv, hvT⟩ := Finset.mem_image.mp (eT k).2
    exact (htri_mem hv).2.1 (by rw [hvT]; exact (eV k j).2)
  let g : Unit ⊕ (Fin r × Fin 3) → {z : V | z = u ∨ z ∈ X3}
    | .inl () => ⟨u, Or.inl rfl⟩ | .inr (k, j) => ⟨(eV k j).1, Or.inr (heV_mem k j)⟩
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | ⟨k₁, j₁⟩) (⟨⟩ | ⟨k₂, j₂⟩) h
      · rfl
      · dsimp only [g] at h; exact False.elim (G.ne_of_adj ((G.mem_neighborFinset u _).mp
          (mem_partX3_iff.mp (heV_mem k₂ j₂)).1) (Subtype.mk.inj h))
      · dsimp only [g] at h; exact False.elim (G.ne_of_adj ((G.mem_neighborFinset u _).mp
          (mem_partX3_iff.mp (heV_mem k₁ j₁)).1) (Subtype.mk.inj h).symm)
      · have hw : (eV k₁ j₁).1 = (eV k₂ j₂).1 := Subtype.mk.inj h
        have hk : k₁ = k₂ := eT.injective <| Subtype.ext <| by_contra fun hne ↦
          Finset.disjoint_left.mp (hdisj (eT k₁).2 (eT k₂).2 hne) (eV k₁ j₁).2 (hw ▸ (eV k₂ j₂).2)
        subst hk; exact congrArg (Sum.inr ∘ (k₁, ·)) ((eV k₁).injective (Subtype.ext hw))
    · rintro ⟨z, rfl | hz3⟩
      · exact ⟨Sum.inl (), rfl⟩
      · obtain ⟨T, hT, hzT⟩ := Finset.mem_biUnion.mp (hbiU ▸ hz3)
        let k : Fin r := eT.symm ⟨T, hT⟩
        exact ⟨Sum.inr (k, (eV k).symm ⟨z, by simpa [k] using hzT⟩), Subtype.ext (by simp [g])⟩
  have hadj_g : ∀ a b : Unit ⊕ (Fin r × Fin 3),
      G.Adj (g a).1 (g b).1 ↔ (windmillGraph r).Adj a b := by
    rintro (⟨⟩ | ⟨k₁, j₁⟩) (⟨⟩ | ⟨k₂, j₂⟩)
    · simp [g, windmillGraph_def]
    · simpa [g, windmillGraph_def] using
        (G.mem_neighborFinset u _).mp (mem_partX3_iff.mp (heV_mem k₂ j₂)).1
    · simpa [g, windmillGraph_def] using
        ((G.mem_neighborFinset u _).mp (mem_partX3_iff.mp (heV_mem k₁ j₁)).1).symm
    · dsimp only [g]
      rw [windmillGraph_def, SimpleGraph.join_adj_inr, disjointCopies_adj, top_adj]
      refine ⟨fun hadj ↦ ?_, fun ⟨hk, hj⟩ ↦ ?_⟩
      · obtain ⟨v₁, hv₁, hvT₁⟩ := Finset.mem_image.mp (eT k₁).2
        have hw₂_in_T1 : (eV k₂ j₂).1 ∈ (eT k₁).1 := by
          rw [← hvT₁, ← ((htri_mem hv₁).2.2.1 _ (by rw [hvT₁]; exact (eV k₁ j₁).2)).1]
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨(mem_partX3_iff.mp (heV_mem k₂ j₂)).1, hadj⟩)
        have hk : k₁ = k₂ := eT.injective <| Subtype.ext <| by_contra fun hne ↦
          Finset.disjoint_left.mp (hdisj (eT k₁).2 (eT k₂).2 hne) hw₂_in_T1 (eV k₂ j₂).2
        exact ⟨hk, fun hj ↦ by dsimp only at hk hj; subst hk hj; exact G.loopless.irrefl _ hadj⟩
      · dsimp only at hk hj; subst hk
        obtain ⟨v, hv, hvT⟩ := Finset.mem_image.mp (eT k₁).2
        exact (htri_mem hv).2.2.2 _ (by rw [hvT]; exact (eV k₁ j₁).2) _
          (by rw [hvT]; exact (eV k₁ j₂).2) (fun heq ↦ hj ((eV k₁).injective (Subtype.ext heq)))
  exact isoInduceOfBijectiveSymm g hbij hadj_g

/-- Anchor property of `induce_insert_partX3_iso_windmillGraph` at `⟨u, Or.inl rfl⟩`. -/
lemma induce_insert_partX3_iso_windmillGraph_anchor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (u : V) :
    induce_insert_partX3_iso_windmillGraph hDCC1 u ⟨u, Or.inl rfl⟩ = Sum.inl () := by
  classical
  dsimp [induce_insert_partX3_iso_windmillGraph, isoInduceOfBijectiveSymm]
  exact Equiv.ofBijective_symm_apply_apply _ _ (Sum.inl ())

private noncomputable def coalesceInducePartX3Iso {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V}
    (hadj_X3 : ∀ {v w : V},
      v ∈ partX3 G (G.neighborFinset u) → G.Adj v w → w = u ∨ w ∈ partX3 G (G.neighborFinset u))
    {H : SimpleGraph W} {v₀ : W}
    (eH : G.induce {z : V | z ∉ partX3 G (G.neighborFinset u)} ≃g H)
    (heH : eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = v₀) :
    G ≃g coalesce (windmillGraph ((partX3 G (G.neighborFinset u)).card / 3)) H (Sum.inl ()) v₀ :=
  let A : Set V := {z : V | z = u ∨ z ∈ partX3 G (G.neighborFinset u)}
  let B : Set V := {z : V | z ∉ partX3 G (G.neighborFinset u)}
  have hAB : A ∪ B = Set.univ := Set.ext fun z ↦ ⟨fun _ ↦ Set.mem_univ z, fun _ ↦
    if hz : z ∈ partX3 G (G.neighborFinset u) then .inl (.inr hz) else .inr hz⟩
  have hinter : A ∩ B = {u} := Set.ext fun z ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, A, B]
    refine ⟨fun ⟨hzA, hzB⟩ ↦ hzA.resolve_right hzB, fun hz ↦ ?_⟩
    rw [hz]; exact ⟨.inl rfl, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩
  have hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun {x y} hxy ↦
    if hx3 : x ∈ partX3 G (G.neighborFinset u) then .inl ⟨.inr hx3, hadj_X3 hx3 hxy⟩
    else if hy3 : y ∈ partX3 G (G.neighborFinset u) then .inl ⟨hadj_X3 hy3 hxy.symm, .inr hy3⟩
    else .inr ⟨hx3, hy3⟩
  (iso_coalesce_of_subsingleton_inter hAB hinter hsep).trans
    (iso_coalesce_congr (induce_insert_partX3_iso_windmillGraph hDCC1 u) eH
      (induce_insert_partX3_iso_windmillGraph_anchor hDCC1 u) heH)

private def induceUnivIso {V : Type*} (G : SimpleGraph V) (S : Set V) (hS : ∀ z, z ∈ S) :
    G ≃g G.induce S :=
  ⟨⟨fun z ↦ ⟨z, hS z⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Peeling `partX3 G X` from `G` yields either `G ≃g H` (if `X₃ = ∅`) or
`G ≃g coalesce (windmillGraph r) H (Sum.inl ()) v₀` (if `X₃.Nonempty`, `r = |X₃| / 3 ≥ 1`). -/
theorem iso_windmill_or_coalesce_of_induce_not_mem_partX3
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {H : SimpleGraph W} {v₀ : W}
    (eH : G.induce {z : V | z ∉ partX3 G (G.neighborFinset u)} ≃g H)
    (heH : eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = v₀) :
    let r := (partX3 G (G.neighborFinset u)).card / 3
    (partX3 G (G.neighborFinset u) = ∅ → Fintype.card V = Fintype.card W ∧ Nonempty (G ≃g H)) ∧
      ((partX3 G (G.neighborFinset u)).Nonempty →
        1 ≤ r ∧ Fintype.card V = 3 * r + Fintype.card W ∧
          Nonempty (G ≃g coalesce (windmillGraph r) H (Sum.inl ()) v₀)) := by
  classical
  refine ⟨fun hX3_e ↦ ?_, fun hX3_ne ↦ ?_⟩
  · have hiso :=
      (induceUnivIso G _ fun z hz ↦ (hX3_e ▸ Finset.notMem_empty z) hz).trans eH
    exact ⟨Fintype.card_congr hiso.toEquiv, ⟨hiso⟩⟩
  · have h3dvd := three_dvd_card_partX3 (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
    have hiso := coalesceInducePartX3Iso hDCC1
      (fun hv hvw ↦ adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut hv hvw) eH heH
    have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
    have hcardV := Fintype.card_congr hiso.toEquiv
    rw [card_coalesce_vertex, card_windmillGraph_vertex] at hcardV
    exact ⟨by have := hX3_ne.card_pos; omega, by omega, ⟨hiso⟩⟩

/-- The apex `Sum.inl ()` has degree at least `1` in `windmillGraph r` when `1 ≤ r`. -/
theorem one_le_degree_windmill_apex {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ (windmillGraph r).degree (Sum.inl ()) := by
  classical
  rw [← card_neighborFinset_eq_degree, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  refine ⟨Sum.inr (⟨0, hr⟩, 0), (mem_neighborFinset _ _ _).mpr ?_⟩
  rw [windmillGraph_def]; trivial

/-- Contradict maximality of `G` whenever `G[V \ X₃] ≃g H` with `H` dominated by `graphK11 m`
both standalone and under coalescence with `windmillGraph r`. -/
theorem false_of_induce_not_mem_partX3_iso_lt_graphK11
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H' : SimpleGraph V) (dH' : DecidableRel H'.Adj),
      ¬ HasDCC1 H' → @SimpleGraph.adjSpectralRadius V _ H' dH' ≤ G.adjSpectralRadius)
    {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₀ : W}
    (eH : G.induce {z : V | z ∉ partX3 G (G.neighborFinset u)} ≃g H)
    (heH : eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = v₀)
    {m : ℕ} (hm : 2 ≤ m) (hcardW : Fintype.card W = m)
    (hlt_base : H.adjSpectralRadius < (graphK11 m).adjSpectralRadius)
    (hlt_coal : ∀ r : ℕ, 1 ≤ r →
      (coalesce (windmillGraph r) H (Sum.inl ()) v₀).adjSpectralRadius <
        (coalesce (windmillGraph r) (graphK11 m)
          (Sum.inl ()) ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius) :
    False := by
  classical
  obtain ⟨h0, hne⟩ := iso_windmill_or_coalesce_of_induce_not_mem_partX3 hDCC1 hconn hcut eH heH
  by_cases hX3 : (partX3 G (G.neighborFinset u)).Nonempty
  · obtain ⟨hr, hcardV, ⟨hiso⟩⟩ := hne hX3
    let r := (partX3 G (G.neighborFinset u)).card / 3
    exact false_of_lt_adjSpectralRadius_of_card_eq hmax
      (by rw [card_coalesce_vertex, card_windmillGraph_vertex, card_graphK11_vertex hm,
        hcardV, hcardW]; omega)
      (by rw [hasDCC1_coalesce_iff]
          exact not_or.mpr ⟨not_hasDCC1_windmillGraph r, not_hasDCC1_graphK11 m⟩)
      (hiso.adjSpectralRadius_eq ▸ hlt_coal r hr)
  · obtain ⟨hcardV, ⟨hiso⟩⟩ := h0 (Finset.not_nonempty_iff_eq_empty.mp hX3)
    exact false_of_lt_adjSpectralRadius_of_card_eq hmax
      (by rw [card_graphK11_vertex hm, hcardV, hcardW])
      (not_hasDCC1_graphK11 m) (hiso.adjSpectralRadius_eq ▸ hlt_base)

private def coalesceWindmillJoinUnitIso {W : Type*} (H : SimpleGraph W) (r : ℕ) :
    coalesce (windmillGraph r) (SimpleGraph.join (⊤ : SimpleGraph Unit) H)
        (Sum.inl ()) (Sum.inl ()) ≃g
      SimpleGraph.join (⊤ : SimpleGraph Unit)
        (H ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3))) where
  toFun | .inl (.inl ()) => .inl () | .inl (.inr p) => .inr (.inr p)
        | .inr ⟨.inl (), h⟩ => False.elim (h rfl) | .inr ⟨.inr w, _⟩ => .inr (.inl w)
  invFun | .inl () => .inl (.inl ()) | .inr (.inl w) => .inr ⟨.inr w, by simp⟩
         | .inr (.inr p) => .inl (.inr p)
  left_inv := by rintro ((⟨⟩ | p) | ⟨⟨⟩ | w, h⟩) <;> first | exact False.elim (h rfl) | rfl
  right_inv := by rintro (⟨⟩ | (w | p)) <;> rfl
  map_rel_iff' := by
    rintro ((⟨⟩ | p₁) | ⟨⟨⟩ | w₁, h₁⟩) ((⟨⟩ | p₂) | ⟨⟨⟩ | w₂, h₂⟩) <;>
      first | exact False.elim (h₁ rfl) | exact False.elim (h₂ rfl) |
        simp [windmillGraph_def, SimpleGraph.join_adj_inr]

private def joinUnitSumDisjointCopiesZeroIso {W : Type*} (H : SimpleGraph W) :
    SimpleGraph.join (⊤ : SimpleGraph Unit) H ≃g
      SimpleGraph.join (⊤ : SimpleGraph Unit)
        (H ⊕g disjointCopies 0 (⊤ : SimpleGraph (Fin 3))) where
  toFun | .inl () => .inl () | .inr w => .inr (.inl w)
  invFun | .inl () => .inl () | .inr (.inl w) => .inr w | .inr (.inr p) => Fin.elim0 p.1
  left_inv := by rintro (⟨⟩ | w) <;> rfl
  right_inv := by rintro (⟨⟩ | (w | ⟨k, _⟩)) <;> [rfl; rfl; exact Fin.elim0 k]
  map_rel_iff' := by rintro (⟨⟩ | w₁) (⟨⟩ | w₂) <;> simp [SimpleGraph.join_adj_inr]

private lemma mem_insert_of_univ_sdiff_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅) (z : V) :
    z ∈ insert u (G.neighborFinset u) :=
  by_contra fun hn ↦ (hY ▸ Finset.notMem_empty z) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hn⟩)

private lemma nonempty_iso_windmillJoin_of_bij {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V} {H : SimpleGraph W}
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅) (f : W → V)
    (hfX : ∀ x, f x ∈ G.neighborFinset u) (hf_not3 : ∀ x, f x ∉ partX3 G (G.neighborFinset u))
    (hf_inj : Function.Injective f)
    (hf_surj : ∀ z ∈ G.neighborFinset u, z ∉ partX3 G (G.neighborFinset u) → ∃ x, f x = z)
    (hadj : ∀ a b : W, G.Adj (f a) (f b) ↔ H.Adj a b) :
    Nonempty (G ≃g SimpleGraph.join (⊤ : SimpleGraph Unit)
      (H ⊕g disjointCopies ((partX3 G (G.neighborFinset u)).card / 3)
        (⊤ : SimpleGraph (Fin 3)))) := by
  classical
  let toF : Unit ⊕ W → {z : V | z ∉ partX3 G (G.neighborFinset u)}
    | .inl () => ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩
    | .inr x => ⟨f x, hf_not3 x⟩
  have hbij : Function.Bijective toF := by
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rintro (⟨⟩ | x₁) (⟨⟩ | x₂) h <;> dsimp only [toF] at h
      · rfl
      · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset u _).mp (hfX x₂)) (Subtype.mk.inj h))
      · exact False.elim
          (G.ne_of_adj ((G.mem_neighborFinset u _).mp (hfX x₁)) (Subtype.mk.inj h).symm)
      · exact congrArg Sum.inr (hf_inj (Subtype.mk.inj h))
    · rcases Finset.mem_insert.mp (mem_insert_of_univ_sdiff_eq_empty hY z) with rfl | hzX
      · exact ⟨.inl (), rfl⟩
      · obtain ⟨x, hx⟩ := hf_surj z hzX hz; exact ⟨.inr x, Subtype.ext hx⟩
  have hadj' : ∀ a b : Unit ⊕ W, G.Adj (toF a).1 (toF b).1 ↔
      (SimpleGraph.join (⊤ : SimpleGraph Unit) H).Adj a b := by
    rintro (⟨⟩ | a) (⟨⟩ | b)
    · simp [toF]
    · simpa [toF] using (G.mem_neighborFinset u _).mp (hfX b)
    · simpa [toF] using ((G.mem_neighborFinset u _).mp (hfX a)).symm
    · simpa [toF, SimpleGraph.join_adj_inr] using hadj a b
  let eH := isoInduceOfBijectiveSymm toF hbij hadj'
  have heH :
      eH ⟨u, fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1⟩ = .inl () := by
    dsimp [eH, isoInduceOfBijectiveSymm]
    exact Equiv.ofBijective_symm_apply_apply toF hbij (.inl ())
  by_cases hX3_ne : (partX3 G (G.neighborFinset u)).Nonempty
  · exact ⟨(coalesceInducePartX3Iso hDCC1 (fun hv hvw ↦
      (Finset.mem_insert.mp (mem_insert_of_univ_sdiff_eq_empty hY _)).elim Or.inl
        (fun hwX ↦ Or.inr (mem_partX3_of_adj_mem_partX3 hDCC1 hv hwX hvw))) eH heH).trans
      (coalesceWindmillJoinUnitIso H _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hX3_ne
    have hr0 : (partX3 G (G.neighborFinset u)).card / 3 = 0 := by rw [hX3_ne, Finset.card_empty]
    rw [hr0]; exact ⟨((induceUnivIso G _ fun z hz ↦
      (hX3_ne ▸ Finset.notMem_empty z) hz).trans eH).trans (joinUnitSumDisjointCopiesZeroIso H)⟩

/-- When `Y = ∅` and `X ⊆ partX3 G X`, `G ≃g windmillGraph ((partX3 G X).card / 3)`. -/
theorem nonempty_iso_windmillGraph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u : V}
    (hX : ∀ v ∈ G.neighborFinset u, v ∈ partX3 G (G.neighborFinset u))
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅) :
    Nonempty (G ≃g windmillGraph ((partX3 G (G.neighborFinset u)).card / 3)) :=
  ⟨(induceUnivIso G _ fun z ↦ (Finset.mem_insert.mp
      (mem_insert_of_univ_sdiff_eq_empty hY z)).imp id (hX z)).trans
    (induce_insert_partX3_iso_windmillGraph hDCC1 u)⟩

/-- When `Y = ∅` and `X \ X₃ = {v₁, v₂}` is an edge `v₁ v₂`,
`G ≃g windmillPlusK2Graph ((partX3 G X).card / 3)`. -/
theorem nonempty_iso_windmillPlusK2Graph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ : V}
    (hv12 : v₁ ≠ v₂) (hv₁ : v₁ ∈ G.neighborFinset u) (hv₂ : v₂ ∈ G.neighborFinset u)
    (hadj12 : G.Adj v₁ v₂) (hv₁_not3 : v₁ ∉ partX3 G (G.neighborFinset u))
    (hv₂_not3 : v₂ ∉ partX3 G (G.neighborFinset u))
    (hX : ∀ v ∈ G.neighborFinset u, v = v₁ ∨ v = v₂ ∨ v ∈ partX3 G (G.neighborFinset u))
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅) :
    Nonempty (G ≃g windmillPlusK2Graph ((partX3 G (G.neighborFinset u)).card / 3)) := by
  classical
  let f : Fin 2 → V | 0 => v₁ | 1 => v₂
  rw [windmillPlusK2Graph_def]
  refine nonempty_iso_windmillJoin_of_bij hDCC1 hY f ?_ ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro i j h; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h hv12 | exact absurd h hv12.symm
  · exact fun z hzX hz3 ↦ (hX z hzX).elim (fun h ↦ ⟨0, h.symm⟩)
      (fun h ↦ h.elim (fun h ↦ ⟨1, h.symm⟩) (absurd · hz3))
  · intro i j; fin_cases i <;> fin_cases j <;> simp [f, hadj12, hadj12.symm]

/-- When `Y = ∅` and `X \ X₃ = {x₀}`, `G ≃g windmillPlusK1Graph ((partX3 G X).card / 3)`. -/
theorem nonempty_iso_windmillPlusK1Graph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u x₀ : V}
    (hx₀ : x₀ ∈ G.neighborFinset u) (hx₀_not3 : x₀ ∉ partX3 G (G.neighborFinset u))
    (hX : ∀ v ∈ G.neighborFinset u, v = x₀ ∨ v ∈ partX3 G (G.neighborFinset u))
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅) :
    Nonempty (G ≃g windmillPlusK1Graph ((partX3 G (G.neighborFinset u)).card / 3)) := by
  classical
  rw [windmillPlusK1Graph_def]
  refine nonempty_iso_windmillJoin_of_bij hDCC1 hY (fun _ : Unit ↦ x₀)
    (fun _ ↦ hx₀) (fun _ ↦ hx₀_not3) (fun _ _ _ ↦ rfl)
    (fun z hzX hz3 ↦ (hX z hzX).elim (fun h ↦ ⟨(), h.symm⟩) (absurd · hz3))
    (fun _ _ ↦ by simp)

/-- When `Y = ∅` and `X \ X₃` is a star centered at `c` with leaf set `S`,
`G ≃g windmillPlusStarGraph S.card ((partX3 G X).card / 3)`. -/
theorem nonempty_iso_windmillPlusStarGraph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u c : V} {S : Finset V}
    (hc : c ∈ G.neighborFinset u) (hc_not3 : c ∉ partX3 G (G.neighborFinset u))
    (hcS : c ∉ S) (hSX : ∀ v ∈ S, v ∈ G.neighborFinset u)
    (hS_not3 : ∀ v ∈ S, v ∉ partX3 G (G.neighborFinset u))
    (hX : ∀ v ∈ G.neighborFinset u, v = c ∨ v ∈ S ∨ v ∈ partX3 G (G.neighborFinset u))
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅)
    (hadj_cS : ∀ v ∈ S, G.Adj c v) (hnot_SS : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ¬ G.Adj v₁ v₂) :
    Nonempty (G ≃g windmillPlusStarGraph S.card ((partX3 G (G.neighborFinset u)).card / 3)) := by
  classical
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let f : Fin 1 ⊕ Fin S.card → V | .inl _ => c | .inr j => (eS.symm j).1
  rw [windmillPlusStarGraph_def]
  refine nonempty_iso_windmillJoin_of_bij hDCC1 hY f ?_ ?_ ?_ ?_ ?_
  · rintro (i | j) <;> [exact hc; exact hSX _ (eS.symm j).2]
  · rintro (i | j) <;> [exact hc_not3; exact hS_not3 _ (eS.symm j).2]
  · rintro (i₁ | j₁) (i₂ | j₂) h <;> dsimp [f] at h
    · rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
    · exact absurd (h ▸ (eS.symm j₂).2) hcS
    · exact absurd (h.symm ▸ (eS.symm j₁).2) hcS
    · exact congrArg Sum.inr (eS.symm.injective (Subtype.ext h))
  · exact fun z hzX hz3 ↦ (hX z hzX).elim (fun h ↦ ⟨.inl 0, h.symm⟩)
      (fun h ↦ h.elim (fun h ↦ ⟨.inr (eS ⟨z, h⟩), by simp [f]⟩) (absurd · hz3))
  · rintro (i₁ | j₁) (i₂ | j₂)
    · simp [f]
    · simp [f, hadj_cS _ (eS.symm j₂).2]
    · simp [f, (hadj_cS _ (eS.symm j₁).2).symm]
    · simp [f, hnot_SS _ (eS.symm j₁).2 _ (eS.symm j₂).2]

/-- When `r = 0`, `windmillPlusStarGraph t 0` is isomorphic to `graphK11 (t + 2)`. -/
theorem windmillPlusStarGraph_zero_iso_graphK11 (t : ℕ) :
    Nonempty (windmillPlusStarGraph t 0 ≃g graphK11 (t + 2)) := by
  let e : Unit ⊕ ((Fin 1 ⊕ Fin t) ⊕ (Fin 0 × Fin 3)) ≃
      Σ i : Fin 3, Fin (![1, 1, (t + 2) - 2] i) :=
    { toFun := fun
        | .inl () => ⟨0, ⟨0, by simp⟩⟩ | .inr (.inl (.inl _)) => ⟨1, ⟨0, by simp⟩⟩
        | .inr (.inl (.inr j)) => ⟨2, ⟨j.1, by dsimp; omega⟩⟩ | .inr (.inr p) => Fin.elim0 p.1
      invFun := fun ⟨i, x⟩ ↦ match i with
        | 0 => .inl () | 1 => .inr (.inl (.inl 0))
        | 2 => .inr (.inl (.inr ⟨x.1, by have hx := x.2; dsimp at hx; omega⟩))
      left_inv := by
        rintro (⟨⟩ | ((a | b) | ⟨k, _⟩)) <;>
          first | exact Fin.elim0 k | simp [Fin.eq_zero a] | rfl
      right_inv := by rintro ⟨i, x⟩; fin_cases i <;>
        first | rfl | exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [Fin.eq_zero x]))) }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  rintro (⟨⟩ | ((a₁ | b₁) | ⟨k₁, _⟩)) (⟨⟩ | ((a₂ | b₂) | ⟨k₂, _⟩)) <;>
    first | exact Fin.elim0 k₁ | exact Fin.elim0 k₂ |
      simp [e, windmillPlusStarGraph_def, SimpleGraph.join_adj_inr, graphK11_adj, Fin.eq_zero]

/-- `windmillPlusK1Graph 1` ($K_1 \vee (K_1 \cup K_3)$) is isomorphic to `graphF1`
($K_2 \mathbin{u v} K_4$). -/
theorem windmillPlusK1Graph_one_iso_graphF1 : Nonempty (windmillPlusK1Graph 1 ≃g graphF1) := by
  let f : Unit ⊕ (Unit ⊕ (Fin 1 × Fin 3)) → Fin 2 ⊕ {y : Fin 4 // y ≠ 0}
    | .inl () => .inl 0 | .inr (.inl ()) => .inl 1
    | .inr (.inr (_, 0)) => .inr ⟨1, by decide⟩ | .inr (.inr (_, 1)) => .inr ⟨2, by decide⟩
    | .inr (.inr (_, 2)) => .inr ⟨3, by decide⟩
  let g : Fin 2 ⊕ {y : Fin 4 // y ≠ 0} → Unit ⊕ (Unit ⊕ (Fin 1 × Fin 3))
    | .inl 0 => .inl () | .inl 1 => .inr (.inl ())
    | .inr ⟨1, _⟩ => .inr (.inr (0, 0)) | .inr ⟨2, _⟩ => .inr (.inr (0, 1))
    | .inr ⟨3, _⟩ => .inr (.inr (0, 2)) | .inr ⟨0, h⟩ => False.elim (h rfl)
  refine ⟨⟨⟨f, g,
    by rintro (⟨⟩ | (⟨⟩ | p)) <;> first | rfl | (fin_cases p <;> rfl),
    by rintro (x | ⟨y, hy⟩) <;>
      [fin_cases x <;> rfl; (fin_cases y <;> first | exact False.elim (hy rfl) | rfl)]⟩, by
    rintro (⟨⟩ | (⟨⟩ | ⟨k₁, c₁⟩)) (⟨⟩ | (⟨⟩ | ⟨k₂, c₂⟩)) <;> (try fin_cases k₁) <;>
      (try fin_cases c₁) <;> (try fin_cases k₂) <;> (try fin_cases c₂) <;>
      simp [f, graphF1_def, windmillPlusK1Graph_def, SimpleGraph.join_adj_inr]⟩⟩

end CoalescenceAndX3

end Papers.arxiv_2406_17820

end
