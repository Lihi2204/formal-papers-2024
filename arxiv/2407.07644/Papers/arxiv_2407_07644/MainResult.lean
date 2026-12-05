module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Micha Christoph, Charlotte Knierim, Anders Martinsson, and Raphael Steiner, "Improved bounds for
zero-sum cycles in Z_p^d", arXiv:2407.07644, https://arxiv.org/abs/2407.07644v1 (published in
Journal of Combinatorial Theory, Series B, 2025, https://doi.org/10.1016/j.jctb.2025.03.001).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Additive.AdditiveBasis
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_07644.Defs

import PaperLib.Combinatorics.Matroid.Representable
import Papers.arxiv_2407_07644.IndependentMatching

/-!
# Zero-Sum Cycle Bounds in Prime-Field Vector Spaces `(Fin d → ZMod p)`

This module establishes the main zero-sum cycle bounds of Christoph, Knierim, Martinsson, and
Steiner (`arXiv:2407.07644`, Sections 1 and 3) for complete digraphs with arc labels in
`(Fin d → ZMod p)`. All declarations live in `namespace Papers.arxiv_2407_07644`:

1. **Ordered-triple `3`-uniform multi-hypergraph and triangle coboundaries**:
   `orderedTripleHypergraph V` equips a finite vertex set `V` with one active hyperedge
   `{x, y, z}` for each ordered triple `(x, y, z)` of pairwise distinct vertices (giving `6`
   hyperedges on each `3`-element vertex subset), labeled by the triangle coboundary
   `triangleCoboundary w (x, y, z) = w x y + w y z - w x z`.
2. **Main upper bound via matroidal independent matchings and additive bases**:
   `zeroSumCycleNum_zmod_pi_le` proves `zeroSumCycleNum (Fin d → ZMod p) ≤ 5 * d * f(p, d)` for
   every prime `p` and `1 ≤ d` (`f(p, d) = Additive.additiveBasisNum p d`), combining
   `exists_delete_pairwiseDisjoint_matchings_basis` over the linear matroid
   `Matroid.vectorMatroid (ZMod p) id Set.univ` with `Additive.isAdditiveBasis_of_basis_family` and
   triangle-shortcut cycles (`shortcutCycle`).
3. **Alon–Linial–Meshulam and binary consequences, lower bounds, and concrete witnesses**:
   deduces the explicit and asymptotic `O(p d log d)` upper bounds for general primes `p`
   (`zeroSumCycleNum_zmod_pi_le_alm_nat`, `zeroSumCycleNum_zmod_pi_le_alm_real`,
   `zeroSumCycleNum_zmod_pi_le_fifteen_mul_log`, `zeroSumCycleNum_zmod_pi_isBigO_atTop`,
   `zeroSumCycleNum_zmod_pi_isBigO_uniform`), the linear binary bound
   `zeroSumCycleNum (Fin d → ZMod 2) ≤ 5 * d` (`zeroSumCycleNum_zmod_two_pi_le`), the conditional
   linear transfer from `f(p, d) ≤ c * p` (`zeroSumCycleNum_zmod_pi_le_of_additiveBasisNum_le`),
   the general lower bound `(p - 1) * d < zeroSumCycleNum (Fin d → ZMod p)`
   (`mul_pred_lt_zeroSumCycleNum_zmod_pi`, witnessing multiplicative constant-`5` tightness for
   `p = 2`), and concrete evaluations on `Fin 2 → ZMod 2` and `Fin 2 → ZMod 3`.

## Main declarations

- `orderedTripleHypergraph`, `orderedTripleHypergraph_card_inc`,
  `orderedTripleHypergraph_card_edges_inc_eq_six`, `triangleCoboundary`
- `zeroSumCycleNum_zmod_pi_le`, `hasZeroSumCycle_zmod_pi_of_card_ge`
- `zeroSumCycleNum_zmod_pi_le_alm_nat`, `zeroSumCycleNum_zmod_pi_le_alm_real`,
  `zeroSumCycleNum_zmod_pi_le_fifteen_mul_log`, `zeroSumCycleNum_zmod_pi_isBigO_atTop`,
  `zeroSumCycleNum_zmod_pi_isBigO_uniform`
- `zeroSumCycleNum_zmod_two_pi_le`, `hasZeroSumCycle_zmod_two_pi_of_card_ge`,
  `zeroSumCycleNum_zmod_pi_le_of_additiveBasisNum_le`
- `exists_not_hasZeroSumCycle_zmod_pi`, `mul_pred_lt_zeroSumCycleNum_zmod_pi`,
  `lt_zeroSumCycleNum_zmod_two_pi`
- `zeroSumCycleNum_fin2_zmod2_bounds`, `zeroSumCycleNum_fin2_zmod3_bounds`

## Source correspondence

- `arXiv:2407.07644`, Section 1 (Introduction):
  - : `zeroSumCycleNum_zmod_pi_le`, `hasZeroSumCycle_zmod_pi_of_card_ge`.
  - Unlabelled first corollary (`n(Z_p^d) = O(p d log d)`): `zeroSumCycleNum_zmod_pi_le_alm_nat`,
    `zeroSumCycleNum_zmod_pi_le_alm_real`, `zeroSumCycleNum_zmod_pi_le_fifteen_mul_log`,
    `zeroSumCycleNum_zmod_pi_isBigO_atTop`, `zeroSumCycleNum_zmod_pi_isBigO_uniform`.
  - Unlabelled second corollary (`n(Z_2^d) ≤ 5 d`): `zeroSumCycleNum_zmod_two_pi_le`,
    `hasZeroSumCycle_zmod_two_pi_of_card_ge`.
  - Quantitative transfer and lower-bound remarks (`f(p, d) ≤ c p ⟹ n(Z_p^d) ≤ 5 c p d` and
    `n(Z_p^d) > (p - 1) d`): `zeroSumCycleNum_zmod_pi_le_of_additiveBasisNum_le`,
    `exists_not_hasZeroSumCycle_zmod_pi`, `mul_pred_lt_zeroSumCycleNum_zmod_pi`,
    `lt_zeroSumCycleNum_zmod_two_pi`.
- `arXiv:2407.07644`, Section 3 (Proof of ): `orderedTripleHypergraph`,
  `orderedTripleHypergraph_card_inc`, `orderedTripleHypergraph_card_edges_inc_eq_six`,
  `triangleCoboundary`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Asymptotics

namespace Papers.arxiv_2407_07644

open Digraph MultiHypergraph

/-! ### 1. Ordered-Triple `3`-Uniform Multi-Hypergraph and Triangle Coboundaries -/

section OrderedTripleHypergraph

/-- The `3`-uniform multi-hypergraph on a finite vertex type `V` whose active hyperedges are all
ordered triples `(x, y, z) : V × V × V` of pairwise distinct vertices, with incidence set
`{x, y, z}`. -/
noncomputable def orderedTripleHypergraph (V : Type*) [Fintype V] :
    MultiHypergraph V (V × V × V) where
  verts := Finset.univ
  edges := @Finset.filter (V × V × V) (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
    (Classical.decPred _) Finset.univ
  inc t := by
    classical
    exact if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 then {t.1, t.2.1, t.2.2} else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem t ht := by
    classical
    have hnot : ¬ (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) := fun h ↦
      ht ((@Finset.mem_filter (V × V × V) _ (Classical.decPred _) Finset.univ t).mpr
        ⟨Finset.mem_univ t, h⟩)
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)

/-- Definitional characterization of `orderedTripleHypergraph`. -/
lemma orderedTripleHypergraph_def (V : Type*) [Fintype V] [DecidableEq V] :
    (orderedTripleHypergraph V).verts = Finset.univ ∧
      (orderedTripleHypergraph V).edges =
        Finset.univ.filter (fun t : V × V × V ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧
      ∀ t : V × V × V, (orderedTripleHypergraph V).inc t =
        if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 then {t.1, t.2.1, t.2.2} else ∅ := by
  refine ⟨rfl, ?_, fun t ↦ ?_⟩
  · ext t
    change t ∈ @Finset.filter (V × V × V) _ (Classical.decPred _) Finset.univ ↔ _
    rw [@Finset.mem_filter (V × V × V) _ (Classical.decPred _), Finset.mem_filter]
  · ext v
    dsimp [orderedTripleHypergraph]
    by_cases ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 <;> simp [ht]

@[simp, grind =]
lemma orderedTripleHypergraph_verts (V : Type*) [Fintype V] :
    (orderedTripleHypergraph V).verts = Finset.univ := rfl

@[simp, grind =]
theorem mem_orderedTripleHypergraph_edges_iff {V : Type*} [Fintype V] {t : V × V × V} :
    t ∈ (orderedTripleHypergraph V).edges ↔ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  change t ∈ @Finset.filter (V × V × V) _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter (V × V × V) _ (Classical.decPred _)]
  simp

@[simp, grind =]
theorem mem_orderedTripleHypergraph_inc_iff {V : Type*} [Fintype V] {t : V × V × V} {v : V} :
    v ∈ (orderedTripleHypergraph V).inc t ↔
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
  classical
  dsimp [orderedTripleHypergraph]
  by_cases ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 <;> simp [ht]

/-- On any triple `t` of pairwise distinct vertices, `(orderedTripleHypergraph V).inc t` is
`{t.1, t.2.1, t.2.2}`. -/
theorem orderedTripleHypergraph_inc_eq {V : Type*} [Fintype V] [DecidableEq V] {t : V × V × V}
    (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :
    (orderedTripleHypergraph V).inc t = {t.1, t.2.1, t.2.2} := by
  ext v
  simp [ht]

/-- Every active hyperedge of `orderedTripleHypergraph V` has size `3`. -/
theorem orderedTripleHypergraph_card_inc {V : Type*} [Fintype V] {t : V × V × V}
    (ht : t ∈ (orderedTripleHypergraph V).edges) :
    #((orderedTripleHypergraph V).inc t) = 3 := by
  classical
  obtain ⟨h12, h23, h13⟩ := mem_orderedTripleHypergraph_edges_iff.mp ht
  rw [orderedTripleHypergraph_inc_eq ⟨h12, h23, h13⟩]
  exact Finset.card_eq_three.mpr ⟨t.1, t.2.1, t.2.2, h12, h13, h23, rfl⟩

/-- `orderedTripleHypergraph V` has nonempty hyperedges. -/
theorem orderedTripleHypergraph_hasNonemptyEdges (V : Type*) [Fintype V] :
    HasNonemptyEdges (orderedTripleHypergraph V) := fun _ ht ↦ by
  rw [← Finset.card_pos, orderedTripleHypergraph_card_inc ht]
  decide

/-- `orderedTripleHypergraph V` has maximum hyperedge size `3`. -/
theorem orderedTripleHypergraph_maxEdgeSize (V : Type*) [Fintype V] :
    MaxEdgeSize (orderedTripleHypergraph V) 3 := fun _ ht ↦
  (orderedTripleHypergraph_card_inc ht).le

/-- Every `3`-element subset `S` of `V` occurs as the incidence set of exactly `6` active
hyperedges in `orderedTripleHypergraph V`. -/
theorem orderedTripleHypergraph_card_edges_inc_eq_six {V : Type*} [Fintype V] {S : Finset V}
    (hS : #S = 3) :
    #(@Finset.filter (V × V × V) (fun t ↦ (orderedTripleHypergraph V).inc t = S)
      (Classical.decPred _) (orderedTripleHypergraph V).edges) = 6 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  let six : Finset (V × V × V) :=
    {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have hfilt_eq : @Finset.filter (V × V × V) (fun t ↦ (orderedTripleHypergraph V).inc t = {a, b, c})
      (Classical.decPred _) (orderedTripleHypergraph V).edges = six := by
    ext ⟨x, y, z⟩
    rw [@Finset.mem_filter (V × V × V) _ (Classical.decPred _),
      mem_orderedTripleHypergraph_edges_iff]
    constructor
    · rintro ⟨⟨hxy, hyz, hxz⟩, hinc⟩
      rw [orderedTripleHypergraph_inc_eq ⟨hxy, hyz, hxz⟩] at hinc
      have hx : x = a ∨ x = b ∨ x = c := by
        simpa using (Finset.ext_iff.mp hinc x).mp (by simp)
      have hy : y = a ∨ y = b ∨ y = c := by
        simpa using (Finset.ext_iff.mp hinc y).mp (by simp)
      have hz : z = a ∨ z = b ∨ z = c := by
        simpa using (Finset.ext_iff.mp hinc z).mp (by simp)
      simp only [six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · intro hmem
      simp only [six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨⟨hab, hbc, hac⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hab, hbc, hac⟩]
      · refine ⟨⟨hac, hbc.symm, hab⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hac, hbc.symm, hab⟩]; ext v; simp; tauto
      · refine ⟨⟨hab.symm, hac, hbc⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hab.symm, hac, hbc⟩]; ext v; simp; tauto
      · refine ⟨⟨hbc, hac.symm, hab.symm⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hbc, hac.symm, hab.symm⟩]; ext v; simp; tauto
      · refine ⟨⟨hac.symm, hab, hbc.symm⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hac.symm, hab, hbc.symm⟩]; ext v; simp; tauto
      · refine ⟨⟨hbc.symm, hab.symm, hac.symm⟩, ?_⟩
        rw [orderedTripleHypergraph_inc_eq ⟨hbc.symm, hab.symm, hac.symm⟩]; ext v; simp; tauto
  rw [hfilt_eq]
  simp [six, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-- The triangle coboundary labeling `γ w (x, y, z) = w x y + w y z - w x z` associated to an
abelian-group arc labeling `w : V → V → Γ`. -/
def triangleCoboundary {V Γ : Type*} [AddCommGroup Γ] (w : V → V → Γ) (t : V × V × V) : Γ :=
  w t.1 t.2.1 + w t.2.1 t.2.2 - w t.1 t.2.2

/-- Definitional unfolding of `triangleCoboundary`. -/
lemma triangleCoboundary_def {V Γ : Type*} [AddCommGroup Γ] (w : V → V → Γ) (t : V × V × V) :
    triangleCoboundary w t = w t.1 t.2.1 + w t.2.1 t.2.2 - w t.1 t.2.2 := rfl

@[simp, grind =]
lemma triangleCoboundary_apply {V Γ : Type*} [AddCommGroup Γ] (w : V → V → Γ) (x y z : V) :
    triangleCoboundary w (x, y, z) = w x y + w y z - w x z := rfl

/-- Summing `triangleCoboundary w` on `(x, y, z)` and `(x, z, y)` cancels `x` and recovers the
`2`-cycle weight `w y z + w z y`. -/
theorem triangleCoboundary_add_swap {V Γ : Type*} [AddCommGroup Γ] (w : V → V → Γ) (x y z : V) :
    triangleCoboundary w (x, y, z) + triangleCoboundary w (x, z, y) = w y z + w z y := by
  simp only [triangleCoboundary_apply]
  abel

end OrderedTripleHypergraph

/-! ### 2. Main Zero-Sum Cycle Upper Bound in `(Fin d → ZMod p)` -/

section MainTheorem

private lemma vectorMatroid_id_univ_closure {p d : ℕ} [Fact p.Prime]
    (X : Set (Fin d → ZMod p)) :
    (Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p))
      Set.univ).closure X = (Submodule.span (ZMod p) X : Set (Fin d → ZMod p)) := by
  ext v
  simp

private lemma vectorMatroid_id_univ_rank {p d : ℕ} [Fact p.Prime] :
    (Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p))
      Set.univ).rank = d := by
  rw [Matroid.vectorMatroid_rank_eq_finrank (ZMod p) id Set.univ]
  have htop : Submodule.span (ZMod p)
      ((id : (Fin d → ZMod p) → (Fin d → ZMod p)) '' Set.univ) = ⊤ := by
    rw [Set.image_id, Submodule.span_univ]
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma exists_equiv_and_basis_of_isBasis {E : Type*} {p d : ℕ} [Fact p.Prime]
    {γ : E → (Fin d → ZMod p)} {S : Finset E}
    {W : Submodule (ZMod p) (Fin d → ZMod p)}
    (hinj : (S : Set E).InjOn γ)
    (hbasis : (Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p))
      Set.univ).IsBasis (γ '' (S : Set E)) (W : Set (Fin d → ZMod p))) :
    ∃ (e : Fin (Module.finrank (ZMod p) W) ≃ S)
      (B : Module.Basis (Fin (Module.finrank (ZMod p) W)) (ZMod p) W),
      ∀ j : Fin (Module.finrank (ZMod p) W), (B j : Fin d → ZMod p) = γ (e j).1 := by
  classical
  let ℳ := Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p)) Set.univ
  have hcl : ℳ.closure (γ '' (S : Set E)) = ℳ.closure (W : Set (Fin d → ZMod p)) :=
    hbasis.closure_eq_closure
  rw [vectorMatroid_id_univ_closure, vectorMatroid_id_univ_closure, Submodule.span_eq] at hcl
  have hspan_W : Submodule.span (ZMod p) (γ '' (S : Set E)) = W :=
    SetLike.coe_injective hcl
  have hmemW : ∀ x : S, γ x.1 ∈ W := fun x ↦ by
    rw [← hspan_W]
    exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
  let f : S → W := fun x ↦ ⟨γ x.1, hmemW x⟩
  have hli_img : LinearIndependent (ZMod p) (fun y : γ '' (S : Set E) ↦ (y : Fin d → ZMod p)) :=
    (Matroid.vectorMatroid_indep_iff.mp hbasis.indep).2
  let g : S → γ '' (S : Set E) := fun x ↦ ⟨γ x.1, ⟨x.1, x.2, rfl⟩⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
    Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val h))
  have hli_S : LinearIndependent (ZMod p) (W.subtype ∘ f) := by
    have hcomp : W.subtype ∘ f = (fun y : γ '' (S : Set E) ↦ (y : Fin d → ZMod p)) ∘ g := rfl
    rw [hcomp]
    exact hli_img.comp g hg_inj
  have hli_f : LinearIndependent (ZMod p) f := LinearIndependent.of_comp W.subtype hli_S
  have htop_f : ⊤ ≤ Submodule.span (ZMod p) (Set.range f) := by
    intro ⟨u, hu⟩ _
    have hmap : Submodule.map W.subtype (Submodule.span (ZMod p) (Set.range f)) =
        Submodule.span (ZMod p) (γ '' (S : Set E)) := by
      rw [LinearMap.map_span, ← Set.image_univ, ← Set.image_comp]
      congr 1
      ext z
      simp [f]
    rw [hspan_W] at hmap
    have hu_mem : u ∈ Submodule.map W.subtype (Submodule.span (ZMod p) (Set.range f)) := by
      rw [hmap]; exact hu
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hu_mem
    have hw_eq : w = ⟨u, hu⟩ := Subtype.ext hweq
    exact hw_eq ▸ hw
  let bS : Module.Basis S (ZMod p) W := Module.Basis.mk hli_f htop_f
  have hcard : Fintype.card S = Module.finrank (ZMod p) W :=
    (Module.finrank_eq_card_basis bS).symm
  let e : Fin (Module.finrank (ZMod p) W) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, bS.reindex e.symm, fun j ↦ ?_⟩
  simp [bS, f]

private lemma nodup_flatMap_of_disjoint_triples {V : Type*} [Fintype V] {k : ℕ}
    (f : Fin k → V × V × V)
    (hedges : ∀ i : Fin k, f i ∈ (orderedTripleHypergraph V).edges)
    (hdisj : Pairwise fun i j ↦
      Disjoint ((orderedTripleHypergraph V).inc (f i)) ((orderedTripleHypergraph V).inc (f j))) :
    (((List.finRange k).map f).flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup := by
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · obtain ⟨h12, h23, h13⟩ := mem_orderedTripleHypergraph_edges_iff.mp (hedges i)
    simp [h12, h23, h13]
  · refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ ?_
    intro v hvi hvj
    have hvi' : v ∈ (orderedTripleHypergraph V).inc (f i) := by
      rw [mem_orderedTripleHypergraph_inc_iff]
      refine ⟨mem_orderedTripleHypergraph_edges_iff.mp (hedges i), ?_⟩
      simpa using hvi
    have hvj' : v ∈ (orderedTripleHypergraph V).inc (f j) := by
      rw [mem_orderedTripleHypergraph_inc_iff]
      refine ⟨mem_orderedTripleHypergraph_edges_iff.mp (hedges j), ?_⟩
      simpa using hvj
    exact Finset.disjoint_left.mp (hdisj hij) hvi' hvj'

private lemma second_coord_notMem_baseCycle {V : Type*} {L : List (V × V × V)}
    (hL : L ≠ []) (hnd : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup) :
    (L[0]'(List.length_pos_iff.mpr hL)).2.1 ∉ baseCycle L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons t₀ ts =>
    rcases t₀ with ⟨x₁, y₁, z₁⟩
    simp only [List.getElem_cons_zero, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons] at hnd ⊢
    obtain ⟨hx₁_not, hy₁_not, _⟩ := hnd
    rw [mem_baseCycle_iff]
    rintro ⟨t, ht, hvt⟩
    rcases List.mem_cons.mp ht with rfl | htts
    · rcases hvt with h1 | h2
      · exact hx₁_not (h1 ▸ List.mem_cons_self ..)
      · exact hy₁_not (h2 ▸ List.mem_cons_self ..)
    · apply hy₁_not
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨t, htts, ?_⟩
      rcases hvt with h1 | h2
      · simp [h1]
      · simp [h2]

private lemma list_sum_mem_submodule {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Submodule R M) {l : List M} (hl : ∀ x ∈ l, x ∈ W) : l.sum ∈ W := by
  induction l with
  | nil => exact W.zero_mem
  | cons hd tl ih =>
    rw [List.sum_cons]
    exact W.add_mem (hl hd (List.mem_cons_self ..))
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem hd hx))

private lemma exists_shortcutCycle_finRange {V Γ : Type*} [AddCommGroup Γ]
    (w : V → V → Γ) {n : ℕ} (hn : 0 < n) (f : Fin n → V × V × V)
    (hnd : (((List.finRange n).map f).flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup)
    (T : Finset (Fin n)) :
    ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
      cycleArcSum w C =
        cycleArcSum w (baseCycle ((List.finRange n).map f)) +
          ∑ r ∈ T, triangleCoboundary w (f r) := by
  classical
  set L : List (V × V × V) := (List.finRange n).map f with hL_def
  have hL_len : L.length = n := by simp [hL_def]
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (hL_len ▸ hn)
  let b : Fin L.length → Bool := fun k ↦ decide (Fin.cast hL_len k ∈ T)
  refine ⟨shortcutCycle L b, isDirectedCycle_shortcutCycle hL_ne hnd b, ?_⟩
  rw [cycleArcSum_shortcutCycle w hL_ne b]
  congr 1
  have hget : ∀ k : Fin L.length, L[k] = f (Fin.cast hL_len k) := fun k ↦ by
    rw [Fin.getElem_fin]
    dsimp only [L]
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  have hstep1 :
      (∑ k : Fin L.length,
        if b k then w (L[k]).1 (L[k]).2.1 + w (L[k]).2.1 (L[k]).2.2 - w (L[k]).1 (L[k]).2.2
        else 0) =
      ∑ k : Fin L.length,
        if Fin.cast hL_len k ∈ T then triangleCoboundary w (f (Fin.cast hL_len k)) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [b, decide_eq_true_eq, hget k, triangleCoboundary_def]
  have hstep2 :
      (∑ k : Fin L.length,
        if Fin.cast hL_len k ∈ T then triangleCoboundary w (f (Fin.cast hL_len k)) else 0) =
      ∑ r : Fin n, if r ∈ T then triangleCoboundary w (f r) else 0 :=
    Equiv.sum_comp (finCongr hL_len) (fun r ↦ if r ∈ T then triangleCoboundary w (f r) else 0)
  rw [hstep1, hstep2, ← Finset.sum_filter, Finset.filter_univ_mem]

private lemma hasZeroSumCycle_of_nontrivial_span {V : Type*} [Fintype V] {p d m : ℕ}
    [Fact p.Prime] (hm : 1 ≤ m) (w : V → V → (Fin d → ZMod p)) (U : Finset V)
    (M : Fin m → Finset (V × V × V))
    (hM_match : ∀ i : Fin m,
      IsIndepMatching (deleteVerts (orderedTripleHypergraph V) U)
        (Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p)) Set.univ)
        (triangleCoboundary w) (M i))
    (hM_disj : Pairwise fun i j ↦
      Disjoint (coveredVerts (orderedTripleHypergraph V) (M i))
        (coveredVerts (orderedTripleHypergraph V) (M j)))
    (W : Submodule (ZMod p) (Fin d → ZMod p))
    (hW_span : Submodule.span (ZMod p)
      (triangleCoboundary w '' ((deleteVerts (orderedTripleHypergraph V) U).edges : Set _)) ≤ W)
    (hM_basis : ∀ i : Fin m,
      (Matroid.vectorMatroid (ZMod p) (id : (Fin d → ZMod p) → (Fin d → ZMod p)) Set.univ).IsBasis
        (triangleCoboundary w '' (M i : Set _)) (W : Set (Fin d → ZMod p)))
    (hW_ne : W ≠ ⊥)
    (hm_ge : Additive.additiveBasisNum p (Module.finrank (ZMod p) W) ≤ m) :
    HasZeroSumCycle (⊤ : Digraph V).loopless w := by
  classical
  let H := orderedTripleHypergraph V
  let γ : V × V × V → (Fin d → ZMod p) := triangleCoboundary w
  let d' : ℕ := Module.finrank (ZMod p) W
  have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  have hd'_pos : 1 ≤ d' := Module.finrank_pos
  have hbasis_ex : ∀ i : Fin m,
      ∃ (e : Fin d' ≃ M i) (B : Module.Basis (Fin d') (ZMod p) W),
        ∀ j : Fin d', (B j : Fin d → ZMod p) = γ (e j).1 := fun i ↦
    exists_equiv_and_basis_of_isBasis (hM_match i).2.2.1 (hM_basis i)
  choose eFam BFam hBFam_eq using hbasis_ex
  have haddBasis :
      Additive.IsAdditiveBasis
        (Finset.univ.val.bind fun i : Fin m ↦ Finset.univ.val.map (BFam i)) :=
    Additive.isAdditiveBasis_of_basis_family BFam hm_ge
  have hbind_eq :
      (Finset.univ.val.bind fun i : Fin m ↦ Finset.univ.val.map (BFam i)) =
        (Finset.univ : Finset (Fin m × Fin d')).val.map (fun q ↦ BFam q.1 q.2) := by
    have hprod : (Finset.univ : Finset (Fin m × Fin d')).val =
        Finset.univ.val.bind fun i : Fin m ↦ Finset.univ.val.map (Prod.mk i) := by
      rw [← Finset.univ_product_univ]; rfl
    rw [hprod, Multiset.map_bind]
    congr 1; ext i; rw [Multiset.map_map]; rfl
  rw [hbind_eq, Additive.isAdditiveBasis_univ_map_iff] at haddBasis
  let φ : Fin m × Fin d' → V × V × V := fun q ↦ (eFam q.1 q.2).1
  have hφ_del : ∀ q : Fin m × Fin d', φ q ∈ (deleteVerts H U).edges := fun q ↦
    (hM_match q.1).1 (eFam q.1 q.2).2
  have hφ_edges : ∀ q : Fin m × Fin d', φ q ∈ H.edges := fun q ↦
    (mem_deleteVerts_edges_iff.mp (hφ_del q)).1
  have hφ_disj : ∀ {q₁ q₂ : Fin m × Fin d'}, q₁ ≠ q₂ →
      Disjoint (H.inc (φ q₁)) (H.inc (φ q₂)) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (Prod.mk i₁) h)
      have he_ne : φ (i₁, j₁) ≠ φ (i₁, j₂) := fun h ↦
        hj ((eFam i₁).injective (Subtype.ext h))
      exact (hM_match i₁).of_deleteVerts.2.1 (eFam i₁ j₁).2 (eFam i₁ j₂).2 he_ne
    · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      exact Finset.disjoint_left.mp (hM_disj hi)
        (mem_coveredVerts_iff.mpr ⟨φ (i₁, j₁), (eFam i₁ j₁).2, hv1⟩)
        (mem_coveredVerts_iff.mpr ⟨φ (i₂, j₂), (eFam i₂ j₂).2, hv2⟩)
  let eqv : Fin (m * d') ≃ Fin m × Fin d' := finProdFinEquiv.symm
  let f : Fin (m * d') → V × V × V := φ ∘ eqv
  set L : List (V × V × V) := (List.finRange (m * d')).map f with hL_def
  have hL_len : L.length = m * d' := by simp [hL_def]
  have hmd'_pos : 0 < m * d' := Nat.mul_pos hm hd'_pos
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (hL_len ▸ hmd'_pos)
  have hnd : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup :=
    nodup_flatMap_of_disjoint_triples f
      (fun k ↦ hφ_edges (eqv k))
      (fun _ _ hne ↦ hφ_disj (eqv.injective.ne hne))
  have hL_mem_del : ∀ t ∈ L, t ∈ (deleteVerts H U).edges := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    exact hφ_del (eqv k)
  let u : V := (L[0]'(List.length_pos_iff.mpr hL_ne)).2.1
  have hu_not_base : u ∉ baseCycle L := second_coord_notMem_baseCycle hL_ne hnd
  have ht₀_del : L[0]'(List.length_pos_iff.mpr hL_ne) ∈ (deleteVerts H U).edges :=
    hL_mem_del _ (List.getElem_mem _)
  have hu_notU : u ∉ U := by
    have ⟨ht₀_e, ht₀_d⟩ := mem_deleteVerts_edges_iff.mp ht₀_del
    exact Finset.disjoint_left.mp ht₀_d
      (mem_orderedTripleHypergraph_inc_iff.mpr
        ⟨mem_orderedTripleHypergraph_edges_iff.mp ht₀_e, Or.inr (Or.inl rfl)⟩)
  have hbase_notU : ∀ v ∈ baseCycle L, v ∉ U := by
    intro v hv
    obtain ⟨t, htL, hvt⟩ := mem_baseCycle_iff.mp hv
    have ⟨hte, htd⟩ := mem_deleteVerts_edges_iff.mp (hL_mem_del t htL)
    refine Finset.disjoint_left.mp htd (mem_orderedTripleHypergraph_inc_iff.mpr
      ⟨mem_orderedTripleHypergraph_edges_iff.mp hte, ?_⟩)
    rcases hvt with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hbase_cyc : (⊤ : Digraph V).loopless.IsDirectedCycle (baseCycle L) := by
    rw [← shortcutCycle_false]
    exact isDirectedCycle_shortcutCycle hL_ne hnd (fun _ ↦ false)
  let a : Fin d → ZMod p := cycleArcSum w (baseCycle L)
  have ha_mem : a ∈ W := by
    have htel : a = ((cycleArcs (baseCycle L)).map fun q ↦ γ (u, q.1, q.2)).sum :=
      cycleArcSum_eq_sum_triangle_diff w u (baseCycle L)
    rw [htel]
    refine list_sum_mem_submodule W fun x hx ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have ⟨hq1, hq2⟩ := mem_cycleArcs_mem hq
    have hq_ne : q.1 ≠ q.2 :=
      isDirectedCycle_ne_of_mem_cycleArcs (isLoopless_loopless ⊤) hbase_cyc hq
    have hu_q1 : u ≠ q.1 := fun h ↦ hu_not_base (h ▸ hq1)
    have hu_q2 : u ≠ q.2 := fun h ↦ hu_not_base (h ▸ hq2)
    have hedge : (u, q.1, q.2) ∈ (deleteVerts H U).edges := by
      rw [mem_deleteVerts_edges_iff]
      refine ⟨mem_orderedTripleHypergraph_edges_iff.mpr ⟨hu_q1, hq_ne, hu_q2⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv
      rw [mem_orderedTripleHypergraph_inc_iff] at hv
      rcases hv.2 with rfl | rfl | rfl
      · exact hu_notU
      · exact hbase_notU q.1 hq1
      · exact hbase_notU q.2 hq2
    exact hW_span (Submodule.subset_span ⟨(u, q.1, q.2), hedge, rfl⟩)
  obtain ⟨s, hs⟩ := haddBasis ⟨-a, W.neg_mem ha_mem⟩
  have hs_val : ∑ q ∈ s, (BFam q.1 q.2 : Fin d → ZMod p) = -a := by
    have := congrArg Subtype.val hs
    simpa using this
  let T : Finset (Fin (m * d')) := s.map eqv.symm.toEmbedding
  obtain ⟨C, hC_cyc, hC_sum⟩ := exists_shortcutCycle_finRange w hmd'_pos f hnd T
  refine ⟨C, hC_cyc, ?_⟩
  have hT_sum : ∑ r ∈ T, triangleCoboundary w (f r) = -a := by
    rw [Finset.sum_map]
    calc ∑ q ∈ s, triangleCoboundary w (f (eqv.symm q))
        = ∑ q ∈ s, (BFam q.1 q.2 : Fin d → ZMod p) :=
          Finset.sum_congr rfl fun q _ ↦ by
            change γ (φ (eqv (eqv.symm q))) = _
            rw [eqv.apply_symm_apply, ← hBFam_eq]
      _ = -a := hs_val
  rw [hC_sum, ← hL_def, hT_sum]
  exact add_neg_cancel a

/-- For every prime `p` and every positive integer `d`, the zero-sum cycle Ramsey number of
`Fin d → ZMod p` satisfies `zeroSumCycleNum (Fin d → ZMod p) ≤ 5 * d * f(p, d)`, where
`f(p, d) = Additive.additiveBasisNum p d`. -/
theorem zeroSumCycleNum_zmod_pi_le {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    zeroSumCycleNum (Fin d → ZMod p) ≤ 5 * d * Additive.additiveBasisNum p d := by
  classical
  set m : ℕ := Additive.additiveBasisNum p d
  have hm : 1 ≤ m := Additive.additiveBasisNum_pos d
  set N : ℕ := 5 * d * m
  have hdm : 1 ≤ d * m := Nat.mul_pos hd hm
  have hN5 : 5 ≤ N := by
    calc 5 = 5 * 1 := (mul_one 5).symm
      _ ≤ 5 * (d * m) := Nat.mul_le_mul_left 5 hdm
      _ = 5 * d * m := (mul_assoc 5 d m).symm
  refine zeroSumCycleNum_le (by omega : 0 < N) fun w ↦ ?_
  let H := orderedTripleHypergraph (Fin N)
  let ℳ := Matroid.vectorMatroid (ZMod p)
    (id : (Fin d → ZMod p) → (Fin d → ZMod p)) Set.univ
  let γ : Fin N × Fin N × Fin N → (Fin d → ZMod p) := triangleCoboundary w
  have hH_ne : HasNonemptyEdges H := orderedTripleHypergraph_hasNonemptyEdges (Fin N)
  have hH_3 : MaxEdgeSize H 3 := orderedTripleHypergraph_maxEdgeSize (Fin N)
  have hrank : ℳ.rank = d := vectorMatroid_id_univ_rank
  have hγ : ∀ e ∈ H.edges, γ e ∈ ℳ.E := fun _ _ ↦ Set.mem_univ _
  obtain ⟨U, M, -, hUcard, hM_match, hM_disj, hM_basis⟩ :=
    exists_delete_pairwiseDisjoint_matchings_basis hH_ne hH_3 hd hrank hγ hm
  have hU_bound : #U ≤ N - 5 := by
    have hcalc : (2 * 3 - 1) * (d * m - 1) = N - 5 := by
      have : 5 * d * m = 5 * (d * m) := mul_assoc 5 d m
      omega
    exact hUcard.trans_eq hcalc
  have hrem_card : 5 ≤ #(Finset.univ \ U) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  let W : Submodule (ZMod p) (Fin d → ZMod p) :=
    Submodule.span (ZMod p) (γ '' ((deleteVerts H U).edges : Set _))
  have hcl_eq : ℳ.closure (γ '' ((deleteVerts H U).edges : Set _)) =
      (W : Set (Fin d → ZMod p)) := vectorMatroid_id_univ_closure _
  by_cases hW_bot : W = ⊥
  · obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.le_card_iff_exists_subset_card.mp (show 3 ≤ #(Finset.univ \ U) by omega)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hxU : x ∉ U := (Finset.mem_sdiff.mp (hTsub (by simp))).2
    have hyU : y ∉ U := (Finset.mem_sdiff.mp (hTsub (by simp))).2
    have hzU : z ∉ U := (Finset.mem_sdiff.mp (hTsub (by simp))).2
    have hmem_del : ∀ {a b c : Fin N},
        a ≠ b → b ≠ c → a ≠ c → a ∉ U → b ∉ U → c ∉ U →
        (a, b, c) ∈ (deleteVerts H U).edges := fun hab hbc hac haU hbU hcU ↦ by
      rw [mem_deleteVerts_edges_iff]
      refine ⟨mem_orderedTripleHypergraph_edges_iff.mpr ⟨hab, hbc, hac⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv
      rw [mem_orderedTripleHypergraph_inc_iff] at hv
      rcases hv.2 with rfl | rfl | rfl <;> assumption
    have he₁ : (x, y, z) ∈ (deleteVerts H U).edges := hmem_del hxy hyz hxz hxU hyU hzU
    have he₂ : (x, z, y) ∈ (deleteVerts H U).edges := hmem_del hxz hyz.symm hxy hxU hzU hyU
    have hγ₁ : γ (x, y, z) = 0 := by
      have hm₁ : γ (x, y, z) ∈ W := Submodule.subset_span ⟨(x, y, z), he₁, rfl⟩
      rwa [hW_bot, Submodule.mem_bot] at hm₁
    have hγ₂ : γ (x, z, y) = 0 := by
      have hm₂ : γ (x, z, y) ∈ W := Submodule.subset_span ⟨(x, z, y), he₂, rfl⟩
      rwa [hW_bot, Submodule.mem_bot] at hm₂
    have hpair0 : w y z + w z y = 0 := by
      rw [← triangleCoboundary_add_swap w x y z]
      change γ (x, y, z) + γ (x, z, y) = 0
      rw [hγ₁, hγ₂, add_zero]
    exact ⟨[y, z], (isZeroSumCycle_loopless_top_pair hyz).mpr hpair0⟩
  · have hd'_le : Module.finrank (ZMod p) W ≤ d :=
      (Submodule.finrank_le W).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
    exact hasZeroSumCycle_of_nontrivial_span hm w U M hM_match hM_disj W le_rfl
      (fun i ↦ hcl_eq ▸ hM_basis i) hW_bot (Additive.additiveBasisNum_mono hd'_le)

/-- Every `(Fin d → ZMod p)`-arc-labeled loopless complete digraph on a finite vertex type `V` with
`1 ≤ d` and `5 * d * Additive.additiveBasisNum p d ≤ Fintype.card V` contains a zero-sum directed
cycle. -/
theorem hasZeroSumCycle_zmod_pi_of_card_ge {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {V : Type*} [Fintype V] (hV : 5 * d * Additive.additiveBasisNum p d ≤ Fintype.card V)
    (w : V → V → (Fin d → ZMod p)) :
    HasZeroSumCycle (⊤ : Digraph V).loopless w :=
  hasZeroSumCycle_of_card_ge ((zeroSumCycleNum_zmod_pi_le hd).trans hV) w

end MainTheorem

/-! ### 3. Alon–Linial–Meshulam Corollaries, Binary Bound, and Quantitative Transfer -/

section Corollaries

/-- Natural-number upper bound combining `zeroSumCycleNum_zmod_pi_le` with the
Alon–Linial–Meshulam bound on `Additive.additiveBasisNum p d` (`1 ≤ d`). -/
theorem zeroSumCycleNum_zmod_pi_le_alm_nat {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    zeroSumCycleNum (Fin d → ZMod p) ≤
      5 * d * (Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1)) :=
  (zeroSumCycleNum_zmod_pi_le hd).trans
    (Nat.mul_le_mul_left (5 * d) (Additive.additiveBasisNum_le_alm_nat hd))

/-- Real-valued upper bound `zeroSumCycleNum (Fin d → ZMod p) ≤ 5 d ((p - 1) log d + (p - 1))`
for every prime `p` and `1 ≤ d`. -/
theorem zeroSumCycleNum_zmod_pi_le_alm_real {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    (zeroSumCycleNum (Fin d → ZMod p) : ℝ) ≤
      5 * (d : ℝ) * ((p - 1 : ℝ) * Real.log d + (p - 1 : ℝ)) := by
  calc (zeroSumCycleNum (Fin d → ZMod p) : ℝ)
      ≤ ((5 * d * Additive.additiveBasisNum p d : ℕ) : ℝ) := by
        exact_mod_cast zeroSumCycleNum_zmod_pi_le hd
    _ = 5 * (d : ℝ) * (Additive.additiveBasisNum p d : ℝ) := by push_cast; ring
    _ ≤ 5 * (d : ℝ) * ((p - 1 : ℝ) * Real.log d + (p - 1 : ℝ)) := by
        gcongr
        exact Additive.additiveBasisNum_le_alm_real hd

private lemma one_half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : (-(1 / 2 : ℝ)) + 1 < Real.exp (-(1 / 2 : ℝ)) :=
    Real.add_one_lt_exp (by norm_num)
  have hexp_pos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hmul : ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) < 1 := by
    calc ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2)
        < Real.exp (-(1 / 2 : ℝ)) * Real.exp ((1 : ℝ) / 2) := by
          have : (1 : ℝ) / 2 < Real.exp (-(1 / 2 : ℝ)) := by linarith
          exact mul_lt_mul_of_pos_right this hexp_pos
      _ = Real.exp (-(1 / 2 : ℝ) + (1 : ℝ) / 2) := (Real.exp_add _ _).symm
      _ = 1 := by norm_num
  have hexp_lt : Real.exp ((1 : ℝ) / 2) < 2 := by linarith
  calc (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log hexp_pos hexp_lt

/-- Explicit uniform `O(p d log d)` inequality: for every prime `p` and every integer `d ≥ 2`,
`zeroSumCycleNum (Fin d → ZMod p) ≤ 15 * p * d * Real.log d`. -/
theorem zeroSumCycleNum_zmod_pi_le_fifteen_mul_log {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    (zeroSumCycleNum (Fin d → ZMod p) : ℝ) ≤ 15 * (p : ℝ) * (d : ℝ) * Real.log d := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hlog2 : (1 : ℝ) / 2 < Real.log d :=
    one_half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log d := by linarith
  have halm := zeroSumCycleNum_zmod_pi_le_alm_real (p := p) (show 1 ≤ d by omega)
  have hinner : (p - 1 : ℝ) * Real.log d + (p - 1 : ℝ) ≤ 3 * (p : ℝ) * Real.log d := by
    have hpm1_nonneg : 0 ≤ (p - 1 : ℝ) := by linarith
    have hlog_pos : 0 ≤ Real.log d := by linarith
    nlinarith
  have hd_nonneg : 0 ≤ 5 * (d : ℝ) := by positivity
  calc (zeroSumCycleNum (Fin d → ZMod p) : ℝ)
      ≤ 5 * (d : ℝ) * ((p - 1 : ℝ) * Real.log d + (p - 1 : ℝ)) := halm
    _ ≤ 5 * (d : ℝ) * (3 * (p : ℝ) * Real.log d) :=
        mul_le_mul_of_nonneg_left hinner hd_nonneg
    _ = 15 * (p : ℝ) * (d : ℝ) * Real.log d := by ring

/-- Asymptotic `O(p d log d)` bound as `d → ∞` for any fixed prime `p`. -/
theorem zeroSumCycleNum_zmod_pi_isBigO_atTop (p : ℕ) [Fact p.Prime] :
    (fun d : ℕ ↦ (zeroSumCycleNum (Fin d → ZMod p) : ℝ)) =O[Filter.atTop]
      (fun d : ℕ ↦ (p : ℝ) * (d : ℝ) * Real.log d) := by
  refine Asymptotics.IsBigO.of_bound 15 (Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans
      (one_half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd)))
  have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hd_pos : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hrhs_nonneg : 0 ≤ (p : ℝ) * (d : ℝ) * Real.log d := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg, ← mul_assoc,
    ← mul_assoc]
  exact zeroSumCycleNum_zmod_pi_le_fifteen_mul_log hd

/-- Uniform two-parameter `O(p d log d)` bound across all primes `p ≥ 3` and dimensions `d ≥ 2`. -/
theorem zeroSumCycleNum_zmod_pi_isBigO_uniform :
    (fun q : ℕ × ℕ ↦ (zeroSumCycleNum (Fin q.2 → ZMod q.1) : ℝ))
      =O[Filter.principal {q : ℕ × ℕ | q.1.Prime ∧ 3 ≤ q.1 ∧ 2 ≤ q.2}]
      (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (q.2 : ℝ) * Real.log q.2) := by
  refine Asymptotics.IsBigO.of_bound 15 (Filter.mem_principal.mpr fun ⟨p, d⟩ ⟨hp, _, hd⟩ ↦ ?_)
  change ‖(zeroSumCycleNum (Fin d → ZMod p) : ℝ)‖ ≤ 15 * ‖(p : ℝ) * (d : ℝ) * Real.log d‖
  let _ : Fact p.Prime := ⟨hp⟩
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans
      (one_half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd)))
  have hrhs_nonneg : 0 ≤ (p : ℝ) * (d : ℝ) * Real.log d := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg, ← mul_assoc,
    ← mul_assoc]
  exact zeroSumCycleNum_zmod_pi_le_fifteen_mul_log hd

/-- Linear upper bound over `ZMod 2`: for every positive integer `d`,
`zeroSumCycleNum (Fin d → ZMod 2) ≤ 5 * d`. -/
theorem zeroSumCycleNum_zmod_two_pi_le {d : ℕ} (hd : 1 ≤ d) :
    zeroSumCycleNum (Fin d → ZMod 2) ≤ 5 * d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [Additive.additiveBasisNum_two] using zeroSumCycleNum_zmod_pi_le (p := 2) hd

/-- Every `(Fin d → ZMod 2)`-arc-labeled loopless complete digraph on a finite vertex type `V` with
`1 ≤ d` and `5 * d ≤ Fintype.card V` contains a zero-sum directed cycle. -/
theorem hasZeroSumCycle_zmod_two_pi_of_card_ge {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Fintype V]
    (hV : 5 * d ≤ Fintype.card V) (w : V → V → (Fin d → ZMod 2)) :
    HasZeroSumCycle (⊤ : Digraph V).loopless w :=
  hasZeroSumCycle_of_card_ge ((zeroSumCycleNum_zmod_two_pi_le hd).trans hV) w

/-- Quantitative transfer from `Additive.additiveBasisNum` to `zeroSumCycleNum`: whenever
`Additive.additiveBasisNum p d ≤ c * p` for a prime `p` and `1 ≤ d`, one has
`zeroSumCycleNum (Fin d → ZMod p) ≤ 5 * c * p * d`. -/
theorem zeroSumCycleNum_zmod_pi_le_of_additiveBasisNum_le {p d c : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hc : Additive.additiveBasisNum p d ≤ c * p) :
    zeroSumCycleNum (Fin d → ZMod p) ≤ 5 * c * p * d := by
  calc zeroSumCycleNum (Fin d → ZMod p)
      ≤ 5 * d * Additive.additiveBasisNum p d := zeroSumCycleNum_zmod_pi_le hd
    _ ≤ 5 * d * (c * p) := Nat.mul_le_mul_left (5 * d) hc
    _ = 5 * c * p * d := by ring

end Corollaries

/-! ### 4. Lower Bounds and Concrete Intended-Domain Witnesses -/

section LowerBoundAndWitnesses

private lemma cycleArcSum_eq_sum_fin {V Γ : Type*} [AddCommMonoid Γ] (w : V → V → Γ)
    {C : List V} (hC : 1 ≤ C.length) :
    cycleArcSum w C =
      ∑ i : Fin C.length,
        w (C[i.1]'i.2) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  cases C with
  | nil => simp at hC
  | cons v vs =>
    rw [cycleArcSum_cons]
    have hlen : ((v :: vs).zip (vs ++ [v])).length = (v :: vs).length := by simp
    have hmap : (((v :: vs).zip (vs ++ [v])).map fun q ↦ w q.1 q.2) =
        (List.finRange (v :: vs).length).map fun i ↦
          w ((v :: vs)[i.1]'i.2)
            ((v :: vs)[(i.1 + 1) % (v :: vs).length]'(Nat.mod_lt _ (by simp))) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_zip, List.getElem_finRange, Fin.val_cast]
      have hk_lt : k < vs.length + 1 := by simpa using hk2
      by_cases hlt : k + 1 < vs.length + 1
      · have hmod : (k + 1) % (vs.length + 1) = k + 1 := Nat.mod_eq_of_lt hlt
        have happ : (vs ++ [v])[k]'(by simp; omega) = (v :: vs)[k + 1]'(by simp; omega) := by
          rw [List.getElem_append_left (by omega), List.getElem_cons_succ]
        simp only [List.length_cons, hmod, happ]
      · have hk_eq : k = vs.length := by omega
        subst hk_eq
        have hmod : (vs.length + 1) % (vs.length + 1) = 0 := Nat.mod_self _
        have happ : (vs ++ [v])[vs.length]'(by simp) = v := by
          rw [List.getElem_append_right le_rfl]
          simp
        simp only [List.length_cons, hmod, happ, List.getElem_cons_zero]
    rw [hmap, ← Fin.sum_univ_def]

/-- Explicit construction of a zero-sum-cycle-free `(Fin d → ZMod p)`-arc-labeling on the loopless
complete digraph of order `(p - 1) * d` for every prime `p` and dimension `d`. -/
theorem exists_not_hasZeroSumCycle_zmod_pi (p d : ℕ) [Fact p.Prime] :
    ∃ w : Fin ((p - 1) * d) → Fin ((p - 1) * d) → (Fin d → ZMod p),
      ¬ HasZeroSumCycle (⊤ : Digraph (Fin ((p - 1) * d))).loopless w := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ _ ↦ 0, ?_⟩
    rintro ⟨C, hC, -⟩
    rw [isDirectedCycle_loopless_top_iff] at hC
    cases C with
    | nil => simp at hC
    | cons x _ => exact Fin.elim0 x
  · let N : ℕ := (p - 1) * d
    let coord (x : Fin N) : Fin d :=
      ⟨x.1 / (p - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by have hx := x.2; change x.1 < (p - 1) * d at hx; linarith)⟩
    let w : Fin N → Fin N → (Fin d → ZMod p) := fun x y ↦
      if y < x then Pi.single (coord x) 1 else 0
    refine ⟨w, ?_⟩
    rintro ⟨C, hC, hsum⟩
    obtain ⟨hlen, hnd⟩ := isDirectedCycle_loopless_top_iff.mp hC
    let ℓ : ℕ := C.length
    have hℓ2 : 2 ≤ ℓ := hlen
    let u (i : Fin ℓ) : Fin N := C[i.1]'i.2
    have hu_inj : Function.Injective u := fun i j hij ↦
      List.nodup_iff_injective_getElem.mp hnd hij
    let nxt (i : Fin ℓ) : Fin ℓ := ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
    have hnxt_ne : ∀ i : Fin ℓ, nxt i ≠ i := fun i heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp only [nxt] at hv
      by_cases hlt : i.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hi_eq : i.1 + 1 = ℓ := by have := i.2; omega
        rw [hi_eq, Nat.mod_self] at hv; omega
    have hne_univ : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ u hne_univ
    have hi₀_back : u (nxt i₀) < u i₀ :=
      lt_of_le_of_ne (hi₀_max (nxt i₀) (Finset.mem_univ _)) (hu_inj.ne (hnxt_ne i₀))
    let j₀ : Fin d := coord (u i₀)
    let S : Finset (Fin ℓ) :=
      Finset.univ.filter fun i ↦ u (nxt i) < u i ∧ coord (u i) = j₀
    have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_back, rfl⟩
    have hS_pos : 1 ≤ #S := Finset.card_pos.mpr ⟨i₀, hi₀_S⟩
    have hS_le : #S ≤ p - 1 := by
      let rem (i : Fin ℓ) : Fin (p - 1) := ⟨(u i).1 % (p - 1), Nat.mod_lt _ (by omega)⟩
      have hinj : Set.InjOn rem (S : Set (Fin ℓ)) := by
        intro i₁ hi₁ i₂ hi₂ hrem
        have hc₁ : (u i₁).1 / (p - 1) = j₀.1 :=
          congrArg Fin.val (Finset.mem_filter.mp hi₁).2.2
        have hc₂ : (u i₂).1 / (p - 1) = j₀.1 :=
          congrArg Fin.val (Finset.mem_filter.mp hi₂).2.2
        have hr : (u i₁).1 % (p - 1) = (u i₂).1 % (p - 1) := congrArg Fin.val hrem
        have hval_eq : (u i₁).1 = (u i₂).1 := by
          have hd1 := Nat.div_add_mod (u i₁).1 (p - 1)
          have hd2 := Nat.div_add_mod (u i₂).1 (p - 1)
          rw [hc₁, hr] at hd1
          rw [hc₂] at hd2
          omega
        exact hu_inj (Fin.ext hval_eq)
      calc #S ≤ #(Finset.univ : Finset (Fin (p - 1))) :=
            Finset.card_le_card_of_injOn rem (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = p - 1 := by simp
    have hj₀_sum : cycleArcSum w C j₀ = (#S : ZMod p) := by
      rw [cycleArcSum_eq_sum_fin w (by omega), Finset.sum_apply]
      have hterm : ∀ i : Fin ℓ,
          w (u i) (u (nxt i)) j₀ =
            if u (nxt i) < u i ∧ coord (u i) = j₀ then (1 : ZMod p) else 0 := fun i ↦ by
        dsimp only [w]
        by_cases hlt : u (nxt i) < u i
        · by_cases hc : coord (u i) = j₀
          · simp [hlt, hc]
          · simp [hlt, hc]
        · simp [hlt]
      have hcongr :
          (∑ i : Fin ℓ, w (C[i.1]'i.2) (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) j₀) =
            ∑ i : Fin ℓ, if u (nxt i) < u i ∧ coord (u i) = j₀ then (1 : ZMod p) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      rw [hcongr, ← Finset.sum_filter]
      change ∑ _i ∈ S, (1 : ZMod p) = (#S : ZMod p)
      simp
    have h0 : (#S : ZMod p) = 0 := by
      rw [← hj₀_sum, hsum]
      rfl
    have hdvd : p ∣ #S := (ZMod.natCast_eq_zero_iff #S p).mp h0
    have hle_p : p ≤ #S := Nat.le_of_dvd hS_pos hdvd
    omega

/-- General linear lower bound: for every prime `p` and dimension `d`,
`(p - 1) * d < zeroSumCycleNum (Fin d → ZMod p)`. -/
theorem mul_pred_lt_zeroSumCycleNum_zmod_pi (p d : ℕ) [Fact p.Prime] :
    (p - 1) * d < zeroSumCycleNum (Fin d → ZMod p) := by
  by_contra hle
  push Not at hle
  obtain ⟨w, hw⟩ := exists_not_hasZeroSumCycle_zmod_pi p d
  exact hw (hasZeroSumCycle_of_zeroSumCycleNum_le hle w)

/-- Linear lower bound over `ZMod 2`: `d < zeroSumCycleNum (Fin d → ZMod 2)` for every `d`,
showing that `zeroSumCycleNum_zmod_two_pi_le` is tight up to a multiplicative factor of at most
`5`. -/
theorem lt_zeroSumCycleNum_zmod_two_pi (d : ℕ) :
    d < zeroSumCycleNum (Fin d → ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using mul_pred_lt_zeroSumCycleNum_zmod_pi 2 d

/-- Concrete intended-domain bounds for `p = 2, d = 2`:
`2 < zeroSumCycleNum (Fin 2 → ZMod 2) ≤ 10`. -/
theorem zeroSumCycleNum_fin2_zmod2_bounds :
    2 < zeroSumCycleNum (Fin 2 → ZMod 2) ∧ zeroSumCycleNum (Fin 2 → ZMod 2) ≤ 10 :=
  ⟨lt_zeroSumCycleNum_zmod_two_pi 2,
    (zeroSumCycleNum_zmod_two_pi_le (by decide : 1 ≤ 2)).trans_eq (by decide)⟩

/-- Concrete intended-domain bounds for `p = 3, d = 2`:
`4 < zeroSumCycleNum (Fin 2 → ZMod 3) ≤ 30`. -/
theorem zeroSumCycleNum_fin2_zmod3_bounds :
    4 < zeroSumCycleNum (Fin 2 → ZMod 3) ∧ zeroSumCycleNum (Fin 2 → ZMod 3) ≤ 30 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by simpa using mul_pred_lt_zeroSumCycleNum_zmod_pi 3 2, ?_⟩
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt_exp1
      _ = 1 := Real.log_exp 1
  have hfloor_lt : Nat.floor (((3 : ℕ) - 1 : ℝ) * Real.log (2 : ℕ)) < 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith
  have halm := zeroSumCycleNum_zmod_pi_le_alm_nat (p := 3) (d := 2) (by decide : 1 ≤ 2)
  omega

end LowerBoundAndWitnesses

end Papers.arxiv_2407_07644
