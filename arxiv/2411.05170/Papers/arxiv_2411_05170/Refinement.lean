module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05170.RefinementBase
public import Mathlib.Geometry.Euclidean.Incenter.Basic

/-!
# Powell--Sabin Boundary Edges, Incenter Existence, and Symmetries

This module builds on `RefinementBase` (and re-exports `Triangulation` and `RefinementBase`) to
formalize Powell--Sabin boundary-edge characterization and dimension count (`ps_dim_identity`),
existence of Powell--Sabin refinements via triangle incenters (`incenterRefinement`), symmetrically
refined macro-triangles $T_{\mathrm{S}}$ (`IsSymmetricallyRefined`, `symTriangles`), and an
explicit mixed 2-triangle refinement witness under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Boundary edges & dimension count**: `PowellSabinRefinement.psBoundaryEdges`,
  `PowellSabinRefinement.mem_psBoundaryEdges_iff`, `PowellSabinRefinement.card_psBoundaryEdges`,
  `PowellSabinRefinement.ps_dim_identity`.
- **Existence via incenters**: `incenter_mem_openSimplex`, `exists_incenter_edge_inter`,
  `incenterEdgeSplit`, `incenterRefinement`, `nonempty_powellSabinRefinement`.
- **Symmetric macro-triangles & mixed witness**: `PowellSabinRefinement.IsSymmetricallyRefined`,
  `PowellSabinRefinement.edgeSplitRatio_eq_of_isSymmetricallyRefined`,
  `PowellSabinRefinement.symTriangles` ($T_{\mathrm{S}}$), `mixedTriangulation`,
  `isConformalTriangulation_mixedTriangulation`, `mixedRefinement`,
  `zero_mem_symTriangles_mixedRefinement`, `one_notMem_symTriangles_mixedRefinement`.

## Source correspondence

- `ps3_symmetries.tex` (arXiv:2411.05170v1):
  - Section 2.1 (lines 120--128): existence of Powell--Sabin refinements via incenters
    (`incenterRefinement`, `nonempty_powellSabinRefinement`).
  - Section 2.3 (line 208): `ps_dim_identity` equating $3|V| + 4|E|$ with
    $3|V| + |T_{\mathrm{PS}}| + |E_{\mathrm{PS}}^b|$.
  - Section 4 (lines 485--491): symmetrically refined macro-triangles $T_{\mathrm{S}}$
    (`IsSymmetricallyRefined`, `symTriangles`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [hk, Finset.sum_singleton, add_assoc]

/-! ### 2b. Powell--Sabin Boundary Edges and Dimension Count -/

namespace PowellSabinRefinement

section BoundaryEdges

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- The boundary edges of the Powell--Sabin refinement `Δ.psTriangle`. -/
noncomputable def psBoundaryEdges : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  boundaryEdges Δ.psTriangle

/-- Definitional unfolding of `psBoundaryEdges`. -/
theorem psBoundaryEdges_def : Δ.psBoundaryEdges = boundaryEdges Δ.psTriangle := rfl

private lemma edge_psTriangle_cases {t : ι} {p : SubTriIdx}
    {e' : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he' : e' ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p))) :
    e' = s((F t).points p.1.1, Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2)) ∨
    e' = s(Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2), Δ.triSplit t) ∨
    e' = s(Δ.triSplit t, (F t).points p.1.1) := by
  simpa [SimplexSpline.mem_triEdgeSet_iff] using he'

private lemma notMem_psBoundaryEdges_of_two {e' : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {a b : ι × SubTriIdx} (hne : a ≠ b) (ha : e' ∈ SimplexSpline.triEdgeSet (Δ.psTriangle a))
    (hb : e' ∈ SimplexSpline.triEdgeSet (Δ.psTriangle b)) : e' ∉ Δ.psBoundaryEdges := by
  classical
  intro he'
  rw [psBoundaryEdges_def, mem_boundaryEdges_iff_card_attachedTriangles
    Δ.isConformalTriangulation_psTriangle ((SimplexSpline.mem_triEdges_iff _).mpr ⟨a, ha⟩)] at he'
  have hle : ({a, b} : Finset (ι × SubTriIdx)).card ≤ (attachedTriangles Δ.psTriangle e').card :=
    Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨mem_attachedTriangles_iff.mpr ha,
        Finset.singleton_subset_iff.mpr (mem_attachedTriangles_iff.mpr hb)⟩)
  rw [Finset.card_pair hne] at hle; omega

private lemma mem_triVertices_of_edge_endpoint {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ SimplexSpline.triEdges F) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ e) :
    v ∈ SimplexSpline.triVertices F := by
  obtain ⟨t, ht⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  induction e using Sym2.ind with
  | _ u w =>
    have hs := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
      exact (SimplexSpline.mem_triVertices_iff F).mpr ⟨t, by first | exact hs.1 | exact hs.2.1⟩

/-- Complete characterization of `Δ.psBoundaryEdges`. -/
theorem mem_psBoundaryEdges_iff {e' : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e' ∈ Δ.psBoundaryEdges ↔
      ∃ e ∈ boundaryEdges F, ∃ v ∈ e, e' = s(v, Δ.edgeSplit e) := by
  classical
  constructor
  · intro he'
    obtain ⟨⟨t, p⟩, htp⟩ :=
      (SimplexSpline.mem_triEdges_iff Δ.psTriangle).mp (boundaryEdges_subset_triEdges _ he')
    rcases edge_psTriangle_cases Δ htp with rfl | rfl | rfl
    · refine ⟨s((F t).points p.1.1, (F t).points p.1.2), ?_,
        (F t).points p.1.1, Sym2.mem_mk_left _ _, rfl⟩
      have he_tri : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdges F :=
        (SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩
      rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal he_tri]
      by_contra hne1
      have hpos : 1 ≤ (attachedTriangles F s((F t).points p.1.1, (F t).points p.1.2)).card :=
        Finset.card_pos.mpr ⟨t, mem_attachedTriangles_iff.mpr
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)⟩
      have hle := card_attachedTriangles_le_two Δ.conformal
        s((F t).points p.1.1, (F t).points p.1.2)
      obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp (by omega :
        (attachedTriangles F s((F t).points p.1.1, (F t).points p.1.2)).card = 2)
      have ha : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdgeSet (F a) :=
        mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_self _ _)
      have hb : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdgeSet (F b) :=
        mem_attachedTriangles_iff.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨pa, ⟨hpa1, hpa2⟩, _⟩ := existsUnique_subTriIdx_eq a ha
      obtain ⟨pb, ⟨hpb1, hpb2⟩, _⟩ := existsUnique_subTriIdx_eq b hb
      refine notMem_psBoundaryEdges_of_two Δ (a := (a, pa)) (b := (b, pb))
        (fun h ↦ hab (congrArg Prod.fst h)) ?_ ?_ he'
      · rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [hpa1, hpa2]
      · rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [hpb1, hpb2]
    · let p' : SubTriIdx := ⟨(p.1.2, p.1.1), p.2.symm⟩
      refine absurd he' (notMem_psBoundaryEdges_of_two Δ (a := (t, p)) (b := (t, p'))
        (fun h ↦ p.2 (congrArg (fun x : ι × SubTriIdx ↦ x.2.1.1) h)) ?_ ?_)
      · rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; rfl
      · rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [p', Sym2.eq_swap]
    · have aux : ∀ i : Fin 3, s(Δ.triSplit t, (F t).points i) ∉ Δ.psBoundaryEdges := fun i ↦ by
        let p₁ : SubTriIdx := ⟨(i, i + 1), by fin_cases i <;> decide⟩
        let p₂ : SubTriIdx := ⟨(i, i + 2), by fin_cases i <;> decide⟩
        refine notMem_psBoundaryEdges_of_two Δ (a := (t, p₁)) (b := (t, p₂)) (fun h ↦ by
          have h0 := congrArg (fun x : ι × SubTriIdx ↦ x.2.1.2) h
          fin_cases i <;> cases h0) ?_ ?_
        · rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; rfl
        · rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; rfl
      exact absurd he' (aux p.1.1)
  · rintro ⟨e, he, v, hve, rfl⟩
    have he_tri := boundaryEdges_subset_triEdges F he
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp
      ((mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal he_tri).mp he)
    have hte : e ∈ SimplexSpline.triEdgeSet (F t) :=
      mem_attachedTriangles_iff.mp (ht ▸ Finset.mem_singleton_self _)
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      obtain ⟨w, hvw⟩ : ∃ w, s(u₀, v₀) = s(v, w) := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [⟨v₀, rfl⟩, ⟨u₀, Sym2.eq_swap⟩]
      obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := existsUnique_subTriIdx_eq t (hvw ▸ hte)
      have hp_mem : s(v, Δ.edgeSplit s(u₀, v₀)) ∈
          SimplexSpline.triEdgeSet (Δ.psTriangle (t, p)) := by
        rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [hp1, hp2, hvw]
      rw [psBoundaryEdges_def, mem_boundaryEdges_iff_card_attachedTriangles
        Δ.isConformalTriangulation_psTriangle ((SimplexSpline.mem_triEdges_iff _).mpr ⟨_, hp_mem⟩)]
      refine Finset.card_eq_one.mpr ⟨(t, p), Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_attachedTriangles_iff.mpr hp_mem, fun ⟨t', p'⟩ htp' ↦ ?_⟩⟩
      rw [mem_attachedTriangles_iff] at htp'
      rcases edge_psTriangle_cases Δ htp' with h0 | h1' | h2'
      · have he'_tri : s((F t').points p'.1.1, (F t').points p'.1.2) ∈ SimplexSpline.triEdges F :=
          (SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t', SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') p'.2⟩
        rw [Sym2.eq_iff] at h0
        have heq_e : s(u₀, v₀) = s((F t').points p'.1.1, (F t').points p'.1.2) := by
          rcases h0 with ⟨_, hmb⟩ | ⟨_, hma⟩
          · exact Δ.edgeSplit_injOn_triEdges he_tri he'_tri hmb
          · exact absurd (hma ▸ SimplexSpline.point_mem_triVertices F t' p'.1.1)
              (Δ.edgeSplit_notMem_triVertices he_tri)
        have hv_eq : v = (F t').points p'.1.1 := by
          rcases h0 with ⟨hva, _⟩ | ⟨_, hma⟩
          · exact hva
          · exact absurd (hma ▸ SimplexSpline.point_mem_triVertices F t' p'.1.1)
              (Δ.edgeSplit_notMem_triVertices he_tri)
        have ht'_mem : t' ∈ attachedTriangles F s(u₀, v₀) := mem_attachedTriangles_iff.mpr
          (heq_e ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') p'.2)
        rw [ht, Finset.mem_singleton] at ht'_mem; subst ht'_mem
        have hp'2 : (F t').points p'.1.2 = w := by
          have heq2 := hvw.symm.trans heq_e; rw [← hv_eq, Sym2.eq_iff] at heq2
          rcases heq2 with ⟨_, h⟩ | ⟨h1'', _⟩
          · exact h.symm
          · exact absurd ((F t').independent.injective (hv_eq.symm.trans h1'')) p'.2
        exact congrArg (t', ·)
          ((existsUnique_subTriIdx_eq t' (hvw ▸ hte)).unique ⟨hp1, hp2⟩ ⟨hv_eq.symm, hp'2⟩).symm
      · rw [Sym2.eq_iff] at h1'
        rcases h1' with ⟨_, h⟩ | ⟨hvt, _⟩
        · exact absurd h.symm (Δ.triSplit_ne_edgeSplit he_tri)
        · exact absurd hvt (Δ.vertex_ne_triSplit
            (mem_triVertices_of_edge_endpoint he_tri hve) t')
      · rw [Sym2.eq_iff] at h2'
        rcases h2' with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd (h ▸ SimplexSpline.point_mem_triVertices F t' p'.1.1)
            (Δ.edgeSplit_notMem_triVertices he_tri)
        · exact absurd h.symm (Δ.triSplit_ne_edgeSplit he_tri)

/-- For `e ∈ triEdges F`, `s(v, Δ.edgeSplit e)` is a boundary edge iff `e ∈ boundaryEdges F`
and `v ∈ e`. -/
theorem mem_psBoundaryEdges_iff_of_mem_triEdges
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F)
    {v : EuclideanSpace ℝ (Fin 2)} :
    s(v, Δ.edgeSplit e) ∈ Δ.psBoundaryEdges ↔ e ∈ boundaryEdges F ∧ v ∈ e := by
  rw [mem_psBoundaryEdges_iff]
  refine ⟨fun ⟨e', he', v', hv', heq⟩ ↦ ?_, fun ⟨hb, hve⟩ ↦ ⟨e, hb, v, hve, rfl⟩⟩
  have he'_tri := boundaryEdges_subset_triEdges F he'
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, hm⟩ | ⟨_, hm⟩
  · exact ⟨Δ.edgeSplit_injOn_triEdges he he'_tri hm ▸ he',
      Δ.edgeSplit_injOn_triEdges he he'_tri hm ▸ hv'⟩
  · exact absurd (hm ▸ mem_triVertices_of_edge_endpoint he'_tri hv')
      (Δ.edgeSplit_notMem_triVertices he)

private noncomputable def psEdgePair (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  e.lift ⟨fun u v ↦ {s(u, Δ.edgeSplit s(u, v)), s(v, Δ.edgeSplit s(u, v))},
    fun u v ↦ by simp [Finset.pair_comm, Sym2.eq_swap]⟩

private lemma psEdgePair_mk (u v : EuclideanSpace ℝ (Fin 2)) :
    psEdgePair Δ s(u, v) = {s(u, Δ.edgeSplit s(u, v)), s(v, Δ.edgeSplit s(u, v))} := rfl

/-- Boundary-edge cardinality of a Powell--Sabin refinement: $|E_{\mathrm{PS}}^b| = 2 |E^b|$. -/
theorem card_psBoundaryEdges : Δ.psBoundaryEdges.card = 2 * (boundaryEdges F).card := by
  classical
  have hpart : Δ.psBoundaryEdges = (boundaryEdges F).biUnion (psEdgePair Δ) := by
    ext e'; simp only [Finset.mem_biUnion, mem_psBoundaryEdges_iff]
    constructor
    · rintro ⟨e, he, v, hv, rfl⟩; refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with
      | _ u w => rw [psEdgePair_mk, Finset.mem_insert, Finset.mem_singleton]
                 rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · rintro ⟨e, he, he'⟩
      induction e using Sym2.ind with
      | _ u w => rw [psEdgePair_mk, Finset.mem_insert, Finset.mem_singleton] at he'
                 rcases he' with rfl | rfl
                 exacts [⟨s(u, w), he, u, Sym2.mem_mk_left _ _, rfl⟩,
                   ⟨s(u, w), he, w, Sym2.mem_mk_right _ _, rfl⟩]
  have hdisj : (boundaryEdges F : Set (Sym2 (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (psEdgePair Δ) := by
    intro e₁ he₁ e₂ he₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro e' he'1 he'2
    have he₁' := boundaryEdges_subset_triEdges F he₁
    have he₂' := boundaryEdges_subset_triEdges F he₂
    induction e₁ using Sym2.ind with | _ u₁ v₁ => induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [psEdgePair_mk, Finset.mem_insert, Finset.mem_singleton] at he'1 he'2
      have chk : ∀ {a b}, b ∈ s(u₂, v₂) →
          s(a, Δ.edgeSplit s(u₁, v₁)) = s(b, Δ.edgeSplit s(u₂, v₂)) → False := fun hb heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hne (Δ.edgeSplit_injOn_triEdges he₁' he₂' hm)
        · exact Δ.edgeSplit_notMem_triVertices he₁'
            (hm ▸ mem_triVertices_of_edge_endpoint he₂' hb)
      rcases he'1 with rfl | rfl <;> rcases he'2 with h0 | h0 <;>
        exact chk (by first | exact Sym2.mem_mk_left _ _ | exact Sym2.mem_mk_right _ _) h0
  have hcard : ∀ e ∈ boundaryEdges F, (psEdgePair Δ e).card = 2 := fun e he ↦ by
    have he' := boundaryEdges_subset_triEdges F he
    obtain ⟨t, ht⟩ := (SimplexSpline.mem_triEdges_iff F).mp he'
    induction e using Sym2.ind with | _ u v =>
      rw [psEdgePair_mk, Finset.card_pair]; intro heq
      rcases Sym2.eq_iff.mp heq with ⟨huv', _⟩ | ⟨hm, _⟩
      · exact (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht).2.2.1 huv'
      · exact Δ.edgeSplit_notMem_triVertices he'
          (hm ▸ mem_triVertices_of_edge_endpoint he' (Sym2.mem_mk_left _ _))
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  ring

/-- Dimension count identity: $3|V| + 4|E| = 3|V| + |T_{\mathrm{PS}}| + |E_{\mathrm{PS}}^b|$. -/
theorem ps_dim_identity :
    3 * (SimplexSpline.triVertices F).card + 4 * (SimplexSpline.triEdges F).card =
      3 * (SimplexSpline.triVertices F).card + Fintype.card (ι × SubTriIdx) +
        Δ.psBoundaryEdges.card := by
  have h1 := three_mul_card_add_boundaryEdges_eq_two_mul_triEdges Δ.conformal
  have h2 := Δ.card_psBoundaryEdges
  have h3 : Fintype.card (ι × SubTriIdx) = 6 * Fintype.card ι := by
    rw [Fintype.card_prod, card_subTriIdx, mul_comm]
  omega

end BoundaryEdges

end PowellSabinRefinement

/-! ### 3. Existence via Triangle Incenters -/

section IncenterExistence

/-- The incenter of a planar triangle lies strictly inside its open simplex. -/
theorem incenter_mem_openSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.incenter ∈ T.openSimplex := by
  have hw1 : ∑ i : Fin 3, T.excenterWeights ∅ i = 1 :=
    T.excenterExists_empty.sum_excenterWeights_eq_one
  have hcomb : T.incenter = ∑ i : Fin 3, T.excenterWeights ∅ i • T.points i := by
    rw [Affine.Simplex.incenter_eq_affineCombination,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  rw [mem_openSimplex_iff_triBary, hcomb, triBary_sum_smul T hw1]
  exact T.excenterWeights_empty_pos

private lemma sbtw_mem_openSegment {a b p : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ a p b) :
    p ∈ openSegment ℝ a b := by
  obtain ⟨⟨t, ht, rfl⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ht, rfl⟩

/-- For any interior edge `s(u, v)` shared by distinct triangles `t₁ ≠ t₂` in a conformal planar
triangulation `F`, the open segment between their incenters intersects `openSegment ℝ u v`. -/
theorem exists_incenter_edge_inter {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (h₁ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₁))
    (h₂ : s(u, v) ∈ SimplexSpline.triEdgeSet (F t₂)) :
    ∃ m : EuclideanSpace ℝ (Fin 2),
      m ∈ openSegment ℝ (F t₁).incenter (F t₂).incenter ∧ m ∈ openSegment ℝ u v := by
  obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁⟩ := exists_perm_of_mem_triEdgeSet (F t₁) h₁
  obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂⟩ := exists_perm_of_mem_triEdgeSet (F t₂) h₂
  have hinter := closedSimplex_inter_eq_segment_of_mem_triEdgeSet hF hne h₁ h₂
  let p₁ : EuclideanSpace ℝ (Fin 2) := (F t₁).touchpoint ∅ k₁
  let p₂ : EuclideanSpace ℝ (Fin 2) := (F t₂).touchpoint ∅ k₂
  have hp₁ : p₁ ∈ openSegment ℝ u v :=
    hu₁ ▸ hv₁ ▸ sbtw_mem_openSegment ((F t₁).sbtw_touchpoint_empty hik₁ hij₁ hjk₁.symm)
  have hp₂ : p₂ ∈ openSegment ℝ u v :=
    hu₂ ▸ hv₂ ▸ sbtw_mem_openSegment ((F t₂).sbtw_touchpoint_empty hik₂ hij₂ hjk₂.symm)
  let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := triBaryMap (F t₁) k₁
  have hℓne : ℓ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ ↦ f ((F t₁).points k₁)) h
    simp [ℓ] at h0
  have hℓu : ℓ u = 0 := by simp [ℓ, ← hu₁, hik₁]
  have hℓv : ℓ v = 0 := by simp [ℓ, ← hv₁, hjk₁]
  have hneg : ℓ (F t₁).incenter * ℓ (F t₂).incenter < 0 :=
    affineMap_openSimplex_mul_neg_of_inter_eq_segment hinter h₁ h₂ hℓne hℓu hℓv
      (incenter_mem_openSimplex (F t₁)) (incenter_mem_openSimplex (F t₂))
  let a := ℓ (F t₁).incenter; let b := ℓ (F t₂).incenter
  have hab_ne : a - b ≠ 0 := fun h ↦ by
    have heq : ℓ (F t₁).incenter = ℓ (F t₂).incenter := sub_eq_zero.mp h
    rw [heq] at hneg; linarith [mul_self_nonneg b]
  let θ : ℝ := a / (a - b)
  have hθ0 : 0 < θ := by
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact div_pos ha (sub_pos.mpr (hb.trans ha))
    · exact div_pos_of_neg_of_neg ha (sub_neg.mpr (ha.trans hb))
  have hθ1 : θ < 1 := by
    have h1θ : 0 < -b / (a - b) := by
      rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_pos (neg_pos.mpr hb) (sub_pos.mpr (hb.trans ha))
      · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hb) (sub_neg.mpr (ha.trans hb))
    rw [show -b / (a - b) = 1 - θ by dsimp [θ]; field_simp [hab_ne]; ring] at h1θ
    linarith
  let m : EuclideanSpace ℝ (Fin 2) := (1 - θ) • (F t₁).incenter + θ • (F t₂).incenter
  refine ⟨m, ?_, ?_⟩
  · rw [openSegment_eq_image]; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  have hm_ell : ℓ m = 0 := by
    have hm_aff : m = Finset.univ.affineCombination ℝ
        ![(F t₁).incenter, (F t₂).incenter] ![1 - θ, θ] := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two])]
      simp [Fin.sum_univ_two, m]
    have hmap := congrArg ℓ hm_aff
    rw [Finset.map_affineCombination _ _ _ (by simp [Fin.sum_univ_two]),
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two])] at hmap
    simp only [Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hmap
    rw [hmap]; change (1 - a / (a - b)) * a + (a / (a - b)) * b = 0
    field_simp [hab_ne]; ring
  let bm := triBary (F t₁) m j₁
  have hsum_uv : triBary (F t₁) m i₁ + bm = 1 := by
    have h0 := sum_triBary (F t₁) m
    rw [sum_fin3_perm _ hij₁ hik₁ hjk₁] at h0
    have hk0 : triBary (F t₁) m k₁ = 0 := hm_ell
    linarith
  have hm_uv : m = (1 - bm) • u + bm • v := by
    have hsm := sum_triBary_smul (F t₁) m
    rw [sum_fin3_perm _ hij₁ hik₁ hjk₁, hu₁, hv₁,
      show triBary (F t₁) m k₁ = 0 from hm_ell, zero_smul, add_zero,
      show triBary (F t₁) m i₁ = 1 - bm by linarith] at hsm
    exact hsm.symm
  have hS_range₁ : affineSpan ℝ (Set.range ((F t₁).faceOpposite k₁).points) = line[ℝ, u, v] := by
    have hc : ({k₁}ᶜ : Set (Fin 3)) = {i₁, j₁} := by
      ext z; revert hij₁ hik₁ hjk₁; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases k₁ <;>
        fin_cases z <;> decide
    simp [Affine.Simplex.range_faceOpposite_points, hc, hu₁, hv₁]
  have hS_range₂ : affineSpan ℝ (Set.range ((F t₂).faceOpposite k₂).points) = line[ℝ, u, v] := by
    have hc : ({k₂}ᶜ : Set (Fin 3)) = {i₂, j₂} := by
      ext z; revert hij₂ hik₂ hjk₂; fin_cases i₂ <;> fin_cases j₂ <;> fin_cases k₂ <;>
        fin_cases z <;> decide
    simp [Affine.Simplex.range_faceOpposite_points, hc, hu₂, hv₂]
  have hperp : ∀ {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {k : Fin 3},
      affineSpan ℝ (Set.range (T.faceOpposite k).points) = line[ℝ, u, v] →
      inner ℝ (T.incenter - T.touchpoint ∅ k) (v - u) = 0 := fun {T k} hS ↦ by
    have ht := T.isTangentAt_insphere_touchpoint k
    have h1 := ht.inner_right_eq_zero_of_mem (hS ▸ left_mem_affineSpan_pair ℝ u v)
    have h2 := ht.inner_right_eq_zero_of_mem (hS ▸ right_mem_affineSpan_pair ℝ u v)
    simp only [vsub_eq_sub] at h1 h2
    have h1' : inner ℝ (T.touchpoint ∅ k - T.incenter) (u - T.touchpoint ∅ k) = 0 := h1
    have h2' : inner ℝ (T.touchpoint ∅ k - T.incenter) (v - T.touchpoint ∅ k) = 0 := h2
    have hd : inner ℝ (T.touchpoint ∅ k - T.incenter)
        ((v - T.touchpoint ∅ k) - (u - T.touchpoint ∅ k)) = 0 := by
      rw [inner_sub_right, h2', h1', sub_zero]
    rw [show v - u = (v - T.touchpoint ∅ k) - (u - T.touchpoint ∅ k) by abel,
      show T.incenter - T.touchpoint ∅ k = -(T.touchpoint ∅ k - T.incenter) by abel,
      inner_neg_left, hd, neg_zero]
  have hp₁_perp : inner ℝ ((F t₁).incenter - p₁) (v - u) = 0 := hperp hS_range₁
  have hp₂_perp : inner ℝ ((F t₂).incenter - p₂) (v - u) = 0 := hperp hS_range₂
  rw [openSegment_eq_image] at hp₁ hp₂ ⊢
  obtain ⟨a₁, ⟨ha₁0, ha₁1⟩, hp₁_eq⟩ := hp₁
  obtain ⟨a₂, ⟨ha₂0, ha₂1⟩, hp₂_eq⟩ := hp₂
  let aq := (1 - θ) * a₁ + θ * a₂
  let q := (1 - θ) • p₁ + θ • p₂
  have hq_eq : q = (1 - aq) • u + aq • v := by
    dsimp [q, aq]; rw [← hp₁_eq, ← hp₂_eq]; module
  have hdiff : m - q = (bm - aq) • (v - u) := by rw [hm_uv, hq_eq]; module
  have hnorm_pos : 0 < ‖v - u‖ ^ 2 := by
    have hne_uv := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₁) h₁).2.2.1
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_uv.symm))
  have hinner0 : inner ℝ (m - q) (v - u) = 0 := by
    have hm_sub : m - q = (1 - θ) • ((F t₁).incenter - p₁) + θ • ((F t₂).incenter - p₂) := by
      dsimp [m, q]; module
    rw [hm_sub, inner_add_left, inner_smul_left, inner_smul_left, hp₁_perp, hp₂_perp,
      mul_zero, mul_zero, add_zero]
  rw [hdiff, inner_smul_left, real_inner_self_eq_norm_sq] at hinner0
  have hbm_aq : bm = aq := sub_eq_zero.mp ((mul_eq_zero.mp hinner0).resolve_right hnorm_pos.ne')
  refine ⟨aq, ⟨by dsimp [aq]; nlinarith, by dsimp [aq]; nlinarith⟩, ?_⟩
  dsimp only; rw [← hbm_aq, ← hm_uv]

/-- Unoriented `Sym2` form of `exists_incenter_edge_inter`. -/
theorem exists_incenter_edge_inter_sym2 {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) {t₁ t₂ : ι} (hne : t₁ ≠ t₂)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h₁ : e ∈ SimplexSpline.triEdgeSet (F t₁))
    (h₂ : e ∈ SimplexSpline.triEdgeSet (F t₂)) :
    ∃ m : EuclideanSpace ℝ (Fin 2),
      m ∈ openSegment ℝ (F t₁).incenter (F t₂).incenter ∧
        ∀ u v, e = s(u, v) → m ∈ openSegment ℝ u v := by
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    obtain ⟨m, hm1, hm2⟩ := exists_incenter_edge_inter hF hne h₁ h₂
    refine ⟨m, hm1, fun u v heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm2
    · rwa [openSegment_symm]

/-- Edge split point choosing the intersection of `[incenter t₁, incenter t₂]` with `e` on interior
edges and the midpoint on boundary edges. -/
noncomputable def incenterEdgeSplit {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : SimplexSpline.IsConformalTriangulation F)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : ∃ t₁ t₂ : ι, t₁ ≠ t₂ ∧ e ∈ SimplexSpline.triEdgeSet (F t₁) ∧
      e ∈ SimplexSpline.triEdgeSet (F t₂) then
    Classical.choose (exists_incenter_edge_inter_sym2 hF h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2)
  else e.lift ⟨fun u v ↦ midpoint ℝ u v, fun u v ↦ midpoint_comm u v⟩

/-- Canonical Powell--Sabin refinement of any conformal planar triangulation `F`, built from the
triangle incenters and interior-edge intersections (with midpoints on boundary edges). -/
noncomputable def incenterRefinement {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : SimplexSpline.IsConformalTriangulation F) : PowellSabinRefinement F where
  conformal := hF
  triSplit t := (F t).incenter
  triSplit_mem_openSimplex t := incenter_mem_openSimplex (F t)
  edgeSplit := incenterEdgeSplit F hF
  edgeSplit_mem_openSegment {u v} _ := by
    classical
    dsimp [incenterEdgeSplit]
    split_ifs with h
    · exact (Classical.choose_spec (exists_incenter_edge_inter_sym2 hF h.choose_spec.choose_spec.1
        h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2)).2 u v rfl
    · exact midpoint_mem_openSegment u v
  edgeSplit_mem_openSegment_triSplit {t₁ t₂ e} hne ht₁ ht₂ := by
    classical
    have hex : ∃ a b : ι, a ≠ b ∧ e ∈ SimplexSpline.triEdgeSet (F a) ∧
        e ∈ SimplexSpline.triEdgeSet (F b) := ⟨t₁, t₂, hne, ht₁, ht₂⟩
    dsimp [incenterEdgeSplit]
    split_ifs with h'
    · set a := h'.choose; set b := h'.choose_spec.choose
      have hab_ne : a ≠ b := h'.choose_spec.choose_spec.1
      have ha : e ∈ SimplexSpline.triEdgeSet (F a) := h'.choose_spec.choose_spec.2.1
      have hb : e ∈ SimplexSpline.triEdgeSet (F b) := h'.choose_spec.choose_spec.2.2
      have hspec := (Classical.choose_spec
        (exists_incenter_edge_inter_sym2 hF hab_ne ha hb)).1
      have hle := card_attachedTriangles_le_two hF e
      have mem_pair : ∀ t : ι, e ∈ SimplexSpline.triEdgeSet (F t) → t = a ∨ t = b := fun t ht ↦ by
        by_contra hnot; push Not at hnot
        have hcard3 : ({a, b, t} : Finset ι).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun htb ↦ hnot.2 htb.symm
          · simp [hab_ne, hnot.1.symm]
        have hsub : ({a, b, t} : Finset ι) ⊆ attachedTriangles F e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            exact mem_attachedTriangles_iff.mpr (by first | exact ha | exact hb | exact ht)
        have := Finset.card_le_card hsub; omega
      rcases mem_pair t₁ ht₁ with rfl | rfl <;> rcases mem_pair t₂ ht₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hspec
      · rwa [openSegment_symm]
      · exact absurd rfl hne
    · exact absurd hex h'

/-- The triangle split points of `incenterRefinement F hF` are the macro-triangle incenters. -/
@[simp, grind =]
theorem incenterRefinement_triSplit {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : SimplexSpline.IsConformalTriangulation F) (t : ι) :
    (incenterRefinement F hF).triSplit t = (F t).incenter := rfl

/-- Every conformal planar triangulation admits a Powell--Sabin refinement. -/
theorem nonempty_powellSabinRefinement {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F) : Nonempty (PowellSabinRefinement F) :=
  ⟨incenterRefinement F hF⟩

end IncenterExistence

/-! ### 4. Symmetric Macro-Triangles and Mixed 2-Triangle Witness -/

namespace PowellSabinRefinement

section SymmetricTriangles

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- A macro-triangle `F t` is **symmetrically refined** ($t_{ijk} \in T_{\mathrm{S}}$) under
`Δ` if each triple `(v_k, v_{ijk}, v_{ij})` of vertex, interior split point, and opposite-edge
split point is collinear. -/
def IsSymmetricallyRefined (t : ι) : Prop :=
  ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
    Collinear ℝ ({(F t).points k, Δ.triSplit t,
      Δ.edgeSplit s((F t).points i, (F t).points j)} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsSymmetricallyRefined`. -/
theorem isSymmetricallyRefined_def (t : ι) :
    Δ.IsSymmetricallyRefined t ↔
      ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
        Collinear ℝ ({(F t).points k, Δ.triSplit t,
          Δ.edgeSplit s((F t).points i, (F t).points j)} :
            Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Characterization of `IsSymmetricallyRefined` via affine-span membership on the interior rays
`line[ℝ, (F t).points k, Δ.triSplit t]`. -/
theorem isSymmetricallyRefined_iff_mem_affineSpan (t : ι) :
    Δ.IsSymmetricallyRefined t ↔
      ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
        Δ.edgeSplit s((F t).points i, (F t).points j) ∈
          line[ℝ, (F t).points k, Δ.triSplit t] := by
  refine ⟨fun h {i j k} hij hik hjk ↦ ?_, fun h {i j k} hij hik hjk ↦ ?_⟩
  · have hcol := h hij hik hjk
    have hne : (F t).points k ≠ Δ.triSplit t :=
      Δ.vertex_ne_triSplit (SimplexSpline.point_mem_triVertices F t k) t
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  · rw [show ({(F t).points k, Δ.triSplit t,
        Δ.edgeSplit s((F t).points i, (F t).points j)} : Set (EuclideanSpace ℝ (Fin 2))) =
      {Δ.edgeSplit s((F t).points i, (F t).points j), (F t).points k, Δ.triSplit t} by
      ext; simp; tauto]
    exact collinear_insert_of_mem_affineSpan_pair (h hij hik hjk)

/-- Three-ray characterization of `IsSymmetricallyRefined` on the canonical cyclic vertex triples
`(0, 1, 2)`, `(1, 2, 0)`, and `(2, 0, 1)`. -/
theorem isSymmetricallyRefined_iff_three (t : ι) :
    Δ.IsSymmetricallyRefined t ↔
      Collinear ℝ ({(F t).points 2, Δ.triSplit t,
        Δ.edgeSplit s((F t).points 0, (F t).points 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Collinear ℝ ({(F t).points 1, Δ.triSplit t,
        Δ.edgeSplit s((F t).points 2, (F t).points 0)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Collinear ℝ ({(F t).points 0, Δ.triSplit t,
        Δ.edgeSplit s((F t).points 1, (F t).points 2)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨fun h ↦ ⟨h (by decide) (by decide) (by decide),
    h (by decide) (by decide) (by decide), h (by decide) (by decide) (by decide)⟩, ?_⟩
  rintro ⟨h01, h20, h12⟩ i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | exact h01 | exact h20 | exact h12 |
      (rw [Sym2.eq_swap]; first | exact h01 | exact h20 | exact h12)

/-- If `F t` is symmetrically refined, each edge-split ratio satisfies
$\lambda_{i,j} = \gamma_j / (\gamma_i + \gamma_j)$
for $\gamma = \Delta.\mathrm{triSplitBary}\ t$. -/
theorem edgeSplitRatio_eq_of_isSymmetricallyRefined {t : ι}
    (hsym : Δ.IsSymmetricallyRefined t) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    Δ.edgeSplitRatio ((F t).points i) ((F t).points j) =
      Δ.triSplitBary t j / (Δ.triSplitBary t i + Δ.triSplitBary t j) := by
  have hmem := (Δ.isSymmetricallyRefined_iff_mem_affineSpan t).mp hsym hij hik hjk
  have he : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
    (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩
  set lam := Δ.edgeSplitRatio ((F t).points i) ((F t).points j)
  set γ := Δ.triSplitBary t
  have hγsum_pos : 0 < γ i + γ j := add_pos (Δ.triSplitBary_pos t i) (Δ.triSplitBary_pos t j)
  let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ γ j * triBary (F t) x i - γ i * triBary (F t) x j
      linear := γ j • (triBaryMap (F t) i).linear - γ i • (triBaryMap (F t) j).linear
      map_vadd' := fun x v ↦ by
        have hiv := (triBaryMap (F t) i).map_vadd x v
        have hjv := (triBaryMap (F t) j).map_vadd x v
        simp only [triBaryMap_apply, vadd_eq_add] at hiv hjv
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, vadd_eq_add, hiv, hjv]
        ring }
  have hvk : ℓ ((F t).points k) = 0 := by
    change γ j * triBary (F t) ((F t).points k) i - γ i * triBary (F t) ((F t).points k) j = 0
    simp [hik.symm, hjk.symm]
  have hc : ℓ (Δ.triSplit t) = 0 := by
    change γ j * triBary (F t) (Δ.triSplit t) i - γ i * triBary (F t) (Δ.triSplit t) j = 0
    dsimp [γ, triSplitBary_def]; ring
  have hpre : line[ℝ, (F t).points k, Δ.triSplit t] ≤ (AffineSubspace.mk' (0 : ℝ) ⊥).comap ℓ := by
    rw [affineSpan_le]; rintro y (rfl | rfl) <;>
      simpa [SetLike.mem_coe, AffineSubspace.mem_comap] using by first | exact hvk | exact hc
  have h0 : ℓ (Δ.edgeSplit s((F t).points i, (F t).points j)) = 0 := by
    simpa [AffineSubspace.mem_comap] using hpre hmem
  have hm_eq : Δ.edgeSplit s((F t).points i, (F t).points j) =
      Finset.univ.affineCombination ℝ ![(F t).points i, (F t).points j] ![1 - lam, lam] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two])]
    simpa [Fin.sum_univ_two] using Δ.edgeSplit_eq_smul_add_smul he
  have hmap := congrArg ℓ hm_eq
  rw [Finset.map_affineCombination _ _ _ (by simp [Fin.sum_univ_two]),
    Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_two])] at hmap
  simp only [Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at hmap
  have hℓi : ℓ ((F t).points i) = γ j := by
    change γ j * triBary (F t) ((F t).points i) i - γ i * triBary (F t) ((F t).points i) j = γ j
    simp [hij]
  have hℓj : ℓ ((F t).points j) = -γ i := by
    change γ j * triBary (F t) ((F t).points j) i - γ i * triBary (F t) ((F t).points j) j = -γ i
    simp [hij.symm]
  rw [h0, hℓi, hℓj] at hmap
  rw [eq_div_iff hγsum_pos.ne']; linarith

/-- The finite subset $T_{\mathrm{S}} \subseteq T$ of symmetrically refined macro-triangles. -/
noncomputable def symTriangles : Finset ι := by
  classical exact Finset.univ.filter (fun t ↦ Δ.IsSymmetricallyRefined t)

/-- Membership characterization for `Δ.symTriangles`. -/
@[simp, grind =]
theorem mem_symTriangles_iff {t : ι} : t ∈ Δ.symTriangles ↔ Δ.IsSymmetricallyRefined t := by
  classical simp [symTriangles]

end SymmetricTriangles

end PowellSabinRefinement

section MixedWitness

/-- Explicit 2-triangle planar conformal triangulation: triangle `0` has vertices
`(0,0), (6,0), (0,6)` and triangle `1` has vertices `(0,0), (6,0), (3,-6)`, sharing the edge
`[(0,0), (6,0)]`. -/
noncomputable def mixedTriangulation : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![0, 6]]
      (SimplexSpline.linearIndependent_sub_zero_fin2 _ (by norm_num))
  | 1 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![3, -6]]
      (SimplexSpline.linearIndependent_sub_zero_fin2 _ (by norm_num))

/-- Point values of `mixedTriangulation 0`. -/
theorem mixedTriangulation_zero_points :
    (mixedTriangulation 0).points =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![0, 6]] := rfl

/-- Point values of `mixedTriangulation 1`. -/
theorem mixedTriangulation_one_points :
    (mixedTriangulation 1).points =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![3, -6]] := rfl

/-- `mixedTriangulation` is a conformal planar triangulation. -/
theorem isConformalTriangulation_mixedTriangulation :
    SimplexSpline.IsConformalTriangulation mixedTriangulation := by
  have he0 : s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0]) ∈
      SimplexSpline.triEdgeSet (mixedTriangulation 0) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [mixedTriangulation]
  have he1 : s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0]) ∈
      SimplexSpline.triEdgeSet (mixedTriangulation 1) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [mixedTriangulation]
  have hinter : (mixedTriangulation 0).closedSimplex ∩ (mixedTriangulation 1).closedSimplex =
      segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![6, 0]) := by
    refine Subset.antisymm (fun z ⟨hz0, hz1⟩ ↦ ?_)
      (Set.subset_inter
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he0).2.2.2
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.2)
    obtain ⟨α, hα0, hα1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz0
    obtain ⟨β, hβ0, _, hβz⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz1
    have hy := congrFun (congrArg WithLp.ofLp hβz) 1
    rw [Fin.sum_univ_three] at hα1; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hy
    simp only [mixedTriangulation, Affine.Simplex.ofLinearIndependentSubZero_points,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
    have hα2 : α 2 = 0 := by linarith [hα0 2, hβ0 2]
    rw [segment_eq_image]
    refine ⟨α 1, ⟨hα0 1, by linarith [hα0 0, hα0 1]⟩, ?_⟩
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, mixedTriangulation, hα2]
  intro t₁ t₂ hne; right; right
  fin_cases t₁ <;> fin_cases t₂
  exacts [absurd rfl hne, ⟨_, _, he0, he1, hinter⟩,
    ⟨_, _, he1, he0, (Set.inter_comm _ _).trans hinter⟩, absurd rfl hne]

/-- Explicit Powell--Sabin refinement on `mixedTriangulation` with triangle `0` symmetrically
refined (barycenter `(2, 2)` and edge midpoints) and triangle `1` asymmetrically refined
(`(4, -2)` with edge midpoints). -/
noncomputable def mixedRefinement : PowellSabinRefinement mixedTriangulation where
  conformal := isConformalTriangulation_mixedTriangulation
  triSplit := ![WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![4, -2]]
  triSplit_mem_openSimplex t := by
    rw [mem_openSimplex_iff_triBary]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · change ∀ m, 0 < triBary (mixedTriangulation 0) (WithLp.toLp 2 ![2, 2]) m
      have hw1 : ∑ m : Fin 3, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) m = 1 := by
        simp [Fin.sum_univ_three]; norm_num
      have hpt : ∑ m : Fin 3, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) m •
          (mixedTriangulation 0).points m = WithLp.toLp 2 ![2, 2] := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_three, mixedTriangulation] <;> norm_num
      rw [← hpt, triBary_sum_smul _ hw1]
      intro m; fin_cases m <;> norm_num
    · change ∀ m, 0 < triBary (mixedTriangulation 1) (WithLp.toLp 2 ![4, -2]) m
      have hw1 : ∑ m : Fin 3, (![1 / 6, 1 / 2, 1 / 3] : Fin 3 → ℝ) m = 1 := by
        simp [Fin.sum_univ_three]; norm_num
      have hpt : ∑ m : Fin 3, (![1 / 6, 1 / 2, 1 / 3] : Fin 3 → ℝ) m •
          (mixedTriangulation 1).points m = WithLp.toLp 2 ![4, -2] := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_three, mixedTriangulation] <;> norm_num
      rw [← hpt, triBary_sum_smul _ hw1]
      intro m; fin_cases m <;> norm_num
  edgeSplit e := e.lift ⟨fun u v ↦ midpoint ℝ u v, fun u v ↦ midpoint_comm u v⟩
  edgeSplit_mem_openSegment {u v} _ := midpoint_mem_openSegment u v
  edgeSplit_mem_openSegment_triSplit {t₁ t₂ e} hne ht₁ ht₂ := by
    have he_eq : e = s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0]) := by
      have he0 : s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0]) ∈
          SimplexSpline.triEdgeSet (mixedTriangulation 0) := by
        rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [mixedTriangulation]
      have he1 : s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0]) ∈
          SimplexSpline.triEdgeSet (mixedTriangulation 1) := by
        rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [mixedTriangulation]
      fin_cases t₁ <;> fin_cases t₂
      · exact absurd rfl hne
      · exact eq_of_mem_triEdgeSet_twice isConformalTriangulation_mixedTriangulation hne ht₁ ht₂
          he0 he1
      · exact eq_of_mem_triEdgeSet_twice isConformalTriangulation_mixedTriangulation hne ht₁ ht₂
          he1 he0
      · exact absurd rfl hne
    rw [he_eq]
    change midpoint ℝ (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![6, 0]) ∈
      _
    have hmid_pt :
        midpoint ℝ (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![6, 0]) =
        midpoint ℝ (WithLp.toLp 2 ![2, 2] : EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![4, -2]) := by
      ext i; fin_cases i <;> simp [midpoint_eq_smul_add]; norm_num
    rw [hmid_pt]
    fin_cases t₁ <;> fin_cases t₂
    · exact absurd rfl hne
    · exact midpoint_mem_openSegment _ _
    · rw [openSegment_symm]; exact midpoint_mem_openSegment _ _
    · exact absurd rfl hne

/-- In `mixedRefinement`, macro-triangle `0` is symmetrically refined (`0 ∈ symTriangles`). -/
theorem zero_mem_symTriangles_mixedRefinement : (0 : Fin 2) ∈ mixedRefinement.symTriangles := by
  rw [PowellSabinRefinement.mem_symTriangles_iff,
    PowellSabinRefinement.isSymmetricallyRefined_iff_three]
  have aux : ∀ a b c : EuclideanSpace ℝ (Fin 2),
      c = (-1 / 2 : ℝ) • a + (3 / 2 : ℝ) • b → Collinear ℝ ({a, b, c} : Set _) := by
    intro a b c hc
    have hc_mem : c ∈ line[ℝ, a, b] := by
      have haff : c = Finset.univ.affineCombination ℝ ![a, b] ![-1 / 2, 3 / 2] := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _
          (by simp [Fin.sum_univ_two]; norm_num)]
        simpa [Fin.sum_univ_two] using hc
      rw [haff]
      exact affineSpan_mono ℝ (by rintro _ ⟨r, rfl⟩; fin_cases r <;> simp)
        (affineCombination_mem_affineSpan (by simp [Fin.sum_univ_two]; norm_num) _)
    rw [show ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = {c, a, b} by ext; simp; tauto]
    exact collinear_insert_of_mem_affineSpan_pair hc_mem
  refine ⟨aux _ _ _ ?_, aux _ _ _ ?_, aux _ _ _ ?_⟩ <;>
    · ext i; fin_cases i <;>
        simp [mixedRefinement, mixedTriangulation, Sym2.lift_mk, midpoint_eq_smul_add] <;> norm_num

/-- In `mixedRefinement`, macro-triangle `1` is not symmetrically refined (`1 ∉ symTriangles`). -/
theorem one_notMem_symTriangles_mixedRefinement :
    (1 : Fin 2) ∉ mixedRefinement.symTriangles := by
  rw [PowellSabinRefinement.mem_symTriangles_iff]
  intro hsym
  have hcol := hsym (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨r₁, hr₁⟩ := hp ((mixedTriangulation 1).points 2) (by simp)
  obtain ⟨r₂, hr₂⟩ := hp (mixedRefinement.triSplit 1) (by simp)
  obtain ⟨r₃, hr₃⟩ := hp
    (mixedRefinement.edgeSplit s((mixedTriangulation 1).points 0, (mixedTriangulation 1).points 1))
    (by simp)
  have h1x := congrFun (congrArg WithLp.ofLp hr₁) 0
  have h1y := congrFun (congrArg WithLp.ofLp hr₁) 1
  have h2x := congrFun (congrArg WithLp.ofLp hr₂) 0
  have h2y := congrFun (congrArg WithLp.ofLp hr₂) 1
  have h3x := congrFun (congrArg WithLp.ofLp hr₃) 0
  have h3y := congrFun (congrArg WithLp.ofLp hr₃) 1
  simp only [mixedRefinement, mixedTriangulation, Sym2.lift_mk, midpoint_eq_smul_add,
    Affine.Simplex.ofLinearIndependentSubZero_points, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Fin.isValue] at h1x h1y h2x h2y h3x h3y
  norm_num at h3x h3y
  have hr13 : r₁ ≠ r₃ := fun heq ↦ by rw [heq] at h1y; linarith
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.mp (show (r₁ - r₃) * v 0 = 0 by linarith)).resolve_left (sub_ne_zero.mpr hr13)
  rw [hv0, mul_zero, zero_add] at h1x h2x
  linarith

end MixedWitness

end Papers.arxiv_2411_05170
