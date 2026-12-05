/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.DualWalkCriteria

import Mathlib.Tactic.FinCases

/-!
# Strong Re-Embeddings on the Projective Plane and Octahedral Torus Case

Formalizes Section 3.2 (strong re-embeddings on the projective plane, including the dual degree-3
$K_4$ remark and Lemma `lemma:K4strong`) and the octahedral $K_{2,2,2}$ case of Section 3.3
(Lemma `lemma:K222strong`) of Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean axioms:

1. **Intrinsic spherical target criterion (`IsStrongSphericalTarget`)**:
   transports edge-simplicity and the disjunction of adjacent vertices, same-sign revisit, and
   distinct corner sector faces across any isomorphism `(twistedSubgraph hM h3 T).coe ≃g K` to
   establish `(EmbeddingScheme.reembed M T).IsStrong`
   (`isStrong_reembed_of_isStrongSphericalTarget`), together with a general length-4 Petrie-orbit
   theorem for graphs whose connected components are cliques
   (`isStrongSphericalTarget_of_card_dart_and_cliqueComp`).
2. **Projective-plane strongness (`Section 3.2`)**:
   * `exists_isStrongProjective_of_dualGraph_degree_three` and
     `four_le_dualGraph_degree_of_not_isStrongProjective`: every degree-3 vertex of `dualGraph M`
     lies in a $K_4$ subgraph, so $K_4$-free duals of 3-connected cubic planar graphs have minimum
     degree at least `4`.
   * `isStrong_reembed_of_completeGraph_fin4` / `isStrong_reembed_of_isStrongProjective`
     (`\label{lemma:K4strong}`).
   * `reembed_isOnProjectivePlane_and_isStrong_iff_isStrongProjective`: complete characterization of
     strong projective-plane re-embeddings.
3. **Octahedral torus strongness (`Section 3.3`, Lemma `lemma:K222strong`)**:
   * `isStrongSphericalTarget_completeTripartiteGraph_222` and
     `isStrong_reembed_of_completeTripartiteGraph_222` (`\label{lemma:K222strong}`).

## Main declarations

* `Papers.«arxiv-2407.17972».IsStrongSphericalTarget`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_isStrongSphericalTarget`,
  `Papers.«arxiv-2407.17972».isStrongSphericalTarget_of_card_dart_and_cliqueComp`.
* `Papers.«arxiv-2407.17972».exists_isStrongProjective_of_dualGraph_degree_three`,
  `Papers.«arxiv-2407.17972».four_le_dualGraph_degree_of_not_isStrongProjective`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_completeGraph_fin4`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_isStrongProjective`,
  `Papers.«arxiv-2407.17972».reembed_isOnProjectivePlane_and_isStrong_iff_isStrongProjective`.
* `Papers.«arxiv-2407.17972».isStrongSphericalTarget_completeTripartiteGraph_222`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_completeTripartiteGraph_222`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: Section 3.2
  (`\label{lemma:K4strong}`, lines 371–412) and Section 3.3 (`\label{lemma:K222strong}`,
  lines 417–428).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Intrinsic Spherical Target Criterion and Length-4 Clique-Component Lemma -/

/-- Corner sector face of a signed dart `q = (d, κ)` in a rotation map `ρ`: `ρ.faceOf d` when
`κ = true`, and `ρ.faceOf d.symm` when `κ = false`. -/
@[expose] noncomputable def modelCornerFace {W : Type*} {K : SimpleGraph W} (ρ : RotationMap K)
    (q : K.Dart × Bool) : ρ.Face :=
  if q.2 then ρ.faceOf q.1 else ρ.faceOf q.1.symm

theorem modelCornerFace_def {W : Type*} {K : SimpleGraph W} (ρ : RotationMap K)
    (q : K.Dart × Bool) :
    modelCornerFace ρ q = if q.2 then ρ.faceOf q.1 else ρ.faceOf q.1.symm := rfl

/-- Intrinsic sufficient condition on a model graph `K` guaranteeing that every re-embedding with
`H_T ≃g K` is strong: for every spherical rotation map `ρ` on `K`, every facial walk of the
all-twisted scheme `EmbeddingScheme.reembed ρ Set.univ` is edge-simple and any two distinct steps
along it either visit adjacent distinct vertices, revisit the same vertex with the same sign along
distinct darts, or lie in distinct corner sector faces of `ρ`. -/
@[expose] def IsStrongSphericalTarget {W : Type*} (K : SimpleGraph W) : Prop :=
  ∀ ρ : RotationMap K, ρ.IsSpherical →
    ∀ r : K.Dart × Bool, (EmbeddingScheme.reembed ρ Set.univ).IsEdgeSimpleFace r ∧
      ∀ i₁ i₂ : Fin ((EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r), i₁ ≠ i₂ →
        let r₁ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₁.1
        let r₂ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₂.1
        (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
        (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
        modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂

theorem isStrongSphericalTarget_def {W : Type*} (K : SimpleGraph W) :
    IsStrongSphericalTarget K =
      (∀ ρ : RotationMap K, ρ.IsSpherical →
        ∀ r : K.Dart × Bool, (EmbeddingScheme.reembed ρ Set.univ).IsEdgeSimpleFace r ∧
          ∀ i₁ i₂ : Fin ((EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r), i₁ ≠ i₂ →
            let r₁ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₁.1
            let r₂ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₂.1
            (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
            (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
            modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂) := rfl

/-- `(ρ.mapIso e).rot⁻¹` commutes with `RotationMap.isoDartEquiv e`. -/
theorem mapIso_rot_inv_apply {W₁ W₂ : Type*} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂}
    (e : K₁ ≃g K₂) (ρ : RotationMap K₁) (d : K₁.Dart) :
    (ρ.mapIso e).rot⁻¹ (RotationMap.isoDartEquiv e d) =
      RotationMap.isoDartEquiv e (ρ.rot⁻¹ d) := by
  apply (ρ.mapIso e).rot.injective
  rw [show (ρ.mapIso e).rot ((ρ.mapIso e).rot⁻¹ (RotationMap.isoDartEquiv e d)) =
      RotationMap.isoDartEquiv e d from (ρ.mapIso e).rot.right_inv _]
  change RotationMap.isoDartEquiv e d = RotationMap.isoDartEquiv e (ρ.rot
    ((RotationMap.isoDartEquiv e).symm (RotationMap.isoDartEquiv e (ρ.rot⁻¹ d))))
  rw [Equiv.symm_apply_apply, show ρ.rot (ρ.rot⁻¹ d) = d from ρ.rot.right_inv d]

/-- `faceOf` equality under `RotationMap.mapIso` agrees with `faceOf` equality in the source. -/
theorem mapIso_faceOf_eq_iff {W₁ W₂ : Type*} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂}
    (e : K₁ ≃g K₂) (ρ : RotationMap K₁) (d₁ d₂ : K₁.Dart) :
    (ρ.mapIso e).faceOf (RotationMap.isoDartEquiv e d₁) =
      (ρ.mapIso e).faceOf (RotationMap.isoDartEquiv e d₂) ↔
      ρ.faceOf d₁ = ρ.faceOf d₂ := by
  rw [RotationMap.faceOf_eq_iff, RotationMap.faceOf_eq_iff, ρ.mapIso_facePerm e]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (RotationMap.isoDartEquiv e).injective ?_⟩
    have hz : ((RotationMap.isoDartEquiv e).permCongr ρ.facePerm ^ n)
        (RotationMap.isoDartEquiv e d₁) =
        RotationMap.isoDartEquiv e ((ρ.facePerm ^ n) d₁) := by
      have hm := map_zpow (RotationMap.isoDartEquiv e).permCongrHom ρ.facePerm n
      simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        using Equiv.Perm.ext_iff.mp hm.symm (RotationMap.isoDartEquiv e d₁)
    exact hz.symm.trans hn
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have hm := map_zpow (RotationMap.isoDartEquiv e).permCongrHom ρ.facePerm n
    simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      using Equiv.Perm.ext_iff.mp hm.symm (RotationMap.isoDartEquiv e d₁)

/-- Transport theorem: if `(twistedSubgraph hM h3 T).coe ≃g K` for a model graph `K` satisfying
`IsStrongSphericalTarget K`, then `EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_isStrongSphericalTarget {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (T : Set (Sym2 V)) {K : SimpleGraph W}
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g K))
    (hK : IsStrongSphericalTarget K) :
    (EmbeddingScheme.reembed M T).IsStrong := by
  obtain ⟨e⟩ := hIso
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  let ρ₀ := twistedSubgraphRotMap hM h3 T
  let E₀ := dualSubgraphReembed hM h3 T
  let ρ := ρ₀.mapIso e
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  have hρ : ρ.IsSpherical := (twistedSubgraphRotMap_isSpherical hM h3 T).mapIso e
  let ed := RotationMap.isoDartEquiv e
  let es : (twistedSubgraph hM h3 T).coe.Dart × Bool ≃ K.Dart × Bool :=
    { toFun := fun q ↦ (ed q.1, q.2)
      invFun := fun q ↦ (ed.symm q.1, q.2)
      left_inv := fun ⟨d, b⟩ ↦ Prod.ext (ed.symm_apply_apply d) rfl
      right_inv := fun ⟨d, b⟩ ↦ Prod.ext (ed.apply_symm_apply d) rfl }
  have hed_symm : ∀ d, ed d.symm = (ed d).symm := fun _ ↦ Dart.ext _ _ rfl
  have hstep : ∀ q, es (E₀.faceStep q) = E_K.faceStep (es q) := by
    rintro ⟨d, _ | _⟩
    · change (ed ((E₀.faceStep (d, false)).1), (E₀.faceStep (d, false)).2) =
        E_K.faceStep (ed d, false)
      rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
        dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_false,
        EmbeddingScheme.signedRot_false, ← hed_symm d,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
      exact Prod.ext (mapIso_rot_inv_apply e ρ₀ d.symm).symm rfl
    · change (ed ((E₀.faceStep (d, true)).1), (E₀.faceStep (d, true)).2) =
        E_K.faceStep (ed d, true)
      have hrot : ρ.rot (ed d).symm = ed (ρ₀.rot d.symm) := by
        rw [← hed_symm d]
        change ed (ρ₀.rot (ed.symm (ed d.symm))) = _
        rw [ed.symm_apply_apply]
      rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.faceStep_apply,
        dualSubgraphReembed_rotMap, dualSubgraphReembed_sig,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.signedRot_true,
        EmbeddingScheme.signedRot_true, hrot,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
  have hiter : ∀ (k : ℕ) (q), es ((E₀.faceStep^[k]) q) = (E_K.faceStep^[k]) (es q) := fun k q ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hstate : ∀ (q) (k : ℕ), es (E₀.faceWalkState q k) = E_K.faceWalkState (es q) k :=
    fun q k ↦ by
      change es ((E₀.faceStep ^ k) q) = (E_K.faceStep ^ k) (es q)
      rw [Perm.coe_pow, Perm.coe_pow, hiter]
  have hlen : ∀ q, E₀.faceWalkLen q = E_K.faceWalkLen (es q) := fun q ↦ by
    change Function.minimalPeriod E₀.faceStep q = Function.minimalPeriod E_K.faceStep (es q)
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter n q, es.injective.eq_iff]
  have hsimple : ∀ r, E₀.IsEdgeSimpleFace r := by
    intro r
    rw [EmbeddingScheme.isEdgeSimpleFace_def]
    intro i₁ i₂ hed
    dsimp only at hed
    have hspec := (hK ρ hρ (es r)).1
    rw [EmbeddingScheme.isEdgeSimpleFace_def] at hspec
    have hedge_K : E_K.faceWalkEdge (es r) i₁.1 = E_K.faceWalkEdge (es r) i₂.1 := by
      have hs1 : (E_K.faceWalkState (es r) i₁.1).1 = ed (E₀.faceWalkState r i₁.1).1 :=
        (congrArg Prod.fst (hstate r i₁.1)).symm
      have hs2 : (E_K.faceWalkState (es r) i₂.1).1 = ed (E₀.faceWalkState r i₂.1).1 :=
        (congrArg Prod.fst (hstate r i₂.1)).symm
      change ((E_K.faceWalkState (es r) i₁.1).1).edge = ((E_K.faceWalkState (es r) i₂.1).1).edge
      rw [hs1, hs2]
      change Sym2.map e (E₀.faceWalkEdge r i₁.1) = Sym2.map e (E₀.faceWalkEdge r i₂.1)
      rw [hed]
    exact Fin.cast_injective (hlen r) (hspec hedge_K)
  rw [isStrong_reembed_iff_visitedEdges_pairwiseDisjoint hM h3 T hcubic hsimple]
  intro r i₁ i₂ hne
  have hne' : i₁.cast (hlen r) ≠ i₂.cast (hlen r) :=
    fun h ↦ hne (Fin.cast_injective (hlen r) h)
  have hor := (hK ρ hρ (es r)).2 (i₁.cast (hlen r)) (i₂.cast (hlen r)) hne'
  dsimp only [Fin.val_cast] at hor
  change (let r₁ := E_K.faceWalkState (es r) i₁.1
    let r₂ := E_K.faceWalkState (es r) i₂.1
    (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
    (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
    modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂) at hor
  rw [← hstate r i₁.1, ← hstate r i₂.1] at hor
  set q₁ := E₀.faceWalkState r i₁.1
  set q₂ := E₀.faceWalkState r i₂.1
  have hsnd_es : ∀ q, (es q).1.snd = e q.1.snd := fun _ ↦ rfl
  have hsnd_es_eq : ∀ a b, (es a).1.snd = (es b).1.snd ↔ a.1.snd = b.1.snd := fun a b ↦ by
    rw [hsnd_es, hsnd_es, e.injective.eq_iff]
  have hcf_iff : ∀ a b, modelCornerFace ρ (es a) = modelCornerFace ρ (es b) ↔
      dualCornerSectorFace hM h3 T a = dualCornerSectorFace hM h3 T b := by
    rintro ⟨d₁, _ | _⟩ ⟨d₂, _ | _⟩
    · change (ρ₀.mapIso e).faceOf (ed d₁).symm = (ρ₀.mapIso e).faceOf (ed d₂).symm ↔
        ρ₀.faceOf d₁.symm = ρ₀.faceOf d₂.symm
      rw [← hed_symm d₁, ← hed_symm d₂]
      exact mapIso_faceOf_eq_iff e ρ₀ d₁.symm d₂.symm
    · change (ρ₀.mapIso e).faceOf (ed d₁).symm = (ρ₀.mapIso e).faceOf (ed d₂) ↔
        ρ₀.faceOf d₁.symm = ρ₀.faceOf d₂
      rw [← hed_symm d₁]
      exact mapIso_faceOf_eq_iff e ρ₀ d₁.symm d₂
    · change (ρ₀.mapIso e).faceOf (ed d₁) = (ρ₀.mapIso e).faceOf (ed d₂).symm ↔
        ρ₀.faceOf d₁ = ρ₀.faceOf d₂.symm
      rw [← hed_symm d₂]
      exact mapIso_faceOf_eq_iff e ρ₀ d₁ d₂.symm
    · change (ρ₀.mapIso e).faceOf (ed d₁) = (ρ₀.mapIso e).faceOf (ed d₂) ↔
        ρ₀.faceOf d₁ = ρ₀.faceOf d₂
      exact mapIso_faceOf_eq_iff e ρ₀ d₁ d₂
  rcases hor with ⟨hne_v, hadj_v⟩ | ⟨heq_v, heq_s, hne_d⟩ | hne_f
  · have hne0 : q₁.1.snd.1 ≠ q₂.1.snd.1 :=
      Subtype.coe_ne_coe.mpr fun h ↦ hne_v ((hsnd_es_eq q₁ q₂).mpr h)
    have hadj0 : (twistedSubgraph hM h3 T).Adj q₁.1.snd.1 q₂.1.snd.1 :=
      e.map_rel_iff.mp (by rwa [← hsnd_es q₁, ← hsnd_es q₂])
    exact not_mem_visitedEdges_both_of_adj hM h3 T hne0 hadj0
  · exact not_mem_visitedEdges_both_of_same_vertex_eq_sign hM h3 T
      ((hsnd_es_eq q₁ q₂).mp heq_v) heq_s (fun hd ↦ hne_d (congrArg ed hd))
  · intro x hx₁ hx₂
    have hreach : (twistedSubgraph hM h3 T).coe.Reachable q₁.1.snd q₂.1.snd := by
      have hr : ∀ k : ℕ, (twistedSubgraph hM h3 T).coe.Reachable r.1.snd
          (E₀.faceWalkState r k).1.snd := by
        intro k; induction k with
        | zero => exact Reachable.refl _
        | succ k ih =>
          have hf := E₀.fst_faceStep_fst (E₀.faceWalkState r k)
          rw [← E₀.faceWalkState_succ] at hf
          exact ih.trans (Adj.reachable (hf ▸ (E₀.faceWalkState r (k + 1)).1.adj))
      exact (hr i₁.1).symm.trans (hr i₂.1)
    exact hne_f ((hcf_iff q₁ q₂).mpr
      (dualCornerSectorFace_eq_of_mem_visitedEdges hM h3 T hreach hx₁ hx₂))

/-- At any vertex of degree at least `2`, the rotation permutation has no fixed dart. -/
theorem rot_ne_self_of_deg_ge_two {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (ρ : RotationMap K) {d : K.Dart} (hdeg : 2 ≤ K.degree d.fst) :
    ρ.rot d ≠ d := by
  classical
  intro hfix
  have hsub : K.neighborFinset d.fst ⊆ {d.snd} := fun w hw ↦ by
    let d' : K.Dart := ⟨(d.fst, w), (K.mem_neighborFinset d.fst w).mp hw⟩
    obtain ⟨n, hn⟩ := (ρ.sameCycle_rot (show d.fst = d'.fst from rfl)).exists_nat_pow_eq
    have hpow : ∀ k : ℕ, (ρ.rot ^ k) d = d := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
    rw [hpow] at hn
    exact Finset.mem_singleton.mpr (congrArg (fun x : K.Dart ↦ x.snd) hn.symm)
  have hcard := (K.card_neighborFinset_eq_degree d.fst).symm ▸ Finset.card_le_card hsub
  simp at hcard; omega

private lemma signedRot_ne_self_of_deg_ge_two {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (ρ : RotationMap K) (κ : Bool) {d : K.Dart}
    (hdeg : 2 ≤ K.degree d.fst) : EmbeddingScheme.signedRot ρ κ d ≠ d := by
  cases κ
  · intro h; exact rot_ne_self_of_deg_ge_two ρ hdeg (by simpa using (congrArg ρ.rot h).symm)
  · exact rot_ne_self_of_deg_ge_two ρ hdeg

private lemma allTwisted_iterate_snd {W : Type*} {K : SimpleGraph W} (ρ : RotationMap K) :
    ∀ (k : ℕ) (r : K.Dart × Bool),
      (((EmbeddingScheme.reembed ρ Set.univ).faceStep^[k]) r).2 =
        if Even k then r.2 else !r.2
  | 0, r => by simp
  | k + 1, r => by
    rw [Function.iterate_succ_apply', EmbeddingScheme.faceStep_apply,
      allTwisted_iterate_snd ρ k r,
      (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _)]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : Even (m + m) := ⟨m, rfl⟩
      have h2 : ¬ Even (m + m + 1) := by rintro ⟨t, ht⟩; omega
      simp [h1, h2]
    · have h1 : ¬ Even (2 * m + 1) := by rintro ⟨t, ht⟩; omega
      have h2 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp [h1, h2]

private lemma allTwisted_two_step_snd_ne_fst {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (ρ : RotationMap K) (hdeg : ∀ w : W, 2 ≤ K.degree w)
    (r : K.Dart × Bool) :
    (((EmbeddingScheme.reembed ρ Set.univ).faceStep^[2]) r).1.fst ≠ r.1.fst := by
  set E_K := EmbeddingScheme.reembed ρ Set.univ
  intro heq
  have h1 : (E_K.faceStep (E_K.faceStep r)).1.fst = (E_K.faceStep r).1.snd :=
    E_K.fst_faceStep_fst (E_K.faceStep r)
  have hd_eq : (E_K.faceStep r).1 = r.1.symm :=
    Dart.ext _ _ (Prod.ext (E_K.fst_faceStep_fst r) (h1.symm.trans heq))
  rcases r with ⟨d, κ⟩
  have hs : EmbeddingScheme.signedRot ρ κ d.symm = d.symm := hd_eq
  exact signedRot_ne_self_of_deg_ge_two ρ κ (hdeg d.symm.fst) hs

private lemma natCard_allTwisted_dirFace {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] (hni : ∀ w : W, ∃ u : W, K.Adj w u)
    (ρ : RotationMap K) (hρ : ρ.IsSpherical) :
    Nat.card (EmbeddingScheme.reembed ρ Set.univ).DirFace +
      2 * Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K)) = 2 * Fintype.card W := by
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  have hsq : ∀ e : K.Dart, (E_K.faceStep ^ (2 : ℤ)) (e, true) = (ρ.petrieStep e, true) :=
    fun e ↦ by
      change E_K.faceStep (E_K.faceStep (e, true)) = (ρ.petrieStep e, true)
      have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot e.symm)).mpr
        (Set.mem_univ _)
      have hs2 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ
        (ρ.rot⁻¹ (ρ.rot e.symm).symm)).mpr (Set.mem_univ _)
      rw [E_K.faceStep_apply e true, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true, hs1, show (true == false) = false from rfl,
        EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false, hs2, RotationMap.petrieStep_apply]
      rfl
  have hsq_inv : ∀ e : K.Dart, (E_K.faceStep ^ (-2 : ℤ)) (e, true) = (ρ.petrieStep⁻¹ e, true) :=
    fun e ↦ by
      apply (E_K.faceStep ^ (2 : ℤ)).injective
      have hm : (E_K.faceStep ^ (2 : ℤ)) ((E_K.faceStep ^ (-2 : ℤ)) (e, true)) = (e, true) := by
        rw [← Perm.mul_apply, ← zpow_add, show (2 : ℤ) + -2 = 0 by omega, zpow_zero, Perm.one_apply]
      rw [hm, hsq]; simp
  have heven : ∀ (k : ℤ) (e : K.Dart),
      (E_K.faceStep ^ (2 * k)) (e, true) = ((ρ.petrieStep ^ k) e, true) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro e; simp
    | succ k ih =>
      intro e
      rw [show (2 : ℤ) * ((k : ℤ) + 1) = 2 + 2 * (k : ℤ) by omega, zpow_add, Perm.mul_apply,
        ih, hsq, show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add, zpow_one, Perm.mul_apply]
    | pred k ih =>
      intro e
      rw [show (2 : ℤ) * (-(k : ℤ) - 1) = -2 + 2 * -(k : ℤ) by omega, zpow_add, Perm.mul_apply,
        ih, hsq_inv, show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one,
        Perm.mul_apply]
  have hparity : ∀ (n : ℤ) (e : K.Dart),
      ((E_K.faceStep ^ n) (e, true)).2 = decide (Even n) := fun n e ↦ by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, heven]; simp
    · rw [add_comm (2 * k) 1, zpow_add, zpow_one, Perm.mul_apply, heven,
        EmbeddingScheme.faceStep_apply]
      have hs := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ
        (ρ.rot ((ρ.petrieStep ^ k) e).symm)).mpr (Set.mem_univ _)
      simp [E_K, hs]
  have hsc : ∀ e₁ e₂ : K.Dart,
      E_K.faceStep.SameCycle (e₁, true) (e₂, true) ↔ ρ.petrieStep.SameCycle e₁ e₂ := fun e₁ e₂ ↦
    ⟨fun ⟨n, hn⟩ ↦ by
      obtain ⟨k, rfl⟩ : Even n := of_decide_eq_true (hparity n e₁ ▸ congrArg Prod.snd hn)
      rw [show k + k = 2 * k by omega, heven] at hn; exact ⟨k, congrArg Prod.fst hn⟩,
     fun ⟨k, hk⟩ ↦ ⟨2 * k, by rw [heven, hk]⟩⟩
  let φ : Quotient (Perm.SameCycle.setoid ρ.petrieStep) → E_K.DirFace :=
    Quotient.lift (fun e ↦ E_K.dirFaceOf (e, true)) fun e₁ e₂ h ↦
      (E_K.dirFaceOf_eq_iff).mpr ((hsc e₁ e₂).mpr h)
  have hbij : Function.Bijective φ := ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun e₁ e₂ h ↦
      Quotient.sound ((hsc e₁ e₂).mp ((E_K.dirFaceOf_eq_iff).mp h)),
    fun f ↦ Quotient.inductionOn f fun ⟨e, κ⟩ ↦ by
      cases κ
      · refine ⟨Quotient.mk _ (ρ.rot⁻¹ e.symm), ?_⟩
        have hs := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot⁻¹ e.symm)).mpr
          (Set.mem_univ _)
        have hst : E_K.faceStep (e, false) = (ρ.rot⁻¹ e.symm, true) := by
          rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
            EmbeddingScheme.signedRot_false, hs]
          rfl
        change E_K.dirFaceOf (ρ.rot⁻¹ e.symm, true) = E_K.dirFaceOf (e, false)
        rw [← hst, E_K.dirFaceOf_faceStep]
      · exact ⟨Quotient.mk _ e, rfl⟩⟩
  have hcard : Nat.card E_K.DirFace = orbitCount ρ.petrieStep := by
    rw [TauCeti.orbitCount_def]; exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  rw [hcard]
  exact orbitCount_petrieStep_add_two_mul_finrank_laplacianZMod2 hni hρ

private lemma eq_const_orbitLen_of_sum {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (ρ : RotationMap K) {k : ℕ}
    (hge : ∀ r : K.Dart × Bool, k ≤ (EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r)
    (hcard : Fintype.card K.Dart * 2 =
      k * Nat.card (EmbeddingScheme.reembed ρ Set.univ).DirFace) :
    ∀ r : K.Dart × Bool, (EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r = k := by
  classical
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  have _ : Finite E_K.DirFace := Quotient.finite _
  have _ : Fintype E_K.DirFace := Fintype.ofFinite _
  let fib (f : E_K.DirFace) : Finset (K.Dart × Bool) :=
    Finset.univ.filter fun q : K.Dart × Bool ↦ E_K.dirFaceOf q = f
  have hfib_card : ∀ r : K.Dart × Bool, (fib (E_K.dirFaceOf r)).card = E_K.faceWalkLen r := by
    intro r
    dsimp only [fib]
    rw [← Fintype.card_subtype, ← Fintype.card_fin (E_K.faceWalkLen r)]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun i : Fin (E_K.faceWalkLen r) ↦
        (⟨(E_K.faceStep^[i.1]) r, by
          rw [E_K.dirFaceOf_eq_iff]
          exact ⟨-(i.1 : ℤ), by rw [zpow_neg, zpow_natCast, Perm.inv_def,
            Equiv.symm_apply_eq, Perm.coe_pow]⟩⟩ :
          {q : K.Dart × Bool // E_K.dirFaceOf q = E_K.dirFaceOf r}))
      ⟨fun i j h ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
          (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ ↦ by
         obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq ((E_K.dirFaceOf_eq_iff).mp hq.symm)
         have hpos := E_K.faceWalkLen_pos r
         refine ⟨⟨n % E_K.faceWalkLen r, Nat.mod_lt n hpos⟩, Subtype.ext ?_⟩
         change (E_K.faceStep^[n % Function.minimalPeriod E_K.faceStep r]) r = q
         rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hn]⟩).symm
  have hfib_ge : ∀ f : E_K.DirFace, k ≤ (fib f).card := fun f ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, E_K.dirFaceOf r = f := ⟨Quotient.out f, Quotient.out_eq f⟩
    rw [hfib_card r]; exact hge r
  have hsum : ∑ f : E_K.DirFace, (fib f).card = Fintype.card K.Dart * 2 := by
    have hp := (Finset.card_eq_sum_card_fiberwise
      (f := E_K.dirFaceOf) (s := (Finset.univ : Finset (K.Dart × Bool)))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hp
    exact hp
  have hsum_const : ∑ _f : E_K.DirFace, k = Fintype.card K.Dart * 2 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm,
      ← hcard]
  intro r
  rw [← hfib_card r]
  by_contra hne
  have hlt : k < (fib (E_K.dirFaceOf r)).card := lt_of_le_of_ne (hfib_ge _) (Ne.symm hne)
  have hstrict : ∑ _f : E_K.DirFace, k < ∑ f : E_K.DirFace, (fib f).card :=
    Finset.sum_lt_sum (fun f _ ↦ hfib_ge f) ⟨E_K.dirFaceOf r, Finset.mem_univ _, hlt⟩
  omega

/-- If `K` has minimum degree `≥ 2` and
`Fintype.card K.Dart = 4 * (Fintype.card W - finrank (laplacianZMod2 K))`, then for every spherical
rotation map `ρ` on `K`, every facial walk of `EmbeddingScheme.reembed ρ Set.univ` has length `4`
and is a simple facial cycle (`IsFacialCycle`). -/
theorem allTwisted_faceWalkLen_four_and_isFacialCycle {W : Type*} [Fintype W]
    [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hdeg : ∀ w : W, 2 ≤ K.degree w)
    (hdart : Fintype.card K.Dart =
      4 * (Fintype.card W - Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K))))
    (ρ : RotationMap K) (hρ : ρ.IsSpherical) (r : K.Dart × Bool) :
    (EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r = 4 ∧
      (EmbeddingScheme.reembed ρ Set.univ).IsFacialCycle r := by
  have hni : ∀ w : W, ∃ u : W, K.Adj w u := fun w ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [K.card_neighborFinset_eq_degree]; linarith [hdeg w])
    exact ⟨u, (K.mem_neighborFinset w u).mp hu⟩
  set E_K := EmbeddingScheme.reembed ρ Set.univ
  have hdir := natCard_allTwisted_dirFace hni ρ hρ
  have hge4 : ∀ q : K.Dart × Bool, 4 ≤ E_K.faceWalkLen q := fun q ↦ by
    have hpos := E_K.faceWalkLen_pos q
    have hper : (E_K.faceStep^[E_K.faceWalkLen q]) q = q := Function.iterate_minimalPeriod
    have hev : Even (E_K.faceWalkLen q) := by
      have hs := congrArg Prod.snd hper
      rw [allTwisted_iterate_snd ρ] at hs
      by_contra hodd
      rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim] at hs
      exact Bool.not_ne_self q.2 hs
    have hne2 : E_K.faceWalkLen q ≠ 2 := fun h2 ↦
      allTwisted_two_step_snd_ne_fst ρ hdeg q (by rw [← h2, hper])
    obtain ⟨m, hm⟩ := hev; omega
  have hfin_le : Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K)) ≤ Fintype.card W := by
    have h := Submodule.finrank_le (LinearMap.range (laplacianZMod2 K))
    rwa [Module.finrank_pi] at h
  have hcard4 : Fintype.card K.Dart * 2 = 4 * Nat.card E_K.DirFace := by
    dsimp only [E_K]; omega
  have hlen4 := eq_const_orbitLen_of_sum ρ hge4 hcard4
  refine ⟨hlen4 r, ?_⟩
  rw [EmbeddingScheme.isFacialCycle_def]
  refine ⟨by rw [hlen4 r]; decide, fun i j hij ↦ ?_⟩
  dsimp only at hij
  have hi4 : i.1 < 4 := (hlen4 r) ▸ i.2
  have hj4 : j.1 < 4 := (hlen4 r) ▸ j.2
  have hv_step : ∀ q : K.Dart × Bool, (E_K.faceStep q).1.fst ≠ q.1.fst := fun q h ↦
    q.1.adj.ne (h.symm.trans (E_K.fst_faceStep_fst q))
  have hv01 : E_K.faceWalkVert r 0 ≠ E_K.faceWalkVert r 1 :=
    (hv_step r).symm
  have hv12 : E_K.faceWalkVert r 1 ≠ E_K.faceWalkVert r 2 :=
    (hv_step (E_K.faceStep r)).symm
  have hv23 : E_K.faceWalkVert r 2 ≠ E_K.faceWalkVert r 3 :=
    (hv_step ((E_K.faceStep^[2]) r)).symm
  have hv30 : E_K.faceWalkVert r 3 ≠ E_K.faceWalkVert r 0 := by
    intro h30
    have hper4 : (E_K.faceStep^[4]) r = r := by
      rw [← hlen4 r]; exact Function.iterate_minimalPeriod
    have h4 : (E_K.faceStep ((E_K.faceStep^[3]) r)).1.fst = r.1.fst := by
      change ((E_K.faceStep^[4]) r).1.fst = r.1.fst; rw [hper4]
    exact hv_step ((E_K.faceStep^[3]) r) (h4.trans h30.symm)
  have hv02 : E_K.faceWalkVert r 0 ≠ E_K.faceWalkVert r 2 :=
    (allTwisted_two_step_snd_ne_fst ρ hdeg r).symm
  have hv13 : E_K.faceWalkVert r 1 ≠ E_K.faceWalkVert r 3 :=
    (allTwisted_two_step_snd_ne_fst ρ hdeg (E_K.faceStep r)).symm
  by_contra hne
  have hval_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
  rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with hi | hi | hi | hi <;>
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 by omega) with hj | hj | hj | hj <;>
    rw [hi, hj] at hij hval_ne <;>
    first
      | exact hval_ne rfl
      | exact hv01 hij | exact hv01 hij.symm
      | exact hv12 hij | exact hv12 hij.symm
      | exact hv23 hij | exact hv23 hij.symm
      | exact hv30 hij | exact hv30 hij.symm
      | exact hv02 hij | exact hv02 hij.symm
      | exact hv13 hij | exact hv13 hij.symm

/-- General criterion for `K₄` and `A₃`: if `K` has minimum degree `≥ 2`, every connected component
of `K` is a clique, and `Fintype.card K.Dart = 4 * (Fintype.card W - finrank (laplacianZMod2 K))`,
then every Petrie facial walk of every spherical rotation map on `K` has length `4` and `K`
satisfies `IsStrongSphericalTarget K`. -/
theorem isStrongSphericalTarget_of_card_dart_and_cliqueComp {W : Type*} [Fintype W]
    [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hdeg : ∀ w : W, 2 ≤ K.degree w)
    (hclq : ∀ u v : W, u ≠ v → K.Reachable u v → K.Adj u v)
    (hdart : Fintype.card K.Dart =
      4 * (Fintype.card W - Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 K)))) :
    IsStrongSphericalTarget K := by
  intro ρ hρ r
  set E_K := EmbeddingScheme.reembed ρ Set.univ
  obtain ⟨hlen4, hcyc⟩ := allTwisted_faceWalkLen_four_and_isFacialCycle hdeg hdart ρ hρ r
  refine ⟨hcyc.isEdgeSimpleFace, fun i₁ i₂ hne ↦ Or.inl ?_⟩
  have hsnd_eq : ∀ i : Fin (E_K.faceWalkLen r),
      (E_K.faceWalkState r i.1).1.snd =
        E_K.faceWalkVert r ((i.1 + 1) % E_K.faceWalkLen r) := fun i ↦ by
    have h1 := E_K.fst_faceStep_fst (E_K.faceWalkState r i.1)
    rw [← E_K.faceWalkState_succ] at h1
    rw [← h1]
    change ((E_K.faceStep ^ (i.1 + 1)) r).1.fst =
      ((E_K.faceStep ^ ((i.1 + 1) % Function.minimalPeriod E_K.faceStep r)) r).1.fst
    rw [Perm.coe_pow, Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
  have hmod_ne : (i₁.1 + 1) % E_K.faceWalkLen r ≠ (i₂.1 + 1) % E_K.faceWalkLen r := by
    let a := i₁.1
    let b := i₂.1
    have ha : a < 4 := hlen4 ▸ i₁.2
    have hb : b < 4 := hlen4 ▸ i₂.2
    have hab : a ≠ b := Fin.val_ne_of_ne hne
    change (a + 1) % E_K.faceWalkLen r ≠ (b + 1) % E_K.faceWalkLen r
    rw [hlen4]; omega
  have hne_snd : (E_K.faceWalkState r i₁.1).1.snd ≠ (E_K.faceWalkState r i₂.1).1.snd := by
    rw [hsnd_eq i₁, hsnd_eq i₂]
    intro heq
    have hcyc_def := (EmbeddingScheme.isFacialCycle_def E_K r).mp hcyc
    have hinj := @hcyc_def.2
      ⟨(i₁.1 + 1) % E_K.faceWalkLen r, Nat.mod_lt _ (E_K.faceWalkLen_pos r)⟩
      ⟨(i₂.1 + 1) % E_K.faceWalkLen r, Nat.mod_lt _ (E_K.faceWalkLen_pos r)⟩ heq
    exact hmod_ne (congrArg Fin.val hinj)
  have hreach : K.Reachable (E_K.faceWalkState r i₁.1).1.snd (E_K.faceWalkState r i₂.1).1.snd := by
    have hr : ∀ k : ℕ, K.Reachable r.1.snd (E_K.faceWalkState r k).1.snd := fun k ↦ by
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
        have hf := E_K.fst_faceStep_fst (E_K.faceWalkState r k)
        rw [← E_K.faceWalkState_succ] at hf
        exact ih.trans (Adj.reachable (hf ▸ (E_K.faceWalkState r (k + 1)).1.adj))
    exact (hr i₁.1).symm.trans (hr i₂.1)
  exact ⟨hne_snd, hclq _ _ hne_snd hreach⟩

/-! ### 2. Section 3.2: Strong Re-Embeddings on the Projective Plane -/

private lemma rot_cube_of_degree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) {u : V} (hdeg : G.degree u = 3)
    (d : G.Dart) (hd : d.fst = u) : M.rot (M.rot (M.rot d)) = d := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Fintype G.Dart := Fintype.ofFinite _
  let Du := {d' : G.Dart // d'.fst = u}
  let e : Du ≃ G.neighborFinset u :=
    { toFun := fun ⟨d', hd'⟩ ↦ ⟨d'.snd, (G.mem_neighborFinset u d'.snd).mpr (hd' ▸ d'.adj)⟩
      invFun := fun w ↦ ⟨⟨(u, w.1), (G.mem_neighborFinset u w.1).mp w.2⟩, rfl⟩
      left_inv := fun ⟨d', hd'⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd'.symm rfl))
      right_inv := fun _ ↦ rfl }
  have hc3 : Fintype.card Du = 3 := by
    rw [Fintype.card_congr e, Fintype.card_coe, G.card_neighborFinset_eq_degree, hdeg]
  have hne1 : M.rot d ≠ d := rot_ne_self_of_deg_ge_two M (hd ▸ by omega)
  have hne2 : M.rot (M.rot d) ≠ d := by
    intro h2
    have hsub : (Finset.univ : Finset Du) ⊆ {⟨d, hd⟩, ⟨M.rot d, (M.fst_rot d).trans hd⟩} := by
      intro x _
      obtain ⟨n, hn⟩ := (M.sameCycle_rot (hd.trans x.2.symm)).exists_nat_pow_eq
      have horb : ∀ m : ℕ, (M.rot ^ m) d = d ∨ (M.rot ^ m) d = M.rot d := fun m ↦ by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          exact ih.elim (fun hm ↦ Or.inr (congrArg M.rot hm)) (fun hm ↦ Or.inl (hm ▸ h2))
      rcases horb n with h0 | h1
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (hn.symm.trans h0)))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext (hn.symm.trans h1)))
    have hle := (Finset.card_univ (α := Du)).symm ▸ (Finset.card_le_card hsub).trans
      Finset.card_le_two
    omega
  have hne12 : M.rot (M.rot d) ≠ M.rot d := M.rot.injective.ne hne1
  let x₀ : Du := ⟨d, hd⟩
  let x₁ : Du := ⟨M.rot d, (M.fst_rot d).trans hd⟩
  let x₂ : Du := ⟨M.rot (M.rot d), (M.fst_rot _).trans ((M.fst_rot d).trans hd)⟩
  let x₃ : Du := ⟨M.rot (M.rot (M.rot d)),
    (M.fst_rot _).trans ((M.fst_rot _).trans ((M.fst_rot d).trans hd))⟩
  have huniv : ({x₀, x₁, x₂} : Finset Du) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hc3]
    · intro h
      rw [Finset.mem_singleton] at h
      exact hne12 (congrArg Subtype.val h).symm
    · intro h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hne1 (congrArg Subtype.val h).symm
      · exact hne2 (congrArg Subtype.val h).symm
  have hx₃ : x₃ ∈ ({x₀, x₁, x₂} : Finset Du) := huniv ▸ Finset.mem_univ x₃
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₃
  rcases hx₃ with h | h | h
  · exact congrArg Subtype.val h
  · exact absurd (M.rot.injective (congrArg Subtype.val h)) hne2
  · exact absurd (M.rot.injective (congrArg Subtype.val h)) hne12

/-- **Dual degree-3 $K_4$ remark (Section 3.2, line 410)**: in any finite 3-connected cubic graph
with spherical rotation map `M`, every vertex `f` of `dualGraph M` of degree `3` belongs to a
subgraph of `dualGraph M` isomorphic to $K_4$ (`Subgraph.IsStrongProjective`). -/
theorem exists_isStrongProjective_of_dualGraph_degree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical)
    [Fintype M.Face] [DecidableRel (dualGraph M).Adj] {f : M.Face}
    (hdeg : (dualGraph M).degree f = 3) :
    ∃ H : (dualGraph M).Subgraph, f ∈ H.verts ∧ Subgraph.IsStrongProjective H := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨d₀, rfl⟩ : ∃ d₀ : G.Dart, M.faceOf d₀ = f := ⟨Quotient.out f, Quotient.out_eq f⟩
  have h2 := isVertexConnected_two_of_three h3
  have h4 := h3.four_le_natCard_of_three
  have hcyc := hM.isCycle_faceCycle h2 (by omega) d₀
  set L := Function.minimalPeriod M.facePerm d₀
  have hLge3 : 3 ≤ L := by
    have h := hcyc.three_le_length
    rwa [M.faceCycle_length d₀] at h
  let g (i : Fin L) : M.Face := M.faceOf ((M.facePerm^[i.1]) d₀).symm
  have hg_mem : ∀ i : Fin L, g i ∈ (dualGraph M).neighborFinset (M.faceOf d₀) := fun i ↦ by
    rw [mem_neighborFinset]
    have hf_i : M.faceOf ((M.facePerm^[i.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate i.1 d₀
    exact ⟨hf_i ▸ hM.faceOf_ne_faceOf_symm h3 _, (M.facePerm^[i.1]) d₀, hf_i, rfl⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hf_i : M.faceOf ((M.facePerm^[i.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate i.1 d₀
    have hf_j : M.faceOf ((M.facePerm^[j.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate j.1 d₀
    have hedge := hM.edge_eq_of_faceOf_eq h3 (hf_i.trans hf_j.symm) hij
    have hnd : ((M.faceCycle d₀).darts.map Dart.edge).Nodup := hcyc.edges_nodup
    rw [M.faceCycle_darts, List.map_map, List.nodup_map_iff_inj_on List.nodup_range] at hnd
    exact Fin.ext (hnd i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2) hedge)
  have hL_le : L ≤ 3 := by
    have hc := Fintype.card_le_of_injective (fun i : Fin L ↦ (⟨g i, hg_mem i⟩ :
      (dualGraph M).neighborFinset (M.faceOf d₀))) (fun i j h ↦ hg_inj (congrArg Subtype.val h))
    rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree, hdeg] at hc
    exact hc
  have hL3 : L = 3 := le_antisymm hL_le hLge3
  have hadj_step : ∀ k : ℕ,
      (dualGraph M).Adj (M.faceOf ((M.facePerm^[k]) d₀).symm)
        (M.faceOf ((M.facePerm^[k + 1]) d₀).symm) := fun k ↦ by
    set dk := (M.facePerm^[k]) d₀
    have hdk1 : (M.facePerm^[k + 1]) d₀ = M.rot dk.symm := by
      rw [Function.iterate_succ_apply', RotationMap.facePerm_apply]
    let x₂ := M.rot (M.rot dk.symm)
    have hcube := rot_cube_of_degree_three M (hcubic.degree_eq dk.symm.fst) dk.symm rfl
    have hf_x2 : M.faceOf x₂ = M.faceOf (M.rot dk.symm).symm := M.faceOf_rot_symm (M.rot dk.symm)
    have hf_x2s : M.faceOf x₂.symm = M.faceOf dk.symm := by
      have h := M.faceOf_rot_symm x₂
      change M.faceOf (M.rot (M.rot (M.rot dk.symm))) = _ at h
      rw [hcube] at h; exact h.symm
    rw [hdk1]
    exact ⟨fun heq ↦ hM.faceOf_ne_faceOf_symm h3 x₂ (hf_x2.trans (heq.symm.trans hf_x2s.symm)),
      x₂.symm, by simpa using hf_x2s, by simpa using hf_x2⟩
  let v : Fin 4 → M.Face
    | 0 => M.faceOf d₀
    | 1 => g ⟨0, by omega⟩
    | 2 => g ⟨1, by omega⟩
    | 3 => g ⟨2, by omega⟩
  have hv_adj : ∀ i j : Fin 4, i ≠ j → (dualGraph M).Adj (v i) (v j) := by
    have h0 : ∀ k : Fin L, (dualGraph M).Adj (M.faceOf d₀) (g k) :=
      fun k ↦ (mem_neighborFinset _ _ _).mp (hg_mem k)
    have h01 : (dualGraph M).Adj (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) := hadj_step 0
    have h12 : (dualGraph M).Adj (g ⟨1, by omega⟩) (g ⟨2, by omega⟩) := hadj_step 1
    have h20 : (dualGraph M).Adj (g ⟨2, by omega⟩) (g ⟨0, by omega⟩) := by
      have hper : (M.facePerm^[3]) d₀ = d₀ := hL3 ▸ Function.iterate_minimalPeriod
      simpa [g, hper] using hadj_step 2
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij ⊢ <;> first
      | exact absurd rfl hij
      | exact h0 _ | exact (h0 _).symm
      | exact h01 | exact h01.symm
      | exact h12 | exact h12.symm
      | exact h20 | exact h20.symm
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    by_contra hne; exact (hv_adj i j hne).ne hij
  let H : (dualGraph M).Subgraph :=
    { verts := Set.range v
      Adj := fun x y ↦ x ∈ Set.range v ∧ y ∈ Set.range v ∧ (dualGraph M).Adj x y
      adj_sub := fun h ↦ h.2.2
      edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
  let fIso : H.verts → Fin 4 := fun z ↦ Classical.choose z.2
  refine ⟨H, ⟨0, rfl⟩, ⟨?_⟩⟩
  exact
    { toFun := fIso
      invFun := fun i ↦ ⟨v i, ⟨i, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2)
      right_inv := fun i ↦ hv_inj (Classical.choose_spec (⟨i, rfl⟩ : v i ∈ Set.range v))
      map_rel_iff' := fun {x y} ↦ by
        have hx : v (fIso x) = x.1 := Classical.choose_spec x.2
        have hy : v (fIso y) = y.1 := Classical.choose_spec y.2
        constructor
        · intro hne
          have hadj := hv_adj (fIso x) (fIso y) hne
          rw [hx, hy] at hadj
          exact ⟨x.2, y.2, hadj⟩
        · intro hadj hEq
          exact hadj.2.2.ne (hx.symm.trans ((congrArg v hEq).trans hy)) }

/-- Every dual vertex of a finite 3-connected cubic planar graph admitting no strong
projective-plane target subgraph has degree at least `4`. -/
theorem four_le_dualGraph_degree_of_not_isStrongProjective {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (h3 : G.IsVertexConnected 3) {M : RotationMap G} (hM : M.IsSpherical)
    [Fintype M.Face] [DecidableRel (dualGraph M).Adj]
    (hno : ∀ H : (dualGraph M).Subgraph, ¬ Subgraph.IsStrongProjective H) (f : M.Face) :
    4 ≤ (dualGraph M).degree f := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨d₀, rfl⟩ : ∃ d₀ : G.Dart, M.faceOf d₀ = f := ⟨Quotient.out f, Quotient.out_eq f⟩
  have h2 := isVertexConnected_two_of_three h3
  have h4 := h3.four_le_natCard_of_three
  have hcyc := hM.isCycle_faceCycle h2 (by omega) d₀
  set L := Function.minimalPeriod M.facePerm d₀
  have hLge3 : 3 ≤ L := by
    have h := hcyc.three_le_length
    rwa [M.faceCycle_length d₀] at h
  let g (i : Fin L) : M.Face := M.faceOf ((M.facePerm^[i.1]) d₀).symm
  have hg_mem : ∀ i : Fin L, g i ∈ (dualGraph M).neighborFinset (M.faceOf d₀) := fun i ↦ by
    rw [mem_neighborFinset]
    have hf_i : M.faceOf ((M.facePerm^[i.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate i.1 d₀
    exact ⟨hf_i ▸ hM.faceOf_ne_faceOf_symm h3 _, (M.facePerm^[i.1]) d₀, hf_i, rfl⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hf_i : M.faceOf ((M.facePerm^[i.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate i.1 d₀
    have hf_j : M.faceOf ((M.facePerm^[j.1]) d₀) = M.faceOf d₀ := M.faceOf_facePerm_iterate j.1 d₀
    have hedge := hM.edge_eq_of_faceOf_eq h3 (hf_i.trans hf_j.symm) hij
    have hnd : ((M.faceCycle d₀).darts.map Dart.edge).Nodup := hcyc.edges_nodup
    rw [M.faceCycle_darts, List.map_map, List.nodup_map_iff_inj_on List.nodup_range] at hnd
    exact Fin.ext (hnd i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2) hedge)
  have hge3 : 3 ≤ (dualGraph M).degree (M.faceOf d₀) := by
    have hc := Fintype.card_le_of_injective (fun i : Fin L ↦ (⟨g i, hg_mem i⟩ :
      (dualGraph M).neighborFinset (M.faceOf d₀))) (fun i j h ↦ hg_inj (congrArg Subtype.val h))
    rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree] at hc
    omega
  by_contra hlt4
  have hdeg3 : (dualGraph M).degree (M.faceOf d₀) = 3 := by omega
  obtain ⟨H, _, hHP⟩ := exists_isStrongProjective_of_dualGraph_degree_three hcubic h3 hM hdeg3
  exact hno H hHP

/-- `completeGraph (Fin 4)` satisfies `IsStrongSphericalTarget`. -/
theorem isStrongSphericalTarget_completeGraph_fin4 :
    IsStrongSphericalTarget (completeGraph (Fin 4)) := by
  refine isStrongSphericalTarget_of_card_dart_and_cliqueComp
    (fun v ↦ by fin_cases v <;> decide)
    (fun _ _ hne _ ↦ hne) ?_
  rw [finrank_range_laplacianZMod2_completeGraph_fin4]
  have hd : Fintype.card (completeGraph (Fin 4)).Dart = 12 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart (completeGraph (Fin 4))
    have he : Nat.card (completeGraph (Fin 4)).edgeSet = 6 := by
      rw [Nat.card_eq_fintype_card, ← (completeGraph (Fin 4)).edgeFinset_card]; decide
    rw [← Nat.card_eq_fintype_card]; omega
  rw [hd]; decide

/-- **Lemma `lemma:K4strong`**: if `twistedSubgraph hM h3 T` is isomorphic to $K_4$, then
`EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_completeGraph_fin4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeGraph (Fin 4))) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_isStrongSphericalTarget hM h3 hcubic T hIso
    isStrongSphericalTarget_completeGraph_fin4

/-- Alias of `isStrong_reembed_of_completeGraph_fin4` stated in terms of
`Subgraph.IsStrongProjective`. -/
theorem isStrong_reembed_of_isStrongProjective {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (hP : Subgraph.IsStrongProjective (twistedSubgraph hM h3 T)) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_completeGraph_fin4 hM h3 hcubic T hP

/-- If `twistedSubgraph hM h3 T` is isomorphic to $K_2$, then `EmbeddingScheme.reembed M T` is not
strong. -/
theorem not_isStrong_reembed_of_completeGraph_fin2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeGraph (Fin 2))) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Fintype (twistedSubgraph hM h3 T).verts := Fintype.ofFinite _
  obtain ⟨e⟩ := hIso
  obtain ⟨u, hu⟩ := exists_degree_one_completeGraph_fin2
  exact not_isStrong_of_degree_one_or_K11m hM h3 T
    (Or.inl ⟨e.symm u, by convert (e.symm.degree_eq u).trans hu⟩)

/-- Complete projective-plane strongness characterization: `EmbeddingScheme.reembed M T` is a
strong embedding on the projective plane if and only if `twistedSubgraph hM h3 T` satisfies
`Subgraph.IsStrongProjective` ($H_{\mathcal{T}} \cong K_4$). -/
theorem reembed_isOnProjectivePlane_and_isStrong_iff_isStrongProjective {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical)
    (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnProjectivePlane ∧
        (EmbeddingScheme.reembed M T).IsStrong ↔
      Subgraph.IsStrongProjective (twistedSubgraph hM h3 T) := by
  rw [reembed_isOnProjectivePlane_iff_isEnamiProjective hM h3 T]
  constructor
  · rintro ⟨hEnami, hStrong⟩
    rw [Subgraph.isEnamiProjective_iff] at hEnami
    rcases hEnami with hK2 | hK4
    · exact (not_isStrong_reembed_of_completeGraph_fin2 hM h3 T hK2 hStrong).elim
    · exact hK4
  · intro hP
    exact ⟨hP.isEnamiProjective, isStrong_reembed_of_isStrongProjective hM h3 hcubic T hP⟩

/-! ### 3. Section 3.3 (Part 1): Octahedral $K_{2,2,2}$ Strongness (`lemma:K222strong`) -/

private def triPart : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private lemma completeTripartiteGraph_222_adj_iff_triPart
    (u v : Fin 2 ⊕ Fin 2 ⊕ Fin 2) :
    (completeTripartiteGraph 2 2 2).Adj u v ↔ triPart u ≠ triPart v := by
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp [triPart]

private lemma completeTripartiteGraph_222_twoConnected :
    (completeTripartiteGraph 2 2 2).IsVertexConnected 2 := by
  let K := completeTripartiteGraph 2 2 2
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, fun s hs ↦ ?_⟩
  have hpart_clean : ∃ p : Fin 3, ∀ v : Fin 2 ⊕ Fin 2 ⊕ Fin 2, v ∈ s → triPart v ≠ p := by
    by_contra hall; push Not at hall
    obtain ⟨v₀, hv₀s, hv₀p⟩ := hall 0
    obtain ⟨v₁, hv₁s, hv₁p⟩ := hall 1
    have hne : v₀ ≠ v₁ := fun h ↦ by rw [h, hv₁p] at hv₀p; exact absurd hv₀p (by decide)
    have hsub : ({v₀, v₁} : Set _) ⊆ s := by rintro x (rfl | rfl) <;> assumption
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_pair hne] at hle
    exact not_le_of_gt hs hle
  obtain ⟨p, hp⟩ := hpart_clean
  let a₀ : Fin 2 ⊕ Fin 2 ⊕ Fin 2 := match p with
    | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inr 0)
  let a₁ : Fin 2 ⊕ Fin 2 ⊕ Fin 2 := match p with
    | 0 => .inl 1 | 1 => .inr (.inl 1) | 2 => .inr (.inr 1)
  have ha₀_part : triPart a₀ = p := by fin_cases p <;> rfl
  have ha₁_part : triPart a₁ = p := by fin_cases p <;> rfl
  have ha₀_s : a₀ ∉ s := fun hm ↦ hp a₀ hm ha₀_part
  have ha₁_s : a₁ ∉ s := fun hm ↦ hp a₁ hm ha₁_part
  have hex_other : ∃ b : Fin 2 ⊕ Fin 2 ⊕ Fin 2, b ∉ s ∧ triPart b ≠ p := by
    let c0 : Fin 3 → Fin 2 ⊕ Fin 2 ⊕ Fin 2
      | 0 => .inr (.inl 0) | 1 => .inl 0 | 2 => .inl 0
    let c1 : Fin 3 → Fin 2 ⊕ Fin 2 ⊕ Fin 2
      | 0 => .inr (.inl 1) | 1 => .inl 1 | 2 => .inl 1
    have hcne_all : ∀ q : Fin 3, c0 q ≠ c1 q := by decide
    have hc0p_all : ∀ q : Fin 3, triPart (c0 q) ≠ q := by decide
    have hc1p_all : ∀ q : Fin 3, triPart (c1 q) ≠ q := by decide
    let c₀ := c0 p
    let c₁ := c1 p
    have hcne : c₀ ≠ c₁ := hcne_all p
    have hc₀p : triPart c₀ ≠ p := hc0p_all p
    have hc₁p : triPart c₁ ≠ p := hc1p_all p
    by_cases h0 : c₀ ∉ s
    · exact ⟨c₀, h0, hc₀p⟩
    · push Not at h0
      refine ⟨c₁, fun h1 ↦ ?_, hc₁p⟩
      have hsub : ({c₀, c₁} : Set _) ⊆ s := by rintro x (rfl | rfl) <;> assumption
      have hle := Set.encard_le_encard hsub
      rw [Set.encard_pair hcne] at hle
      exact not_le_of_gt hs hle
  obtain ⟨b, hb_s, hbp⟩ := hex_other
  have hreach_base : ∀ u : ↥(sᶜ), (K.induce sᶜ).Reachable ⟨a₀, ha₀_s⟩ u := fun ⟨u, hu⟩ ↦ by
    by_cases hup : triPart u = p
    · by_cases hua : u = a₀
      · subst hua; exact Reachable.refl _
      · have hadj1 : (K.induce sᶜ).Adj ⟨a₀, ha₀_s⟩ ⟨b, hb_s⟩ :=
          (completeTripartiteGraph_222_adj_iff_triPart a₀ b).mpr (ha₀_part ▸ hbp.symm)
        have hadj2 : (K.induce sᶜ).Adj ⟨b, hb_s⟩ ⟨u, hu⟩ :=
          (completeTripartiteGraph_222_adj_iff_triPart b u).mpr (hup ▸ hbp)
        exact hadj1.reachable.trans hadj2.reachable
    · exact Adj.reachable ((completeTripartiteGraph_222_adj_iff_triPart a₀ u).mpr
        (ha₀_part ▸ Ne.symm hup))
  exact fun u v ↦ (hreach_base u).symm.trans (hreach_base v)

/-- At any vertex of degree at least `3`, `ρ.rot d` and `ρ.rot⁻¹ d` are distinct. -/
theorem rot_ne_rot_inv_of_deg_ge_three {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (ρ : RotationMap K) {d : K.Dart} (hdeg : 3 ≤ K.degree d.fst) :
    ρ.rot d ≠ ρ.rot⁻¹ d := by
  classical
  intro h
  have hsq : ρ.rot (ρ.rot d) = d := by rw [h, Perm.inv_def, ρ.rot.apply_symm_apply]
  have horb : ∀ n : ℕ, (ρ.rot^[n]) d = d ∨ (ρ.rot^[n]) d = ρ.rot d := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk <;> rw [hk] <;> [exact Or.inr rfl; exact Or.inl hsq]
  have hsub : K.neighborFinset d.fst ⊆ {d.snd, (ρ.rot d).snd} := fun w hw ↦ by
    let dw : K.Dart := ⟨(d.fst, w), (K.mem_neighborFinset d.fst w).mp hw⟩
    obtain ⟨n, hn⟩ := (ρ.sameCycle_rot (show d.fst = dw.fst from rfl)).exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    rcases horb n with h0 | h1
    · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun x : K.Dart ↦ x.snd) (hn.symm.trans h0)))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (congrArg (fun x : K.Dart ↦ x.snd) (hn.symm.trans h1)))
  have hcard := (K.card_neighborFinset_eq_degree d.fst).symm ▸ Finset.card_le_card hsub
  have hle2 := Finset.card_le_two (a := d.snd) (b := (ρ.rot d).snd)
  omega

/-- Every spherical rotation map on `completeTripartiteGraph 2 2 2` is a triangulation whose
all-twisted scheme has 6-cycles visiting all six vertices once, hence `IsStrongSphericalTarget`
holds. -/
theorem isStrongSphericalTarget_completeTripartiteGraph_222 :
    IsStrongSphericalTarget (completeTripartiteGraph 2 2 2) := by
  classical
  let K := completeTripartiteGraph 2 2 2
  have h2conn := completeTripartiteGraph_222_twoConnected
  have hconn : K.Connected := h2conn.connected (by decide)
  have hcardV : Fintype.card (Fin 2 ⊕ Fin 2 ⊕ Fin 2) = 6 := by decide
  have hcardE : Nat.card K.edgeSet = 12 := by
    rw [Nat.card_eq_fintype_card, ← K.edgeFinset_card]; decide
  have hcardD : Fintype.card K.Dart = 24 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart K
    rw [← Nat.card_eq_fintype_card]; omega
  have hni : ∀ v : Fin 2 ⊕ Fin 2 ⊕ Fin 2, ∃ w, K.Adj v w :=
    completeTripartiteGraph_no_isolated (by decide)
  have hdeg4 : ∀ v : Fin 2 ⊕ Fin 2 ⊕ Fin 2, K.degree v = 4 := fun v ↦ by
    dsimp only [K]; rcases v with _ | _ | _ <;> simp
  intro ρ hρ
  have _ : Finite ρ.Face := Quotient.finite _
  have _ : Fintype ρ.Face := Fintype.ofFinite _
  have _ : Nonempty K.Dart := ⟨⟨(.inl 0, .inr (.inl 0)), trivial⟩⟩
  have hcardF : Fintype.card ρ.Face = 8 := by
    have hs := (ρ.isSpherical_iff_of_connected hconn).mp hρ
    rw [ρ.orbitCount_rot_eq_card hni, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet,
      TauCeti.orbitCount_def] at hs
    change Nat.card (Fin 2 ⊕ Fin 2 ⊕ Fin 2) + Nat.card K.edgeSet + Nat.card ρ.Face =
      Nat.card K.Dart + 2 at hs
    rw [Nat.card_eq_fintype_card (α := Fin 2 ⊕ Fin 2 ⊕ Fin 2), hcardV, hcardE,
      Nat.card_eq_fintype_card (α := K.Dart), hcardD,
      Nat.card_eq_fintype_card (α := ρ.Face)] at hs
    omega
  let flen (f : ρ.Face) : ℕ := (Finset.univ.filter fun d : K.Dart ↦ ρ.faceOf d = f).card
  have hflen_eq : ∀ d : K.Dart,
      flen (ρ.faceOf d) = Function.minimalPeriod ρ.facePerm d := fun d ↦ by
    dsimp only [flen]
    rw [← Fintype.card_subtype, ← Fintype.card_fin (Function.minimalPeriod ρ.facePerm d)]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun i : Fin (Function.minimalPeriod ρ.facePerm d) ↦
        (⟨(ρ.facePerm^[i.1]) d, ρ.faceOf_facePerm_iterate i.1 d⟩ :
          {x : K.Dart // ρ.faceOf x = ρ.faceOf d}))
      ⟨fun i j h ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
          (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp hx.symm)
         have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
           (ρ.facePerm.injective.mem_periodicPts d)
         refine ⟨⟨k % Function.minimalPeriod ρ.facePerm d, Nat.mod_lt k hpos⟩, Subtype.ext ?_⟩
         change (ρ.facePerm^[k % Function.minimalPeriod ρ.facePerm d]) d = x
         rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]⟩).symm
  have hV3 : 3 ≤ Nat.card (Fin 2 ⊕ Fin 2 ⊕ Fin 2) := by
    rw [Nat.card_eq_fintype_card, hcardV]; decide
  have hflen_ge3 : ∀ f : ρ.Face, 3 ≤ flen f := fun f ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, ρ.faceOf d = f := ⟨Quotient.out f, Quotient.out_eq f⟩
    rw [hflen_eq d, ← ρ.faceCycle_length d]
    exact (hρ.isCycle_faceCycle h2conn hV3 d).three_le_length
  have hsum_fl : ∑ f : ρ.Face, flen f = 24 := by
    have hp := (Finset.card_eq_sum_card_fiberwise
      (f := ρ.faceOf) (s := (Finset.univ : Finset K.Dart))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Finset.card_univ, hcardD] at hp; exact hp
  have hper3 : ∀ d : K.Dart, Function.minimalPeriod ρ.facePerm d = 3 := fun d ↦ by
    rw [← hflen_eq d]
    by_contra hne
    have hgt : 3 < flen (ρ.faceOf d) := lt_of_le_of_ne (hflen_ge3 _) (Ne.symm hne)
    have hlt : ∑ _f : ρ.Face, 3 < ∑ f : ρ.Face, flen f :=
      Finset.sum_lt_sum (fun f _ ↦ hflen_ge3 f) ⟨ρ.faceOf d, Finset.mem_univ _, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, hcardF, smul_eq_mul] at hlt
    omega
  have hfp3 : ∀ d : K.Dart, (ρ.facePerm^[3]) d = d := fun d ↦ by
    rw [← hper3 d]; exact Function.iterate_minimalPeriod
  -- Any two vertices lying on the same triangle face of `ρ` are equal or adjacent in `K`.
  have htri_adj : ∀ d₁ d₂ : K.Dart, ρ.faceOf d₁ = ρ.faceOf d₂ →
      d₁.snd ≠ d₂.snd → K.Adj d₁.snd d₂.snd := fun d₁ d₂ hfeq hne ↦ by
    obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp hfeq)
    have hmod : (ρ.facePerm^[k % 3]) d₁ = d₂ := by
      rw [← hper3 d₁, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]
    have hfp2_snd : (ρ.facePerm (ρ.facePerm d₁)).snd = d₁.fst := by
      have h := ρ.fst_facePerm (ρ.facePerm (ρ.facePerm d₁))
      change ((ρ.facePerm^[3]) d₁).fst = _ at h
      rw [hfp3 d₁] at h; exact h.symm
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hm | hm | hm
    · rw [hm, Function.iterate_zero_apply] at hmod; exact absurd (congrArg (·.snd) hmod) hne
    · rw [hm, Function.iterate_one] at hmod
      rw [← hmod, ← ρ.fst_facePerm d₁]; exact (ρ.facePerm d₁).adj
    · rw [hm, Function.iterate_succ_apply', Function.iterate_one] at hmod
      rw [← hmod, hfp2_snd]; exact d₁.adj.symm
  let E_K := EmbeddingScheme.reembed ρ Set.univ
  have hstep_adj_fst : ∀ q : K.Dart × Bool, K.Adj (E_K.faceStep q).1.snd q.1.fst := by
    rintro ⟨d, _ | _⟩
    · simp only [E_K, EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false]
      set d₁ := ρ.rot⁻¹ d.symm
      have hf1 : ρ.facePerm d₁.symm = d.symm := by
        rw [RotationMap.facePerm_apply, Dart.symm_symm]; exact ρ.rot.apply_symm_apply d.symm
      have hf3 := hfp3 d₁.symm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, hf1]
        at hf3
      have hsnd : (ρ.facePerm d.symm).snd = d₁.snd := by
        have h := ρ.fst_facePerm (ρ.facePerm d.symm)
        rw [hf3] at h; exact h.symm
      have hadj := (ρ.facePerm d.symm).adj
      rw [ρ.fst_facePerm d.symm, hsnd] at hadj
      exact hadj.symm
    · simp only [E_K, EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true]
      have hf3 := hfp3 d
      have hsnd : (ρ.facePerm (ρ.facePerm d)).snd = d.fst := by
        have h := ρ.fst_facePerm (ρ.facePerm (ρ.facePerm d))
        change ((ρ.facePerm^[3]) d).fst = (ρ.facePerm (ρ.facePerm d)).snd at h
        rw [hfp3 d] at h; exact h.symm
      have hadj := (ρ.facePerm (ρ.facePerm d)).adj
      rw [ρ.fst_facePerm (ρ.facePerm d), hsnd] at hadj
      exact hadj
  have htwo_ne : ∀ q : K.Dart × Bool, (E_K.faceStep (E_K.faceStep q)).1.snd ≠ q.1.fst := by
    rintro ⟨d, _ | _⟩
    · have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot⁻¹ d.symm)).mpr
        (Set.mem_univ _)
      set d₁ := ρ.rot⁻¹ d.symm
      have hq1 : E_K.faceStep (d, false) = (d₁, true) := by
        rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
          EmbeddingScheme.signedRot_false, show ρ.rot⁻¹ d.symm = d₁ from rfl, hs1]
        rfl
      rw [hq1]
      simp only [E_K, EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true]
      have hf1 : ρ.facePerm d₁.symm = d.symm := by
        rw [RotationMap.facePerm_apply, Dart.symm_symm]; exact ρ.rot.apply_symm_apply d.symm
      have hf3 := hfp3 d₁.symm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, hf1]
        at hf3
      have hinv : ρ.rot⁻¹ d₁.symm = (ρ.facePerm d.symm).symm :=
        ρ.rot.injective (by
          rw [show ρ.rot (ρ.rot⁻¹ d₁.symm) = d₁.symm from ρ.rot.right_inv d₁.symm,
            ← RotationMap.facePerm_apply, hf3])
      have hinv_snd : (ρ.rot⁻¹ d₁.symm).snd = d.fst := by
        rw [hinv]; exact ρ.fst_facePerm d.symm
      intro heq
      refine rot_ne_rot_inv_of_deg_ge_three ρ (by rw [hdeg4]; decide) (d := d₁.symm) ?_
      exact Dart.ext _ _ (Prod.ext ((ρ.fst_rot _).trans (ρ.fst_rot_inv _).symm)
        (heq.trans hinv_snd.symm))
    · have hs1 := (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ (ρ.rot d.symm)).mpr
        (Set.mem_univ _)
      set d₁ := ρ.rot d.symm
      have hq1 : E_K.faceStep (d, true) = (d₁, false) := by
        rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
          EmbeddingScheme.signedRot_true, show ρ.rot d.symm = d₁ from rfl, hs1]
        rfl
      rw [hq1]
      simp only [E_K, EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false]
      have hrot_snd : (ρ.rot d₁.symm).snd = d.fst := by
        have h := ρ.fst_facePerm (ρ.facePerm (ρ.facePerm d))
        change ((ρ.facePerm^[3]) d).fst = _ at h
        rw [hfp3 d] at h
        have h2 : ρ.facePerm (ρ.facePerm d) = ρ.rot d₁.symm := rfl
        rw [h2] at h; exact h.symm
      intro heq
      refine rot_ne_rot_inv_of_deg_ge_three ρ (by rw [hdeg4]; decide) (d := d₁.symm) ?_
      exact Dart.ext _ _ (Prod.ext ((ρ.fst_rot _).trans (ρ.fst_rot_inv _).symm)
        (hrot_snd.trans heq.symm))
  have hfin3_eq : ∀ a b c x : Fin 3, a ≠ b → b ≠ c → c ≠ a → x ≠ b → x ≠ c → x = a := by
    decide
  have hsix_distinct : ∀ (r : K.Dart × Bool) {i j : ℕ}, i < j → j < 6 →
      E_K.faceWalkVert r i ≠ E_K.faceWalkVert r j := by
    intro r i j hij hj6
    have hp_step : ∀ k : ℕ,
        triPart (E_K.faceWalkVert r k) ≠ triPart (E_K.faceWalkVert r (k + 1)) ∧
        triPart (E_K.faceWalkVert r (k + 1)) ≠ triPart (E_K.faceWalkVert r (k + 2)) ∧
        triPart (E_K.faceWalkVert r (k + 2)) ≠ triPart (E_K.faceWalkVert r k) := fun k ↦ by
      set qk := E_K.faceWalkState r k
      have hv0 : E_K.faceWalkVert r k = qk.1.fst := rfl
      have hv1 : E_K.faceWalkVert r (k + 1) = qk.1.snd := by
        change (E_K.faceWalkState r (k + 1)).1.fst = qk.1.snd
        rw [E_K.faceWalkState_succ]; exact E_K.fst_faceStep_fst qk
      have hv2 : E_K.faceWalkVert r (k + 2) = (E_K.faceStep qk).1.snd := by
        change (E_K.faceWalkState r (k + 2)).1.fst = _
        rw [show k + 2 = (k + 1) + 1 by omega, E_K.faceWalkState_succ, E_K.faceWalkState_succ]
        exact E_K.fst_faceStep_fst (E_K.faceStep qk)
      have hadj12 : K.Adj qk.1.snd (E_K.faceStep qk).1.snd := by
        have h := (E_K.faceStep qk).1.adj
        rwa [E_K.fst_faceStep_fst qk] at h
      rw [hv0, hv1, hv2]
      exact ⟨(completeTripartiteGraph_222_adj_iff_triPart _ _).mp qk.1.adj,
        (completeTripartiteGraph_222_adj_iff_triPart _ _).mp hadj12,
        (completeTripartiteGraph_222_adj_iff_triPart _ _).mp (hstep_adj_fst qk)⟩
    have hp_add3 : ∀ k : ℕ, triPart (E_K.faceWalkVert r (k + 3)) =
        triPart (E_K.faceWalkVert r k) := fun k ↦ by
      obtain ⟨h01, h12, h20⟩ := hp_step k
      obtain ⟨_, h23, h31⟩ := hp_step (k + 1)
      exact hfin3_eq _ _ _ _ h01 h12 h20 h31 h23.symm
    have hne_add3 : ∀ k : ℕ, E_K.faceWalkVert r (k + 3) ≠ E_K.faceWalkVert r k := fun k ↦ by
      have hv3 : E_K.faceWalkVert r (k + 3) =
          (E_K.faceStep (E_K.faceStep (E_K.faceWalkState r k))).1.snd := by
        change (E_K.faceWalkState r (k + 3)).1.fst = _
        rw [show k + 3 = (k + 2) + 1 by omega, E_K.faceWalkState_succ,
          show k + 2 = (k + 1) + 1 by omega, E_K.faceWalkState_succ, E_K.faceWalkState_succ]
        exact E_K.fst_faceStep_fst _
      rw [hv3]; exact htwo_ne (E_K.faceWalkState r k)
    rcases (show j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 by omega) with
        hd | hd | hd | hd | hd
    · rw [show j = i + 1 by omega]; exact fun h ↦ (hp_step i).1 (congrArg triPart h)
    · rw [show j = i + 2 by omega]; exact fun h ↦ (hp_step i).2.2 (congrArg triPart h).symm
    · rw [show j = i + 3 by omega]; exact (hne_add3 i).symm
    · rw [show j = (i + 1) + 3 by omega]
      exact fun h ↦ (hp_step i).1 ((congrArg triPart h).trans (hp_add3 (i + 1)))
    · rw [show j = (i + 2) + 3 by omega]
      exact fun h ↦ (hp_step i).2.2 (((congrArg triPart h).trans (hp_add3 (i + 2))).symm)
  have hge6 : ∀ r : K.Dart × Bool, 6 ≤ E_K.faceWalkLen r := fun r ↦ by
    by_contra hlt
    have hpos := E_K.faceWalkLen_pos r
    have hper : E_K.faceWalkVert r (E_K.faceWalkLen r) = E_K.faceWalkVert r 0 := by
      change ((E_K.faceStep ^ E_K.faceWalkLen r) r).1.fst = r.1.fst
      rw [Perm.coe_pow, show E_K.faceWalkLen r = Function.minimalPeriod E_K.faceStep r from rfl,
        Function.iterate_minimalPeriod]
    exact hsix_distinct r hpos (by omega) hper.symm
  have hdir := natCard_allTwisted_dirFace hni ρ hρ
  rw [finrank_range_laplacianZMod2_completeTripartiteGraph_222, hcardV] at hdir
  have hcardD' : Fintype.card (completeTripartiteGraph 2 2 2).Dart = 24 := hcardD
  have hlen6 := eq_const_orbitLen_of_sum ρ hge6 (by rw [hcardD']; omega)
  intro r
  have hcyc : E_K.IsFacialCycle r := by
    rw [EmbeddingScheme.isFacialCycle_def]
    refine ⟨by rw [hlen6 r]; decide, fun i j hij ↦ ?_⟩
    dsimp only at hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hsix_distinct r hlt (hlen6 r ▸ j.2))
    · exact Fin.ext heq
    · exact absurd hij.symm (hsix_distinct r hgt (hlen6 r ▸ i.2))
  refine ⟨hcyc.isEdgeSimpleFace, fun i₁ i₂ hne ↦ ?_⟩
  set r₁ := E_K.faceWalkState r i₁.1
  set r₂ := E_K.faceWalkState r i₂.1
  have hsnd_eq : ∀ i : Fin (E_K.faceWalkLen r),
      (E_K.faceWalkState r i.1).1.snd =
        E_K.faceWalkVert r ((i.1 + 1) % E_K.faceWalkLen r) := fun i ↦ by
    have h1 := E_K.fst_faceStep_fst (E_K.faceWalkState r i.1)
    rw [← E_K.faceWalkState_succ] at h1
    rw [← h1]
    change ((E_K.faceStep ^ (i.1 + 1)) r).1.fst =
      ((E_K.faceStep ^ ((i.1 + 1) % Function.minimalPeriod E_K.faceStep r)) r).1.fst
    rw [Perm.coe_pow, Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
  have hne_snd : r₁.1.snd ≠ r₂.1.snd := by
    rw [hsnd_eq i₁, hsnd_eq i₂]
    intro heq
    have hcyc_def := (EmbeddingScheme.isFacialCycle_def E_K r).mp hcyc
    have hinj := @hcyc_def.2
      ⟨(i₁.1 + 1) % E_K.faceWalkLen r, Nat.mod_lt _ (E_K.faceWalkLen_pos r)⟩
      ⟨(i₂.1 + 1) % E_K.faceWalkLen r, Nat.mod_lt _ (E_K.faceWalkLen_pos r)⟩ heq
    let a := i₁.1
    let b := i₂.1
    have hmod_eq : (a + 1) % (EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r =
        (b + 1) % (EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r :=
      congrArg Fin.val hinj
    have ha : a < 6 := hlen6 r ▸ i₁.2
    have hb : b < 6 := hlen6 r ▸ i₂.2
    have hab : a ≠ b := Fin.val_ne_of_ne hne
    rw [hlen6 r] at hmod_eq; omega
  by_cases hadj : K.Adj r₁.1.snd r₂.1.snd
  · exact Or.inl ⟨hne_snd, hadj⟩
  · refine Or.inr (Or.inr fun hcf ↦ hadj ?_)
    let cDart (q : K.Dart × Bool) : K.Dart := if q.2 then q.1 else ρ.facePerm⁻¹ q.1.symm
    have hcDart_face : ∀ q : K.Dart × Bool, ρ.faceOf (cDart q) = modelCornerFace ρ q := by
      rintro ⟨d, _ | _⟩
      · simp only [cDart, modelCornerFace, Bool.false_eq_true, ↓reduceIte]
        have h := ρ.faceOf_facePerm (ρ.facePerm⁻¹ d.symm)
        rw [show ρ.facePerm (ρ.facePerm⁻¹ d.symm) = d.symm from ρ.facePerm.right_inv d.symm] at h
        exact h.symm
      · rfl
    have hcDart_snd : ∀ q : K.Dart × Bool, (cDart q).snd = q.1.snd := by
      rintro ⟨d, _ | _⟩
      · simp only [cDart, Bool.false_eq_true, ↓reduceIte]
        have h := ρ.fst_facePerm (ρ.facePerm⁻¹ d.symm)
        rw [show ρ.facePerm (ρ.facePerm⁻¹ d.symm) = d.symm from ρ.facePerm.right_inv d.symm] at h
        exact h.symm
      · rfl
    rw [← hcDart_snd r₁, ← hcDart_snd r₂]
    exact htri_adj (cDart r₁) (cDart r₂)
      ((hcDart_face r₁).trans (hcf.trans (hcDart_face r₂).symm))
      (by rwa [hcDart_snd, hcDart_snd])

/-- **Lemma `lemma:K222strong`**: if `twistedSubgraph hM h3 T` is isomorphic to $K_{2,2,2}$, then
`EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_completeTripartiteGraph_222 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeTripartiteGraph 2 2 2)) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_isStrongSphericalTarget hM h3 hcubic T hIso
    isStrongSphericalTarget_completeTripartiteGraph_222

end Papers.arxiv_2407_17972
