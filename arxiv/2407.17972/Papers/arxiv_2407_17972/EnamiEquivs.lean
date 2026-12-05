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

public import Papers.arxiv_2407_17972.FirstReturnBridge
public import Papers.arxiv_2407_17972.EnamiClassification

/-!
# Enami's Classification Equivalences and Adjacent Twisted Edges in a Face

Formalizes Theorem 4 and the adjacent-twisted-edges obstruction from Section 2.2 of
Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean axioms:

1. **Enami's classification (`enami_projective_equiv`, `enami_torus_equiv`,
   `enami_kleinBottle_equiv`)**: explicit bijections between equivalence classes of embeddings of
   a finite 3-connected cubic planar graph on the projective plane, torus, and Klein bottle and the
   corresponding dual subgraph families.
2. **Adjacent twisted edges in a face (`not_isStrong_reembed_of_two_adjacent_twisted_in_face`)**:
   if a planar face has exactly two twisted edges in its boundary and they share a vertex, then the
   re-embedding is not strong.

## Main declarations

* `Papers.«arxiv-2407.17972».reembed_isOnProjectivePlane_iff_isEnamiProjective`,
  `Papers.«arxiv-2407.17972».reembed_isOnTorus_iff_isEnamiTorus`,
  `Papers.«arxiv-2407.17972».reembed_isOnKleinBottle_iff_isEnamiKleinBottle`,
  `Papers.«arxiv-2407.17972».enamiReembedEquiv`,
  `Papers.«arxiv-2407.17972».enami_projective_equiv`,
  `Papers.«arxiv-2407.17972».enami_torus_equiv`,
  `Papers.«arxiv-2407.17972».enami_kleinBottle_equiv`.
* `Papers.«arxiv-2407.17972».not_isStrong_reembed_of_two_adjacent_twisted_in_face`.

## Source correspondence

* `main_final.tex`: Theorem 4 (`L136-144`), Lemma 6 (`L168-171`).
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Enami's Classification of Non-Negative Euler Characteristic Embeddings -/

private lemma reembed_iff_enami_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {P : Prop} {Q : (dualGraph M).Subgraph → Prop}
    {R : ∀ [Fintype (twistedSubgraph hM h3 T).verts]
      [DecidableEq (twistedSubgraph hM h3 T).verts]
      [DecidableRel (twistedSubgraph hM h3 T).coe.Adj], Prop}
    (h1 : ∀ [Fintype (twistedSubgraph hM h3 T).verts]
      [DecidableEq (twistedSubgraph hM h3 T).verts]
      [DecidableRel (twistedSubgraph hM h3 T).coe.Adj], P ↔ R)
    (h2 : ∀ [Fintype (twistedSubgraph hM h3 T).verts]
      [DecidableEq (twistedSubgraph hM h3 T).verts]
      [DecidableRel (twistedSubgraph hM h3 T).coe.Adj],
      Q (twistedSubgraph hM h3 T) ↔
        (∀ v : (twistedSubgraph hM h3 T).verts,
          ∃ w : (twistedSubgraph hM h3 T).verts, (twistedSubgraph hM h3 T).coe.Adj v w) ∧ R) :
    P ↔ Q (twistedSubgraph hM h3 T) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Fintype (twistedSubgraph hM h3 T).verts := Fintype.ofFinite _
  rw [h1, h2]
  exact ⟨fun h ↦ ⟨twistedSubgraph_no_isolated hM h3 T, h⟩, fun h ↦ h.2⟩

/-- A re-embedding `EmbeddingScheme.reembed M T` lies on the projective plane iff its dual twisted
subgraph `twistedSubgraph hM h3 T` belongs to `Subgraph.IsEnamiProjective`. -/
theorem reembed_isOnProjectivePlane_iff_isEnamiProjective {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnProjectivePlane ↔
      Subgraph.IsEnamiProjective (twistedSubgraph hM h3 T) :=
  reembed_iff_enami_aux hM h3 T (reembed_isOnProjectivePlane_iff_laplacianZMod2 hM h3 T)
    (fun [Fintype _] [DecidableEq _] [DecidableRel _] ↦
      isEnamiProjective_iff_laplacianZMod2 (isWagnerPlanar_dualGraph hM h3)
        (twistedSubgraph hM h3 T))

/-- A re-embedding `EmbeddingScheme.reembed M T` lies on the torus iff its dual twisted subgraph
`twistedSubgraph hM h3 T` belongs to `Subgraph.IsEnamiTorus`. -/
theorem reembed_isOnTorus_iff_isEnamiTorus {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnTorus ↔
      Subgraph.IsEnamiTorus (twistedSubgraph hM h3 T) :=
  reembed_iff_enami_aux hM h3 T (reembed_isOnTorus_iff_laplacianZMod2 hM h3 T)
    (fun [Fintype _] [DecidableEq _] [DecidableRel _] ↦
      isEnamiTorus_iff_laplacianZMod2 (isWagnerPlanar_dualGraph hM h3) (twistedSubgraph hM h3 T))

/-- A re-embedding `EmbeddingScheme.reembed M T` lies on the Klein bottle iff its dual twisted
subgraph `twistedSubgraph hM h3 T` belongs to `Subgraph.IsEnamiKleinBottle`. -/
theorem reembed_isOnKleinBottle_iff_isEnamiKleinBottle {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnKleinBottle ↔
      Subgraph.IsEnamiKleinBottle (twistedSubgraph hM h3 T) :=
  reembed_iff_enami_aux hM h3 T (reembed_isOnKleinBottle_iff_laplacianZMod2 hM h3 T)
    (fun [Fintype _] [DecidableEq _] [DecidableRel _] ↦
      isEnamiKleinBottle_iff_laplacianZMod2 (isWagnerPlanar_dualGraph hM h3)
        (twistedSubgraph hM h3 T))

/-- Canonical equivalence between embedding-scheme equivalence classes of a finite cubic
3-connected planar graph and subgraphs of `dualGraph M` without isolated vertices. -/
noncomputable def enamiReembedEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    EmbeddingScheme.EquivClass G ≃
      {H : (dualGraph M).Subgraph // ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w} :=
  (EmbeddingScheme.cubicReembedEquiv hcubic M).symm.trans (twistedEdgesEquivSubgraph hM h3)

theorem enamiReembedEquiv_symm_isStrong_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3)
    (H : {H : (dualGraph M).Subgraph // ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w}) :
    ((enamiReembedEquiv hM h3 hcubic).symm H).IsStrong ↔
      (EmbeddingScheme.reembed M ((twistedEdgesEquivSubgraph hM h3).symm H).1).IsStrong := by
  change (EmbeddingScheme.cubicReembedEquiv hcubic M
    ((twistedEdgesEquivSubgraph hM h3).symm H)).IsStrong ↔ _
  rw [EmbeddingScheme.cubicReembedEquiv_apply, EmbeddingScheme.EquivClass.isStrong_mk]

theorem enamiReembedEquiv_isStrong_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (q : EmbeddingScheme.EquivClass G) :
    q.IsStrong ↔ (EmbeddingScheme.reembed M
      ((twistedEdgesEquivSubgraph hM h3).symm (enamiReembedEquiv hM h3 hcubic q)).1).IsStrong := by
  rw [← enamiReembedEquiv_symm_isStrong_iff hM h3 hcubic,
    (enamiReembedEquiv hM h3 hcubic).symm_apply_apply q]

private noncomputable def enamiSurfaceEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) {P : EmbeddingScheme.EquivClass G → Prop}
    {P₀ : EmbeddingScheme G → Prop} {Q : (dualGraph M).Subgraph → Prop}
    (hP : ∀ E : EmbeddingScheme G, P (Quotient.mk (EmbeddingScheme.equivSetoid G) E) ↔ P₀ E)
    (hiff : ∀ T : Set (Sym2 V), P₀ (EmbeddingScheme.reembed M T) ↔ Q (twistedSubgraph hM h3 T))
    (hni : ∀ H : (dualGraph M).Subgraph, Q H → ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) :
    {q : EmbeddingScheme.EquivClass G // P q} ≃ {H : (dualGraph M).Subgraph // Q H} where
  toFun q := ⟨(enamiReembedEquiv hM h3 hcubic q.1).1, by
    obtain ⟨T, hT⟩ := (EmbeddingScheme.cubicReembedEquiv hcubic M).surjective q.1
    have hq := q.2; rw [← hT, EmbeddingScheme.cubicReembedEquiv_apply, hP] at hq
    have heq : (enamiReembedEquiv hM h3 hcubic q.1).1 = twistedSubgraph hM h3 T.1 := by
      rw [← hT, enamiReembedEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
        twistedEdgesEquivSubgraph_apply]
    exact heq ▸ (hiff T.1).mp hq⟩
  invFun H := ⟨(enamiReembedEquiv hM h3 hcubic).symm ⟨H.1, hni H.1 H.2⟩, by
    set T := (twistedEdgesEquivSubgraph hM h3).symm ⟨H.1, hni H.1 H.2⟩
    have htw : twistedSubgraph hM h3 T.1 = H.1 :=
      congrArg Subtype.val ((twistedEdgesEquivSubgraph hM h3).apply_symm_apply _)
    change P (EmbeddingScheme.cubicReembedEquiv hcubic M T)
    rw [EmbeddingScheme.cubicReembedEquiv_apply, hP, hiff T.1, htw]; exact H.2⟩
  left_inv q := Subtype.ext ((enamiReembedEquiv hM h3 hcubic).symm_apply_apply q.1)
  right_inv H := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((enamiReembedEquiv hM h3 hcubic).apply_symm_apply ⟨H.1, hni H.1 H.2⟩)

/-- Enami's projective-plane correspondence for a finite 3-connected cubic planar graph. -/
noncomputable def enami_projective_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsEnamiProjective H} :=
  enamiSurfaceEquiv hM h3 hcubic EmbeddingScheme.EquivClass.isOnProjectivePlane_mk
    (reembed_isOnProjectivePlane_iff_isEnamiProjective hM h3) (fun _ h ↦ h.no_isolated)

/-- Enami's torus correspondence for a finite 3-connected cubic planar graph. -/
noncomputable def enami_torus_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnTorus} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsEnamiTorus H} :=
  enamiSurfaceEquiv hM h3 hcubic EmbeddingScheme.EquivClass.isOnTorus_mk
    (reembed_isOnTorus_iff_isEnamiTorus hM h3) (fun _ h ↦ h.no_isolated)

/-- Enami's Klein-bottle correspondence for a finite 3-connected cubic planar graph. -/
noncomputable def enami_kleinBottle_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle} ≃
      {H : (dualGraph M).Subgraph // Subgraph.IsEnamiKleinBottle H} :=
  enamiSurfaceEquiv hM h3 hcubic EmbeddingScheme.EquivClass.isOnKleinBottle_mk
    (reembed_isOnKleinBottle_iff_isEnamiKleinBottle hM h3) (fun _ h ↦ h.no_isolated)

/-- Canonical `planarDualGraph` version of `enami_projective_equiv`. -/
noncomputable def enami_projective_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnProjectivePlane} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsEnamiProjective H} :=
  enami_projective_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

/-- Canonical `planarDualGraph` version of `enami_torus_equiv`. -/
noncomputable def enami_torus_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnTorus} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsEnamiTorus H} :=
  enami_torus_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

/-- Canonical `planarDualGraph` version of `enami_kleinBottle_equiv`. -/
noncomputable def enami_kleinBottle_equiv_planar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3)
    (hplan : G.IsWagnerPlanar) :
    {q : EmbeddingScheme.EquivClass G // q.IsOnKleinBottle} ≃
      {H : (planarDualGraph h3 hplan).Subgraph // Subgraph.IsEnamiKleinBottle H} :=
  enami_kleinBottle_equiv (planarRotMap_isSpherical h3 hplan) h3 hcubic

theorem enami_projective_equiv_symm_isStrong_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3)
    (H : {H : (dualGraph M).Subgraph // Subgraph.IsEnamiProjective H}) :
    ((enami_projective_equiv hM h3 hcubic).symm H).1.IsStrong ↔
      (EmbeddingScheme.reembed M ((twistedEdgesEquivSubgraph hM h3).symm
        ⟨H.1, H.2.no_isolated⟩).1).IsStrong :=
  enamiReembedEquiv_symm_isStrong_iff hM h3 hcubic ⟨H.1, H.2.no_isolated⟩

theorem enami_torus_equiv_symm_isStrong_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3)
    (H : {H : (dualGraph M).Subgraph // Subgraph.IsEnamiTorus H}) :
    ((enami_torus_equiv hM h3 hcubic).symm H).1.IsStrong ↔
      (EmbeddingScheme.reembed M ((twistedEdgesEquivSubgraph hM h3).symm
        ⟨H.1, H.2.no_isolated⟩).1).IsStrong :=
  enamiReembedEquiv_symm_isStrong_iff hM h3 hcubic ⟨H.1, H.2.no_isolated⟩

theorem enami_kleinBottle_equiv_symm_isStrong_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3)
    (H : {H : (dualGraph M).Subgraph // Subgraph.IsEnamiKleinBottle H}) :
    ((enami_kleinBottle_equiv hM h3 hcubic).symm H).1.IsStrong ↔
      (EmbeddingScheme.reembed M ((twistedEdgesEquivSubgraph hM h3).symm
        ⟨H.1, H.2.no_isolated⟩).1).IsStrong :=
  enamiReembedEquiv_symm_isStrong_iff hM h3 hcubic ⟨H.1, H.2.no_isolated⟩

/-! ### 2. Adjacent Twisted Edges in a Planar Face -/

private lemma rot_ne_rot_inv_of_three_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) {d : G.Dart} (hdeg : 3 ≤ G.degree d.fst) :
    M.rot d ≠ M.rot⁻¹ d := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  intro h
  have hsq : M.rot (M.rot d) = d := by rw [h, Perm.inv_def, M.rot.apply_symm_apply]
  have horb : ∀ n : ℕ, (M.rot^[n]) d = d ∨ (M.rot^[n]) d = M.rot d := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk <;> rw [hk] <;> [exact Or.inr rfl; exact Or.inl hsq]
  have hsub : G.neighborFinset d.fst ⊆ {d.snd, (M.rot d).snd} := fun w hw ↦ by
    let dw : G.Dart := ⟨(d.fst, w), (G.mem_neighborFinset d.fst w).mp hw⟩
    obtain ⟨n, hn⟩ := (M.sameCycle_rot (show d.fst = dw.fst from rfl)).exists_nat_pow_eq
    rw [Perm.coe_pow] at hn
    rcases horb n with h0 | h1
    · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun x : G.Dart ↦ x.snd) (hn.symm.trans h0)))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (congrArg (fun x : G.Dart ↦ x.snd) (hn.symm.trans h1)))
  have hcard := (G.card_neighborFinset_eq_degree d.fst).symm ▸ Finset.card_le_card hsub
  have hle2 : ({d.snd, (M.rot d).snd} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

private lemma reembed_faceStep_iterate_true_of_not_mem {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (T : Set (Sym2 V)) (d : G.Dart) :
    ∀ {k : ℕ}, (∀ j : ℕ, 0 < j → j < k → ((M.facePerm^[j]) d).edge ∉ T) →
      ∀ j : ℕ, j < k →
        ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, true) = ((M.facePerm^[j]) d, true)
  | _, _, 0, _ => rfl
  | k, hmin, j + 1, hj => by
    rw [Function.iterate_succ_apply',
      reembed_faceStep_iterate_true_of_not_mem M T d hmin j (by omega),
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
      EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
      (Function.iterate_succ_apply' M.facePerm j d).symm,
      (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr (hmin (j + 1) (by omega) hj)]
    rfl

/-- If a planar face `f` of `M` contains exactly two twisted edges `e₁ ≠ e₂` in its boundary and
they share a vertex `v`, then `EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_reembed_of_two_adjacent_twisted_in_face {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    {T : Set (Sym2 V)} {f : M.Face} {e₁ e₂ : Sym2 V} {v : V}
    (he₁_face : M.edgeInFace f e₁) (he₂_face : M.edgeInFace f e₂) (hne : e₁ ≠ e₂)
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (he₁_T : e₁ ∈ T) (he₂_T : e₂ ∈ T)
    (honly : ∀ e : Sym2 V, M.edgeInFace f e → e ∈ T → e = e₁ ∨ e = e₂) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨d₁, hd₁f, hd₁e⟩ := he₁_face; obtain ⟨d₂, hd₂f, hd₂e⟩ := he₂_face
  have h2 := isVertexConnected_two_of_three h3
  have hsc12 : M.facePerm.SameCycle d₁ d₂ := M.faceOf_eq_iff.mp (hd₁f.trans hd₂f.symm)
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hne (hd₁e ▸ hd₂e ▸ congrArg Dart.edge h)
  have hmem₁ : d₁.fst = v ∨ d₁.snd = v := by
    rw [← hd₁e] at hv₁
    exact (Sym2.mem_iff.mp hv₁).imp Eq.symm Eq.symm
  have hmem₂ : d₂.fst = v ∨ d₂.snd = v := by
    rw [← hd₂e] at hv₂
    exact (Sym2.mem_iff.mp hv₂).imp Eq.symm Eq.symm
  obtain ⟨a, b, haf, hbf, hfp, hasnd, hbfst, haT, honly_ab⟩ :
      ∃ a b : G.Dart, M.faceOf a = f ∧ M.faceOf b = f ∧ M.facePerm a = b ∧
        a.snd = v ∧ b.fst = v ∧ a.edge ∈ T ∧
        ∀ e : Sym2 V, M.edgeInFace f e → e ∈ T → e = a.edge ∨ e = b.edge := by
    rcases hmem₁ with h1f | h1s <;> rcases hmem₂ with h2f | h2s
    · exact (hd_ne (hM.not_sameCycle_facePerm_of_twoConnected h2 (h1f.trans h2f.symm) hsc12)).elim
    · have hfp := hM.not_sameCycle_facePerm_of_twoConnected h2
        ((M.fst_facePerm d₂).trans (h2s.trans h1f.symm))
        (Perm.SameCycle.trans ⟨-1, by simp⟩ hsc12.symm)
      exact ⟨d₂, d₁, hd₂f, hd₁f, hfp, h2s, h1f, hd₂e.symm ▸ he₂_T, fun e he heT ↦ by
        rcases honly e he heT with rfl | rfl <;> [exact Or.inr hd₁e.symm; exact Or.inl hd₂e.symm]⟩
    · have hfp := hM.not_sameCycle_facePerm_of_twoConnected h2
        ((M.fst_facePerm d₁).trans (h1s.trans h2f.symm)) (Perm.SameCycle.trans ⟨-1, by simp⟩ hsc12)
      exact ⟨d₁, d₂, hd₁f, hd₂f, hfp, h1s, h2f, hd₁e.symm ▸ he₁_T, fun e he heT ↦ by
        rcases honly e he heT with rfl | rfl <;> [exact Or.inl hd₁e.symm; exact Or.inr hd₂e.symm]⟩
    · exact (hd_ne (M.facePerm.injective (hM.not_sameCycle_facePerm_of_twoConnected h2
        ((M.fst_facePerm d₁).trans (h1s.trans (h2s.symm.trans (M.fst_facePerm d₂).symm)))
        ((Perm.SameCycle.trans ⟨-1, by simp⟩ hsc12).trans ⟨1, by simp⟩)))).elim
  set L := Function.minimalPeriod M.facePerm b
  have hLge3 : 3 ≤ L := by
    have h4 := h3.four_le_natCard_of_three
    dsimp only [L]; rw [← M.faceCycle_length b]
    exact (hM.isCycle_faceCycle h2 (by omega) b).three_le_length
  have hLm1 : (M.facePerm^[L - 1]) b = a := M.facePerm.injective <| by
    rw [← Function.iterate_succ_apply' M.facePerm (L - 1) b, Nat.succ_eq_add_one,
      show L - 1 + 1 = L by omega, Function.iterate_minimalPeriod, hfp]
  have hnotT : ∀ j : ℕ, 0 < j → j < L - 1 → ((M.facePerm^[j]) b).edge ∉ T := fun j hj0 hjlt hm ↦ by
    have hf_eq : M.faceOf ((M.facePerm^[j]) b) = f := hbf ▸ M.faceOf_facePerm_iterate j b
    rcases honly_ab _ ⟨_, hf_eq, rfl⟩ hm with h_a | h_b
    · rcases (dart_edge_eq_iff ((M.facePerm^[j]) b) a).mp h_a with hEq | hEq
      · rw [← hLm1] at hEq
        have := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := b)
          (by change j < L; omega) (by change L - 1 < L; omega) hEq; omega
      · exact hM.faceOf_ne_faceOf_symm h3 a (haf.trans (hf_eq.symm.trans (hEq ▸ rfl)))
    · rcases (dart_edge_eq_iff ((M.facePerm^[j]) b) b).mp h_b with hEq | hEq
      · have := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := b)
          (by change j < L; omega) (by change 0 < L; omega) hEq; omega
      · exact hM.faceOf_ne_faceOf_symm h3 b (hbf.trans (hf_eq.symm.trans (hEq ▸ rfl)))
  set E := EmbeddingScheme.reembed M T
  have hlt := reembed_faceStep_iterate_true_of_not_mem M T b hnotT
  have hstep_Lm1 : (E.faceStep^[L - 1]) (b, true) = (a, false) := by
    rw [show L - 1 = (L - 2) + 1 by omega, Function.iterate_succ_apply', hlt (L - 2) (by omega),
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
      EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
      (Function.iterate_succ_apply' M.facePerm (L - 2) b).symm,
      Nat.succ_eq_add_one, show L - 2 + 1 = L - 1 by omega, hLm1,
      (EmbeddingScheme.reembed_sig_eq_false_iff M T a).mpr haT]; rfl
  have hstep_L : (E.faceStep^[L]) (b, true) =
      (M.rot⁻¹ a.symm, false == E.sig (M.rot⁻¹ a.symm)) := by
    rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply', hstep_Lm1,
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_false,
      EmbeddingScheme.reembed_rotMap]
  have hlen_gt : L < E.faceWalkLen (b, true) := by
    by_contra hle; have hm_pos := E.faceWalkLen_pos (b, true)
    have hperE : (E.faceStep^[E.faceWalkLen (b, true)]) (b, true) = (b, true) :=
      Function.iterate_minimalPeriod
    rcases lt_or_eq_of_le (Nat.le_of_not_gt hle) with hm_lt | hm_eq
    · by_cases hm1 : E.faceWalkLen (b, true) < L - 1
      · rw [hlt _ hm1] at hperE
        have := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := b)
          (by change E.faceWalkLen (b, true) < L; omega) (by change 0 < L; omega)
          (congrArg Prod.fst hperE); omega
      · rw [show E.faceWalkLen (b, true) = L - 1 by omega, hstep_Lm1] at hperE
        exact Bool.noConfusion (congrArg Prod.snd hperE)
    · rw [hm_eq, hstep_L] at hperE
      have hrot_b := M.rot.eq_symm_apply.mp (congrArg Prod.fst hperE).symm
      have hrot_inv_b : M.rot⁻¹ b = a.symm := by
        rw [Perm.inv_def]; exact M.rot.symm_apply_eq.mpr (by rw [← M.facePerm_apply, hfp])
      exact rot_ne_rot_inv_of_three_le_degree M (hbfst ▸ h3.three_le_degree_of_three v)
        (hrot_b.trans hrot_inv_b.symm)
  intro hstrong; obtain ⟨_, hinj⟩ := hstrong (b, true)
  have hvert0 : E.faceWalkVert (b, true) 0 = v := by
    change ((E.faceStep ^ 0) (b, true)).1.fst = v
    rw [pow_zero, Perm.one_apply]
    exact hbfst
  have hvertL : E.faceWalkVert (b, true) L = v := by
    change ((E.faceStep ^ L) (b, true)).1.fst = v
    rw [Perm.coe_pow, hstep_L, M.fst_rot_inv]; exact hasnd
  have h0L := congrArg Fin.val
    (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L, hlen_gt⟩) (hvert0.trans hvertL.symm))
  exact (show (0 : ℕ) ≠ L by omega) h0L

end Papers.arxiv_2407_17972
