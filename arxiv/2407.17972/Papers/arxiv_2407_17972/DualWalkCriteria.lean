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

public import Papers.arxiv_2407_17972.DualFacialWalks
public import Papers.arxiv_2407_17972.EnamiEquivs
public import Papers.arxiv_2407_17972.TargetInvariants

import PaperLib.Combinatorics.GraphMinor.PlanarAccessMap
import Mathlib.Tactic.FinCases

/-!
# Dual Walk Criteria for Strong Re-Embeddings

Formalizes the remainder of Section 3.1 of Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean
axioms:

1. **Dual corner sector faces and visited edges (`dualCornerSectorFace`,
   `dualCornerVisitedEdges`)**:
   finite-set and face-corner descriptions of visited edges and sector-face compatibility across
   components (`dualCornerSectorFace_eq_of_mem_visitedEdges`).
2. **Edge-simplicity, bridges, degree-1, and $K_{1,1,m}$ obstructions**:
   * `not_isStrong_of_not_isEdgeSimpleFace_dualSubgraph` (Proposition 11).
   * `not_isStrong_of_isBridge_twistedSubgraph` (Corollary 12).
   * `not_isStrong_of_degree_one_or_K11m` (Lemma 13).
3. **Strong re-embedding criterion and face-disjointness sufficient condition**:
   * `isStrong_reembed_iff_visitedEdges_pairwiseDisjoint`,
     `isStrong_reembed_iff_dualFacialWalk_pairwiseDisjoint` (Theorem 14).
   * `isStrong_reembed_of_distinct_sectorFaces` (Remark 15).

## Main declarations

* `Papers.«arxiv-2407.17972».dualCornerSectorFace`,
  `Papers.«arxiv-2407.17972».dualCornerVisitedEdges`,
  `Papers.«arxiv-2407.17972».dualCornerSectorFace_eq_of_mem_visitedEdges`.
* `Papers.«arxiv-2407.17972».not_isStrong_of_not_isEdgeSimpleFace_dualSubgraph`,
  `Papers.«arxiv-2407.17972».not_isStrong_of_isBridge_twistedSubgraph`,
  `Papers.«arxiv-2407.17972».not_isStrong_of_degree_one_or_K11m`.
* `Papers.«arxiv-2407.17972».DualWalkVisitedPairwiseDisjoint`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_iff_visitedEdges_pairwiseDisjoint`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_iff_dualFacialWalk_pairwiseDisjoint`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_distinct_sectorFaces`.

## Source correspondence

* `main_final.tex`: Proposition 11 (`L296-300`), Corollary 12 (`L306-310`),
  Lemma 13 (`L319-323`), Theorem 14 (`L334-339`), Remark 15 (`L352-356`),
  `Figures/K11m.tex`.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Corner Sector Faces, Visited-Edge Sets, and Sector-Face Compatibility -/

section SectorFaceSec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
  (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))

/-- The face of `twistedSubgraphRotMap hM h3 T` in whose corner the dual facial-walk transition at
signed dart `q = (e, κ)` takes place. -/
@[expose] noncomputable def dualCornerSectorFace
    (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) : (twistedSubgraphRotMap hM h3 T).Face :=
  if q.2 then (twistedSubgraphRotMap hM h3 T).faceOf q.1
  else (twistedSubgraphRotMap hM h3 T).faceOf q.1.symm

theorem dualCornerSectorFace_def (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualCornerSectorFace hM h3 T q =
      if q.2 then (twistedSubgraphRotMap hM h3 T).faceOf q.1
      else (twistedSubgraphRotMap hM h3 T).faceOf q.1.symm := rfl

@[simp] theorem dualCornerSectorFace_true (d : (twistedSubgraph hM h3 T).coe.Dart) :
    dualCornerSectorFace hM h3 T (d, true) = (twistedSubgraphRotMap hM h3 T).faceOf d := rfl

@[simp] theorem dualCornerSectorFace_false (d : (twistedSubgraph hM h3 T).coe.Dart) :
    dualCornerSectorFace hM h3 T (d, false) = (twistedSubgraphRotMap hM h3 T).faceOf d.symm := rfl

theorem dualCornerSectorFace_eq_next (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualCornerSectorFace hM h3 T q =
      let q' := (dualSubgraphReembed hM h3 T).faceStep q
      if q.2 then (twistedSubgraphRotMap hM h3 T).faceOf q'.1
      else (twistedSubgraphRotMap hM h3 T).faceOf q'.1.symm := by
  rcases q with ⟨e, _ | _⟩
  · simp only [dualCornerSectorFace, Bool.false_eq_true, ↓reduceIte,
      EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap, EmbeddingScheme.signedRot_false]
    rw [← RotationMap.faceOf_facePerm _ (((twistedSubgraphRotMap hM h3 T).rot⁻¹ e.symm).symm),
      RotationMap.facePerm_apply, Dart.symm_symm]
    congr 1
    exact ((twistedSubgraphRotMap hM h3 T).rot.apply_symm_apply e.symm).symm
  · simp only [dualCornerSectorFace, ↓reduceIte, EmbeddingScheme.faceStep_apply,
      dualSubgraphReembed_rotMap, EmbeddingScheme.signedRot_true]
    rw [← RotationMap.faceOf_facePerm _ e, RotationMap.facePerm_apply]

/-- The finite set of non-subgraph dual edges visited around vertex `q.1.snd` along the dual
corner between `q.1.symm` and `(dualSubgraphReembed hM h3 T).faceStep q`. -/
noncomputable def dualCornerVisitedEdges
    (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) : Finset (Sym2 M.Face) :=
  let _ : DecidableEq (Sym2 M.Face) := Classical.decEq _
  let k := twistedFirstReturnSteps hM h3 T ((twistedStateEquiv hM h3 T).symm q)
  (Finset.Ioo 0 k).image fun j ↦
    (((EmbeddingScheme.signedRot (dualRotMap hM h3) q.2)^[j]) (subDartIncl q.1.symm)).edge

/-- Exact correspondence between `dualCornerVisitedEdges` and intermediate untwisted steps of
`EmbeddingScheme.reembed M T`. -/
theorem mem_dualCornerVisitedEdges_iff
    (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) (e : Sym2 M.Face) :
    e ∈ dualCornerVisitedEdges hM h3 T q ↔
      ∃ j : ℕ, 0 < j ∧
        j < twistedFirstReturnSteps hM h3 T ((twistedStateEquiv hM h3 T).symm q) ∧
        let p := ((EmbeddingScheme.reembed M T).faceStep^[j])
          ((twistedStateEquiv hM h3 T).symm q).1
        s(M.faceOf p.1, M.faceOf p.1.symm) = e := by
  classical
  let x := (twistedStateEquiv hM h3 T).symm q
  have hqx : twistedStateEquiv hM h3 T x = q := (twistedStateEquiv hM h3 T).apply_symm_apply q
  rcases hx : x with ⟨⟨d, κ⟩, hd⟩
  have hq_eq : q = twistedStateEquiv hM h3 T ⟨(d, κ), hd⟩ := hqx.symm.trans (by rw [hx])
  simp only [dualCornerVisitedEdges, Finset.mem_image, Finset.mem_Ioo]
  refine exists_congr fun j ↦ ?_; rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hjk ↦ ?_
  have hjk' : j < twistedFirstReturnSteps hM h3 T ⟨(d, κ), hd⟩ := hx ▸ hjk
  change _ ↔ let p := ((EmbeddingScheme.reembed M T).faceStep^[j]) x.1
    s(M.faceOf p.1, M.faceOf p.1.symm) = e
  rw [hx]
  cases κ
  · have hq0 : q = (twistedSubDart hM h3 hd, false) := hq_eq.trans rfl
    have hsub : subDartIncl (twistedSubDart hM h3 hd).symm = dualDartBij hM h3 d.symm := by simp
    have hstep := reembed_faceStep_iterate_false_lt hM h3 T hd hjk'
    rw [hq0, signedRot_false_eq]
    dsimp only
    rw [hsub, dualRotMap_rot_inv_iterate_dualDartBij, hstep]
    change (dualDartBij hM h3 (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm)).edge = e ↔
      s(M.faceOf ((((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).symm),
        M.faceOf (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm)) = e
    rw [dualDartBij_edge, Sym2.eq_swap]
  · have hq0 : q = (twistedSubDart hM h3 (d := d.symm) (by simpa using hd), true) :=
      hq_eq.trans rfl
    have hsub : subDartIncl (twistedSubDart hM h3 (d := d.symm) (by simpa using hd)).symm =
        dualDartBij hM h3 d := by simp
    have hstep := reembed_faceStep_iterate_true_lt hM h3 T hd hjk'
    rw [hq0, signedRot_true_eq]
    dsimp only
    rw [hsub, dualRotMap_rot_iterate_dualDartBij, hstep]; rfl

theorem mem_dualCornerVisitedEdges_iff_mem_visitedEdges
    (q : (twistedSubgraph hM h3 T).coe.Dart × Bool) (e : Sym2 M.Face) :
    e ∈ dualCornerVisitedEdges hM h3 T q ↔ e ∈ visitedEdges hM h3 T q := by
  classical
  simp only [dualCornerVisitedEdges, Finset.mem_image, Finset.mem_Ioo,
    mem_visitedEdges_iff, mem_visitedDualDarts_iff, ← dualReturnSteps_eq_twistedFirstReturnSteps]
  exact ⟨fun ⟨j, ⟨hj0, hjlt⟩, hjeq⟩ ↦ ⟨_, ⟨j, hj0, hjlt, rfl⟩, hjeq⟩,
    fun ⟨_, ⟨j, hj0, hjlt, hjd⟩, hde⟩ ↦ ⟨j, ⟨hj0, hjlt⟩, hjd ▸ hde⟩⟩

private lemma dart_eq_of_fst_eq_of_edge_eq {W : Type*} {K : SimpleGraph W} {d₁ d₂ : K.Dart}
    (hfst : d₁.fst = d₂.fst) (hedge : d₁.edge = d₂.edge) : d₁ = d₂ := by
  rcases dart_eq_or_eq_symm_of_edge_eq hedge with rfl | rfl
  · rfl
  · exact absurd hfst d₂.adj.ne.symm

private lemma visitedDualDarts_mem_edge_eq {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    {d₁ d₂ : (dualGraph M).Dart} (hd₁ : d₁ ∈ visitedDualDarts hM h3 T r₁)
    (hd₂ : d₂ ∈ visitedDualDarts hM h3 T r₂) (he : d₁.edge = d₂.edge) :
    (r₁.1.snd.1 = r₂.1.snd.1 ∧ d₁ = d₂) ∨ (r₁.1.snd.1 ≠ r₂.1.snd.1 ∧ d₂ = d₁.symm) := by
  have hf1 := visitedDualDarts_fst hM h3 T r₁ hd₁
  have hf2 := visitedDualDarts_fst hM h3 T r₂ hd₂
  by_cases hv : r₁.1.snd.1 = r₂.1.snd.1
  · exact Or.inl ⟨hv, dart_eq_of_fst_eq_of_edge_eq (hf1.trans (hv.trans hf2.symm)) he⟩
  · refine Or.inr ⟨hv, ?_⟩
    rcases dart_eq_or_eq_symm_of_edge_eq he.symm with h | h
    · exact absurd
        (hf1.symm.trans ((congrArg (fun x : (dualGraph M).Dart ↦ x.fst) h).symm.trans hf2)) hv
    · exact h

theorem not_mem_visitedEdges_both_of_adj {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hne : r₁.1.snd.1 ≠ r₂.1.snd.1)
    (hadj : (twistedSubgraph hM h3 T).Adj r₁.1.snd.1 r₂.1.snd.1) :
    List.Disjoint (visitedEdges hM h3 T r₁) (visitedEdges hM h3 T r₂) := by
  intro e he₁ he₂
  obtain ⟨d₁, hd₁, he1⟩ := (mem_visitedEdges_iff hM h3 T r₁ e).mp he₁
  obtain ⟨d₂, hd₂, he2⟩ := (mem_visitedEdges_iff hM h3 T r₂ e).mp he₂
  have hf1 := visitedDualDarts_fst hM h3 T r₁ hd₁
  have hf2 := visitedDualDarts_fst hM h3 T r₂ hd₂
  rcases dart_eq_or_eq_symm_of_edge_eq (he1.trans he2.symm) with hdeq | hsym
  · exact absurd
      (hf1.symm.trans ((congrArg (fun x : (dualGraph M).Dart ↦ x.fst) hdeq).trans hf2)) hne
  · have hsnd : d₁.snd = r₂.1.snd.1 := by rw [← d₁.fst_symm, hsym]; exact hf2
    have hadj' : (twistedSubgraph hM h3 T).Adj d₁.fst d₁.snd := by
      rw [hf1, hsnd]; exact hadj
    exact visitedEdges_not_mem_twistedSubgraph hM h3 T r₁ he₁ (he1 ▸ hadj')

private lemma iterate_perm_add_eq {α : Type*} (σ : Perm α) (a b : ℕ) (x y : α)
    (h : (σ^[a]) x = (σ^[b]) y) (hab : a ≤ b) : (σ^[b - a]) y = x := by
  have h1 := congrArg ((σ⁻¹ : Perm α)^[a]) h
  have hinv : ∀ (k : ℕ) (z : α), ((σ⁻¹ : Perm α)^[k]) ((σ^[k]) z) = z := fun k z ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact (congrArg ((σ⁻¹ : Perm α)^[k]) (σ.left_inv _)).trans ih
  rw [hinv] at h1
  have hsub : ∀ (k j : ℕ) (z : α), j ≤ k → ((σ⁻¹ : Perm α)^[j]) ((σ^[k]) z) = (σ^[k - j]) z := by
    intro k j z hjk; induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
      exact σ.left_inv _
  rw [hsub b a y hab] at h1; exact h1.symm

theorem not_mem_visitedEdges_both_of_same_vertex_eq_sign
    {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hsnd : r₁.1.snd = r₂.1.snd) (hsign : r₁.2 = r₂.2) (hne : r₁.1 ≠ r₂.1) :
    List.Disjoint (visitedEdges hM h3 T r₁) (visitedEdges hM h3 T r₂) := by
  intro e he₁ he₂
  obtain ⟨d₁, hd₁, he1⟩ := (mem_visitedEdges_iff hM h3 T r₁ e).mp he₁
  obtain ⟨d₂, hd₂, he2⟩ := (mem_visitedEdges_iff hM h3 T r₂ e).mp he₂
  have hd_eq : d₁ = d₂ := dart_eq_of_fst_eq_of_edge_eq
    ((visitedDualDarts_fst hM h3 T r₁ hd₁).trans
      ((congrArg Subtype.val hsnd).trans (visitedDualDarts_fst hM h3 T r₂ hd₂).symm))
    (he1.trans he2.symm)
  subst hd_eq
  obtain ⟨j₁, hj₁0, hj₁lt, hj₁⟩ := (mem_visitedDualDarts_iff hM h3 T r₁ d₁).mp hd₁
  obtain ⟨j₂, hj₂0, hj₂lt, hj₂⟩ := (mem_visitedDualDarts_iff hM h3 T r₂ d₁).mp hd₂
  rw [← hsign] at hj₂
  have hdiff_gen : ∀ σ : Perm (dualGraph M).Dart,
      EmbeddingScheme.signedRot (dualRotMap hM h3) r₁.2 = σ → False := fun σ hσ ↦ by
    rw [hσ] at hj₁ hj₂
    rcases le_total j₁ j₂ with h12 | h21
    · have hdiff := iterate_perm_add_eq σ j₁ j₂ _ _ (hj₁.trans hj₂.symm) h12
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact hne (Dart.symm_symm r₁.1 ▸ Dart.symm_symm r₂.1 ▸
          congrArg Dart.symm (subDartIncl_injective (by simpa using hdiff.symm)))
      · have hn := dualReturnSteps_not_adj_of_lt hM h3 T r₂ (j := j₂ - j₁) (by omega) (by omega)
        rw [← hsign, hσ, hdiff] at hn; exact hn r₁.1.symm.adj
    · have hdiff := iterate_perm_add_eq σ j₂ j₁ _ _ (hj₂.trans hj₁.symm) h21
      rcases eq_or_lt_of_le h21 with rfl | hlt
      · exact hne (Dart.symm_symm r₁.1 ▸ Dart.symm_symm r₂.1 ▸
          congrArg Dart.symm (subDartIncl_injective (by simpa using hdiff)))
      · have hn := dualReturnSteps_not_adj_of_lt hM h3 T r₁ (j := j₁ - j₂) (by omega) (by omega)
        rw [hσ, hdiff] at hn; exact hn r₂.1.symm.adj
  cases hb : r₁.2
  · exact hdiff_gen ((dualRotMap hM h3).rot⁻¹ : Perm _) (hb ▸ signedRot_false_eq (dualRotMap hM h3))
  · exact hdiff_gen (dualRotMap hM h3).rot (hb ▸ signedRot_true_eq (dualRotMap hM h3))

private lemma perm_iterate_inv_iterate {α : Type*} (σ : Perm α) (j : ℕ) (x : α) :
    (σ^[j]) (((σ⁻¹ : Perm α)^[j]) x) = x := by
  induction j with | zero => rfl | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact (congrArg (σ^[j]) (σ.right_inv _)).trans ih

private lemma perm_inv_iterate_sub_local {α : Type*} (σ : Perm α) (x : α) :
    ∀ k j : ℕ, j ≤ k → ((σ⁻¹ : Perm α)^[j]) ((σ^[k]) x) = (σ^[k - j]) x
  | _, 0, _ => by simp
  | k, j + 1, hjk => by
    rw [Function.iterate_succ_apply', perm_inv_iterate_sub_local σ x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact σ.left_inv _

private lemma faceOf_nextSubDart_visitedDualDarts [Finite M.Face]
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) {d : (dualGraph M).Dart}
    (hd : d ∈ visitedDualDarts hM h3 T r) :
    (twistedSubgraphRotMap hM h3 T).faceOf
      (nextSubDart (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T)
        (dualRotMap hM h3) d (by rw [visitedDualDarts_fst hM h3 T r hd]; exact r.1.snd.2)) =
      dualCornerSectorFace hM h3 T r := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  let H := twistedSubgraph hM h3 T
  let hni := twistedSubgraph_no_isolated hM h3 T
  let N := dualRotMap hM h3
  let ρ := twistedSubgraphRotMap hM h3 T
  obtain ⟨j, hj0, hjlt, rfl⟩ := (mem_visitedDualDarts_iff hM h3 T r d).mp hd
  rcases r with ⟨rd, hb⟩
  cases hb
  · have hfst_rd : (((EmbeddingScheme.signedRot N false)^[j]) (subDartIncl rd.symm)).fst ∈
        H.verts := by
      have hf := visitedDualDarts_fst hM h3 T (rd, false)
        ((mem_visitedDualDarts_iff hM h3 T (rd, false) _).mpr ⟨j, hj0, hjlt, rfl⟩)
      exact hf ▸ rd.symm.fst.2
    have hj_next : nextSubDart H hni N
        (((EmbeddingScheme.signedRot N false)^[j]) (subDartIncl rd.symm)) hfst_rd = rd.symm := by
      apply subDartIncl_injective
      refine (nextSubDart_eq_of_minimal H hni N _ hfst_rd hj0 ?_ ?_).trans ?_
      · rw [signedRot_false_eq, perm_iterate_inv_iterate]; exact rd.symm.adj
      · intro m hm0 hmlt
        rw [signedRot_false_eq]
        have hperm := (perm_inv_iterate_sub_local N.rot⁻¹ (subDartIncl rd.symm) j m hmlt.le).symm
        simp only [inv_inv] at hperm
        rw [← hperm]
        have hn := dualReturnSteps_not_adj_of_lt hM h3 T (rd, false) (j := j - m) (by omega)
          (by omega)
        rwa [signedRot_false_eq] at hn
      · rw [signedRot_false_eq, perm_iterate_inv_iterate]
    dsimp only at hj_next ⊢
    rw [hj_next, dualCornerSectorFace_false]
  · set k := dualReturnSteps hM h3 T (rd, true)
    have hrot_eq : subDartIncl (ρ.facePerm rd) =
        ((N.rot^[k - j]) (((EmbeddingScheme.signedRot N true)^[j]) (subDartIncl rd.symm))) := by
      rw [signedRot_true_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hjlt.le]
      have hspec := subDartIncl_faceStep_dualSubgraphReembed hM h3 T (rd, true)
      rw [EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
        EmbeddingScheme.signedRot_true, signedRot_true_eq] at hspec
      rw [← hspec, RotationMap.facePerm_apply]
    have hfst_rd : (((EmbeddingScheme.signedRot N true)^[j]) (subDartIncl rd.symm)).fst ∈
        H.verts := by
      have hf := visitedDualDarts_fst hM h3 T (rd, true)
        ((mem_visitedDualDarts_iff hM h3 T (rd, true) _).mpr ⟨j, hj0, hjlt, rfl⟩)
      exact hf ▸ rd.symm.fst.2
    have hj_next : nextSubDart H hni N
        (((EmbeddingScheme.signedRot N true)^[j]) (subDartIncl rd.symm)) hfst_rd =
        ρ.facePerm rd := by
      apply subDartIncl_injective
      refine (nextSubDart_eq_of_minimal H hni N _ hfst_rd (by omega : 0 < k - j) ?_ ?_).trans
        hrot_eq.symm
      · rw [← hrot_eq]; exact (ρ.facePerm rd).adj
      · intro m hm0 hmlt
        rw [signedRot_true_eq, ← Function.iterate_add_apply]
        have hn := dualReturnSteps_not_adj_of_lt hM h3 T (rd, true) (j := m + j) (by omega)
          (by omega)
        rwa [signedRot_true_eq] at hn
    dsimp only at hj_next ⊢
    rw [hj_next, ρ.faceOf_facePerm, dualCornerSectorFace_true]

private def componentSubgraph {W : Type*} {K : SimpleGraph W} (H : K.Subgraph)
    (u₀ : H.verts) : K.Subgraph where
  verts := {v : W | ∃ hv : v ∈ H.verts, H.coe.Reachable u₀ ⟨v, hv⟩}
  Adj v w := H.Adj v w ∧ ∃ hv : v ∈ H.verts, H.coe.Reachable u₀ ⟨v, hv⟩
  adj_sub h := H.adj_sub h.1
  edge_vert h := ⟨H.edge_vert h.1, h.2.2⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, H.edge_vert h.1.symm,
    h.2.2.trans (Adj.reachable (show H.coe.Adj ⟨_, h.2.1⟩ ⟨_, H.edge_vert h.1.symm⟩ from h.1))⟩⟩

private lemma restrictSubgraph_sectorFace_eq_of_reachable [Finite M.Face]
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (H : (dualGraph M).Subgraph) (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w)
    (d : (dualGraph M).Dart) (hd : ¬ H.Adj d.fst d.snd)
    (hv₁ : d.fst ∈ H.verts) (hv₂ : d.snd ∈ H.verts)
    (hreach : H.coe.Reachable ⟨d.fst, hv₁⟩ ⟨d.snd, hv₂⟩) :
    ((dualRotMap hM h3).restrictSubgraph H hni).faceOf
        (nextSubDart H hni (dualRotMap hM h3) d hv₁) =
      ((dualRotMap hM h3).restrictSubgraph H hni).faceOf
        (nextSubDart H hni (dualRotMap hM h3) d.symm hv₂) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite H.verts := Subtype.finite
  let N := dualRotMap hM h3
  let u₀ : H.verts := ⟨d.fst, hv₁⟩
  let C := componentSubgraph H u₀
  have _ : Finite C.verts := Subtype.finite
  have _ : Finite C.coe.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hCni : ∀ v : C.verts, ∃ w : C.verts, C.coe.Adj v w := fun ⟨v, hv, hr⟩ ↦ by
    obtain ⟨⟨w, hw⟩, hadj⟩ := hni ⟨v, hv⟩
    exact ⟨⟨w, hw, hr.trans (Adj.reachable hadj)⟩, ⟨hadj, hv, hr⟩⟩
  have hCconn : C.coe.Connected := by
    have _ : Nonempty C.verts := ⟨⟨u₀.1, u₀.2, Reachable.refl _⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ z : C.verts, C.coe.Reachable ⟨u₀.1, u₀.2, Reachable.refl _⟩ z := fun z ↦ by
      obtain ⟨p⟩ := z.2.2
      have hwalk : ∀ {a b : H.verts} (ha : H.coe.Reachable u₀ a) (w : H.coe.Walk a b),
          C.coe.Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, ha.trans ⟨w⟩⟩ := by
        intro a b ha w; induction w with
        | nil => exact Reachable.refl _
        | @cons a b c hab w ih =>
          have hb : H.coe.Reachable u₀ b := ha.trans (Adj.reachable hab)
          exact (Adj.reachable (show C.coe.Adj ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ from
            ⟨hab, a.2, ha⟩)).trans (ih hb)
      exact hwalk (Reachable.refl _) p
    exact (hreach0 x).symm.trans (hreach0 y)
  have hCd : ¬ C.Adj d.fst d.snd := fun h ↦ hd h.1
  have hCv₁ : d.fst ∈ C.verts := ⟨hv₁, Reachable.refl _⟩
  have hCv₂ : d.snd ∈ C.verts := ⟨hv₂, hreach⟩
  have h2conn : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have hconnG : G.Connected := h2conn.connected (by decide)
  have _ : Nonempty G.Dart := by
    have hcard : 3 ≤ Nat.card V := h2conn.add_one_le_natCard (n := 2)
    obtain ⟨v₀⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
    obtain ⟨w₀, _, _, hadj₀, _⟩ := RotationMap.exists_two_neighbors_of_twoConnected h2conn hcard v₀
    exact ⟨⟨(v₀, w₀), hadj₀⟩⟩
  have hsec := restrictSubgraph_sectorFace_eq (dualGraph_connected M hconnG)
    (dualRotMap_isSpherical hM h3) C hCni hCconn d hCd hCv₁ hCv₂
  let emb : C.coe.Dart → H.coe.Dart :=
    fun x ↦ ⟨(⟨x.fst.1, x.fst.2.1⟩, ⟨x.snd.1, x.snd.2.1⟩), x.adj.1⟩
  have hemb_rot : ∀ x : C.coe.Dart,
      emb ((N.restrictSubgraph C hCni).rot x) = (N.restrictSubgraph H hni).rot (emb x) := by
    intro x
    obtain ⟨k, hk0, hkeq, hkmin⟩ := N.restrictSubgraph_rot_spec C hCni x
    apply subDartIncl_injective
    have hemb_incl : ∀ z : C.coe.Dart, subDartIncl (emb z) = subDartIncl z := fun _ ↦ rfl
    rw [hemb_incl, hkeq, RotationMap.restrictSubgraph_rot_eq_nextSubDart]
    refine (nextSubDart_eq_of_minimal H hni N (subDartIncl (emb x)) (H.edge_vert (emb x).adj)
      hk0 ?_ ?_).symm
    · rw [hemb_incl, ← hkeq]
      exact ((N.restrictSubgraph C hCni).rot x).adj.1
    · intro j hj0 hjk hadj
      rw [hemb_incl] at hadj
      refine hkmin j hj0 hjk ⟨hadj, ?_⟩
      have hfst : ∀ m : ℕ, ((N.rot^[m]) (subDartIncl x)).fst = x.fst.1 := fun m ↦ by
        induction m with | zero => rfl | succ m ih =>
          rw [Function.iterate_succ_apply', N.fst_rot, ih]
      rw [hfst j]; exact x.fst.2
  have hemb_fp : ∀ x : C.coe.Dart,
      emb ((N.restrictSubgraph C hCni).facePerm x) = (N.restrictSubgraph H hni).facePerm (emb x) :=
    fun x ↦ by
      rw [RotationMap.facePerm_apply, RotationMap.facePerm_apply, hemb_rot]; rfl
  have hemb_face : ∀ x₁ x₂ : C.coe.Dart,
      (N.restrictSubgraph C hCni).faceOf x₁ = (N.restrictSubgraph C hCni).faceOf x₂ →
        (N.restrictSubgraph H hni).faceOf (emb x₁) =
          (N.restrictSubgraph H hni).faceOf (emb x₂) := by
    intro x₁ x₂ hx
    rw [RotationMap.faceOf_eq_iff] at hx ⊢
    obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq hx
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, Perm.coe_pow]
    have hpow : ∀ n z, ((N.restrictSubgraph H hni).facePerm^[n]) (emb z) =
        emb (((N.restrictSubgraph C hCni).facePerm^[n]) z) := fun n z ↦ by
      induction n with | zero => rfl | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hemb_fp]
    rw [hpow, ← Perm.coe_pow, hk]
  have hnext_eq : ∀ (x : (dualGraph M).Dart) (hxC : x.fst ∈ C.verts) (hxH : x.fst ∈ H.verts),
      emb (nextSubDart C hCni N x hxC) = nextSubDart H hni N x hxH := by
    intro x hxC hxH
    obtain ⟨k, hk0, hkeq, hkmin⟩ := nextSubDart_spec C hCni N x hxC
    apply subDartIncl_injective
    refine hkeq.trans (nextSubDart_eq_of_minimal H hni N x hxH hk0 ?_ ?_).symm
    · rw [← hkeq]; exact (nextSubDart C hCni N x hxC).adj.1
    · intro j hj0 hjk hadj
      refine hkmin j hj0 hjk ⟨hadj, ?_⟩
      have hfst : ∀ m : ℕ, ((N.rot^[m]) x).fst = x.fst := fun m ↦ by
        induction m with | zero => rfl | succ m ih =>
          rw [Function.iterate_succ_apply', N.fst_rot, ih]
      rw [hfst j]; exact hxC
  have hfin := hemb_face _ _ hsec
  rw [hnext_eq d hCv₁ hv₁, hnext_eq d.symm hCv₂ hv₂] at hfin
  exact hfin

private lemma twistedSubgraphRotMap_rot_eq_nextSubDart (hfin : Finite M.Face)
    (e : (twistedSubgraph hM h3 T).coe.Dart) :
    (twistedSubgraphRotMap hM h3 T).rot e =
      nextSubDart (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T)
        (dualRotMap hM h3) (subDartIncl e) ((twistedSubgraph hM h3 T).edge_vert e.adj) := by
  have heq : hfin =
      (let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
       Quotient.finite _) := Subsingleton.elim _ _
  subst hfin
  rw [twistedSubgraphRotMap_def]
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  exact RotationMap.restrictSubgraph_rot_eq_nextSubDart (dualRotMap hM h3)
    (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T) e

private lemma twistedSubgraphRotMap_faceOf_eq_restrict (hfin : Finite M.Face)
    (e : (twistedSubgraph hM h3 T).coe.Dart) :
    (twistedSubgraphRotMap hM h3 T).faceOf e =
      (@RotationMap.restrictSubgraph M.Face (dualGraph M) hfin (dualRotMap hM h3)
        (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T)).faceOf e := by
  have heq : hfin =
      (let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
       Quotient.finite _) := Subsingleton.elim _ _
  subst hfin
  rfl

/-- If `r₁` (`+`) and `r₂` (`-`) share a visited dual dart `d₁`, then
`(twistedSubgraphRotMap hM h3 T).rot r₁.1.symm = r₂.1.symm`. -/
theorem twistedSubgraphRotMap_rot_eq_of_mem_visitedEdges_opposite
    {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hr1 : r₁.2 = true) (hr2 : r₂.2 = false)
    {d₁ : (dualGraph M).Dart} (hd₁ : d₁ ∈ visitedDualDarts hM h3 T r₁)
    (hd₂ : d₁ ∈ visitedDualDarts hM h3 T r₂) :
    (twistedSubgraphRotMap hM h3 T).rot r₁.1.symm = r₂.1.symm := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  obtain ⟨j₁, hj₁0, hj₁lt, hj₁⟩ := (mem_visitedDualDarts_iff hM h3 T r₁ d₁).mp hd₁
  obtain ⟨j₂, hj₂0, hj₂lt, hj₂⟩ := (mem_visitedDualDarts_iff hM h3 T r₂ d₁).mp hd₂
  rw [hr1, signedRot_true_eq] at hj₁
  rw [hr2, signedRot_false_eq] at hj₂
  have htot : ((dualRotMap hM h3).rot^[j₁ + j₂]) (subDartIncl r₁.1.symm) =
      subDartIncl r₂.1.symm := by
    rw [add_comm, Function.iterate_add_apply, hj₁, ← hj₂, perm_iterate_inv_iterate]
  have hnext : nextSubDart (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T)
      (dualRotMap hM h3) (subDartIncl r₁.1.symm)
      ((twistedSubgraph hM h3 T).edge_vert r₁.1.symm.adj) = r₂.1.symm := by
    apply subDartIncl_injective
    refine (nextSubDart_eq_of_minimal _ _ _ _ _ (k := j₁ + j₂) (by omega) ?_ ?_).trans htot
    · rw [htot]; exact r₂.1.symm.adj
    · intro m hm0 hmlt
      rcases lt_trichotomy m j₁ with hm_lt | rfl | hm_gt
      · have hn := dualReturnSteps_not_adj_of_lt hM h3 T r₁ hm0 (by omega)
        rwa [hr1, signedRot_true_eq] at hn
      · rw [hj₁]
        exact visitedEdges_not_mem_twistedSubgraph hM h3 T r₁
          ((mem_visitedEdges_iff hM h3 T r₁ _).mpr ⟨d₁, hd₁, rfl⟩)
      · have hstep : ((dualRotMap hM h3).rot^[m]) (subDartIncl r₁.1.symm) =
            (((dualRotMap hM h3).rot⁻¹ : Perm _)^[j₁ + j₂ - m]) (subDartIncl r₂.1.symm) := by
          rw [show m = (m - j₁) + j₁ by omega, Function.iterate_add_apply, hj₁, ← hj₂]
          have hinv := (perm_inv_iterate_sub_local (dualRotMap hM h3).rot⁻¹
            (subDartIncl r₂.1.symm) j₂ (m - j₁) (by omega)).symm
          simp only [inv_inv] at hinv
          rw [← hinv, show j₂ - (m - j₁) = j₁ + j₂ - (m - j₁ + j₁) by omega]
        rw [hstep]
        have hn := dualReturnSteps_not_adj_of_lt hM h3 T r₂ (j := j₁ + j₂ - m)
          (by omega) (by omega)
        rwa [hr2, signedRot_false_eq] at hn
  rw [twistedSubgraphRotMap_rot_eq_nextSubDart hM h3 T hfin]
  exact hnext

/-- **Sector-face compatibility**: if `r₁` and `r₂` are in the same connected component of
`twistedSubgraph hM h3 T` and share a visited dual edge `e`, then they lie in the same corner
sector face of `twistedSubgraphRotMap hM h3 T`. -/
theorem dualCornerSectorFace_eq_of_mem_visitedEdges
    {r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hreach : (twistedSubgraph hM h3 T).coe.Reachable r₁.1.snd r₂.1.snd)
    {e : Sym2 M.Face} (he₁ : e ∈ visitedEdges hM h3 T r₁) (he₂ : e ∈ visitedEdges hM h3 T r₂) :
    dualCornerSectorFace hM h3 T r₁ = dualCornerSectorFace hM h3 T r₂ := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  obtain ⟨d₁, hd₁, he1⟩ := (mem_visitedEdges_iff hM h3 T r₁ e).mp he₁
  obtain ⟨d₂, hd₂, he2⟩ := (mem_visitedEdges_iff hM h3 T r₂ e).mp he₂
  rcases visitedDualDarts_mem_edge_eq hM h3 T hd₁ hd₂ (he1.trans he2.symm) with
      ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · have hsnd : r₁.1.snd = r₂.1.snd := Subtype.ext hv
    by_cases hsign : r₁.2 = r₂.2
    · by_cases hne : r₁.1 = r₂.1
      · have : r₁ = r₂ := Prod.ext hne hsign
        subst this; rfl
      · exact (not_mem_visitedEdges_both_of_same_vertex_eq_sign hM h3 T hsnd hsign hne he₁ he₂).elim
    · have haux : ∀ (r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool),
          r₁.2 = true → r₂.2 = false →
          d₁ ∈ visitedDualDarts hM h3 T r₁ → d₁ ∈ visitedDualDarts hM h3 T r₂ →
          dualCornerSectorFace hM h3 T r₁ = dualCornerSectorFace hM h3 T r₂ := by
        intro r₁ r₂ hr1 hr2 hd₁' hd₂'
        have hrot_eq := twistedSubgraphRotMap_rot_eq_of_mem_visitedEdges_opposite
          hM h3 T hr1 hr2 hd₁' hd₂'
        have hfp : (twistedSubgraphRotMap hM h3 T).facePerm r₁.1 = r₂.1.symm := by
          rw [RotationMap.facePerm_apply]; exact hrot_eq
        simp only [dualCornerSectorFace, hr1, hr2, ↓reduceIte, Bool.false_eq_true]
        rw [← hfp, RotationMap.faceOf_facePerm]
      cases hb1 : r₁.2 <;> cases hb2 : r₂.2
      · exact absurd (hb1.trans hb2.symm) hsign
      · exact (haux r₂ r₁ hb2 hb1 hd₂ hd₁).symm
      · exact haux r₁ r₂ hb1 hb2 hd₁ hd₂
      · exact absurd (hb1.trans hb2.symm) hsign
  · have hnotH : ¬ (twistedSubgraph hM h3 T).Adj d₁.fst d₁.snd := fun hadj ↦
      visitedEdges_not_mem_twistedSubgraph hM h3 T r₁ he₁
        (he1 ▸ (twistedSubgraph hM h3 T).mem_edgeSet.mpr hadj)
    have hf1 : d₁.fst = r₁.1.snd.1 := visitedDualDarts_fst hM h3 T r₁ hd₁
    have hf2 : d₁.snd = r₂.1.snd.1 := by
      rw [← d₁.fst_symm]; exact visitedDualDarts_fst hM h3 T r₂ hd₂
    have hv1 : d₁.fst ∈ (twistedSubgraph hM h3 T).verts := hf1 ▸ r₁.1.snd.2
    have hv2 : d₁.snd ∈ (twistedSubgraph hM h3 T).verts := hf2 ▸ r₂.1.snd.2
    have hr' : (twistedSubgraph hM h3 T).coe.Reachable ⟨d₁.fst, hv1⟩ ⟨d₁.snd, hv2⟩ := by
      convert hreach using 1 <;> exact Subtype.ext (by first | exact hf1 | exact hf2)
    have hsec := restrictSubgraph_sectorFace_eq_of_reachable hM h3 (twistedSubgraph hM h3 T)
      (twistedSubgraph_no_isolated hM h3 T) d₁ hnotH hv1 hv2 hr'
    have hs1 := faceOf_nextSubDart_visitedDualDarts hM h3 T r₁ hd₁
    have hs2 := faceOf_nextSubDart_visitedDualDarts hM h3 T r₂ hd₂
    rw [← hs1, ← hs2, twistedSubgraphRotMap_faceOf_eq_restrict hM h3 T hfin,
      twistedSubgraphRotMap_faceOf_eq_restrict hM h3 T hfin]
    exact hsec

end SectorFaceSec

/-! ### 2. Edge-Simplicity, Bridges, Degree-1, and $K_{1,1,m}$ Obstructions -/

section ObstructionSec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
  (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))

/-- **Proposition 11**: if a facial walk of `dualSubgraphReembed hM h3 T` is not
edge-simple, then `EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_of_not_isEdgeSimpleFace_dualSubgraph
    {r : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    (hnot : ¬ (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong := by
  intro hstrong
  let E := EmbeddingScheme.reembed M T
  let E_H := dualSubgraphReembed hM h3 T
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have hnot' : ¬ Function.Injective (fun i : Fin (E_H.faceWalkLen r) ↦ E_H.faceWalkEdge r i.1) :=
    hnot
  rw [Function.Injective] at hnot'; push Not at hnot'
  obtain ⟨i₁, i₂, hed, hine⟩ := hnot'
  let x₀ := ((twistedStateEquiv hM h3 T).symm r).1
  let n₁ := primalBlockEquiv hM h3 T r ⟨i₁, ⟨0, dualReturnSteps_pos hM h3 T _⟩⟩
  let n₂ := primalBlockEquiv hM h3 T r ⟨i₂, ⟨0, dualReturnSteps_pos hM h3 T _⟩⟩
  have hn_ne : n₁ ≠ n₂ := fun h ↦
    hine (congrArg Sigma.fst ((primalBlockEquiv hM h3 T r).injective h))
  have h1 := (primalBlockEquiv_zero hM h3 T r i₁).2
  have h2 := (primalBlockEquiv_zero hM h3 T r i₂).2
  have hmap_eq : (subDartIncl (E_H.faceWalkState r i₁.1).1).edge =
      (subDartIncl (E_H.faceWalkState r i₂.1).1).edge := by
    have hme : ∀ (k : ℕ), (subDartIncl (E_H.faceWalkState r k).1).edge =
        Sym2.map Subtype.val (E_H.faceWalkEdge r k) := fun k ↦ rfl
    rw [hme i₁.1, hme i₂.1, hed]
  have hedge_eq : E.faceWalkEdge x₀ n₁.1 = E.faceWalkEdge x₀ n₂.1 := by
    have hbij := (dualEdgeBij hM h3).injective (Subtype.ext (h1.trans (hmap_eq.trans h2.symm)))
    exact congrArg Subtype.val hbij
  exact hn_ne ((hstrong x₀).isEdgeSimpleFace hedge_eq)

/-- Every bridge in `twistedSubgraph hM h3 T` prevents its dual facial walk from being
edge-simple. -/
theorem not_isEdgeSimpleFace_dualSubgraph_of_isBridge
    {e : Sym2 (twistedSubgraph hM h3 T).verts}
    (he : e ∈ (twistedSubgraph hM h3 T).coe.edgeSet)
    (hb : (twistedSubgraph hM h3 T).coe.IsBridge e) :
    ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      ¬ (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r := by
  let H := twistedSubgraph hM h3 T
  let E_H := dualSubgraphReembed hM h3 T
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v : H.verts, H.coe.Adj u v ∧ s(u, v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, he, rfl⟩
  let d : H.coe.Dart := ⟨(u, v), huv⟩
  refine ⟨(d, true), fun hes ↦ ?_⟩
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite H.verts := Subtype.finite
  have h2 := two_le_faceWalkLen_dualSubgraphReembed hM h3 T (d, true)
  set L := E_H.faceWalkLen (d, true)
  have hper : E_H.faceWalkState (d, true) L = (d, true) := by
    change (E_H.faceStep ^ L) (d, true) = (d, true)
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hbuild : ∀ (n : ℕ), 1 + n ≤ L →
      Nonempty ((H.coe.deleteEdges {d.edge}).Walk
        (E_H.faceWalkState (d, true) 1).1.fst
        (E_H.faceWalkState (d, true) (1 + n)).1.fst) := by
    intro n; induction n with
    | zero => intro _; exact ⟨Walk.nil⟩
    | succ n ih =>
      intro hnL
      have hnL' : 1 + n ≤ E_H.faceWalkLen (d, true) := by dsimp only [L] at hnL; omega
      obtain ⟨w⟩ := ih hnL'
      have hne : (E_H.faceWalkState (d, true) (1 + n)).1.edge ≠ d.edge := fun heq ↦ by
        have hlt1 : 1 + n < E_H.faceWalkLen (d, true) := by
          change 1 + n < L; omega
        have hinj := hes (a₁ := ⟨0, by change 0 < L; omega⟩) (a₂ := ⟨1 + n, hlt1⟩) (by
          change E_H.faceWalkEdge (d, true) 0 = E_H.faceWalkEdge (d, true) (1 + n)
          exact heq.symm)
        have hval : (0 : ℕ) = 1 + n := congrArg Fin.val hinj
        omega
      have hf := E_H.fst_faceStep_fst (E_H.faceWalkState (d, true) (1 + n))
      rw [← E_H.faceWalkState_succ] at hf
      have hf' : (E_H.faceWalkState (d, true) (1 + (n + 1))).1.fst =
          (E_H.faceWalkState (d, true) (1 + n)).1.snd := by
        simpa [add_assoc] using hf
      have hadj : (H.coe.deleteEdges {d.edge}).Adj
          (E_H.faceWalkState (d, true) (1 + n)).1.fst
          (E_H.faceWalkState (d, true) (1 + (n + 1))).1.fst := by
        rw [deleteEdges_adj]
        refine ⟨?_, ?_⟩
        · rw [hf']; exact (E_H.faceWalkState (d, true) (1 + n)).1.adj
        · rw [hf', Set.mem_singleton_iff]
          exact hne
      exact ⟨w.concat hadj⟩
  obtain ⟨w⟩ := hbuild (L - 1) (by omega)
  have hf1 : (E_H.faceWalkState (d, true) 1).1.fst = d.snd := by
    rw [EmbeddingScheme.faceWalkState_succ, EmbeddingScheme.faceWalkState_zero,
      E_H.fst_faceStep_fst]
  have hfL : (E_H.faceWalkState (d, true) (1 + (L - 1))).1.fst = d.fst := by
    rw [Nat.add_sub_cancel' (by omega), hper]
  exact (SimpleGraph.isBridge_iff.mp hb) (Walk.reachable (w.copy hf1 hfL)).symm

/-- **Corollary 12**: if `twistedSubgraph hM h3 T` has a bridge, then
`EmbeddingScheme.reembed M T` is not strong (no cubicity hypothesis needed). -/
theorem not_isStrong_of_isBridge_twistedSubgraph
    {e : Sym2 (twistedSubgraph hM h3 T).verts}
    (he : e ∈ (twistedSubgraph hM h3 T).coe.edgeSet)
    (hb : (twistedSubgraph hM h3 T).coe.IsBridge e) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong :=
  let ⟨_, hr⟩ := not_isEdgeSimpleFace_dualSubgraph_of_isBridge hM h3 T he hb
  not_isStrong_of_not_isEdgeSimpleFace_dualSubgraph hM h3 T hr

private lemma rot_ne_self_of_two_le_degree {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (N : RotationMap K) {d : K.Dart} (hdeg : 2 ≤ K.degree d.fst) :
    N.rot d ≠ d := by
  classical
  intro hfix
  have hsub : K.neighborFinset d.fst ⊆ {d.snd} := fun w hw ↦ by
    let d' : K.Dart := ⟨(d.fst, w), (K.mem_neighborFinset d.fst w).mp hw⟩
    obtain ⟨n, hn⟩ := (N.sameCycle_rot (show d.fst = d'.fst from rfl)).exists_nat_pow_eq
    have hpow : ∀ k : ℕ, (N.rot ^ k) d = d := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
    rw [hpow] at hn
    exact Finset.mem_singleton.mpr (congrArg (fun x : K.Dart ↦ x.snd) hn.symm)
  have hcard := (K.card_neighborFinset_eq_degree d.fst).symm ▸ Finset.card_le_card hsub
  simp at hcard; omega

private lemma rot_inv_eq_rot_of_degree_two {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (N : RotationMap K) {d : K.Dart} (hdeg : K.degree d.fst = 2) :
    N.rot⁻¹ d = N.rot d := by
  classical
  have hne := rot_ne_self_of_two_le_degree N (by omega : 2 ≤ K.degree d.fst)
  have hrot2 : N.rot (N.rot d) = d := by
    by_contra hne2
    let S : Finset K.Dart := {d, N.rot d, N.rot (N.rot d)}
    have hin : ∀ x ∈ S, x.fst = d.fst := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [N.fst_rot]
    have hcard_S : S.card = 3 := by
      have hne3 : N.rot (N.rot d) ≠ N.rot d := fun h ↦ hne (N.rot.injective h)
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne3.symm]
      · simp [hne.symm, Ne.symm hne2]
    have himg : (S.image fun x : K.Dart ↦ x.snd) ⊆ K.neighborFinset d.fst := by
      intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact (K.mem_neighborFinset d.fst x.snd).mpr (by rw [← hin x hx]; exact x.adj)
    have hinj : Set.InjOn (fun x : K.Dart ↦ x.snd) S := fun x hx y hy hxy ↦
      Dart.ext _ _ (Prod.ext ((hin x hx).trans (hin y hy).symm) hxy)
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, hcard_S] at hle
    have hcard_nb : (K.neighborFinset d.fst).card = 2 := by
      convert (K.card_neighborFinset_eq_degree d.fst).trans hdeg
    omega
  calc N.rot⁻¹ d = N.rot⁻¹ (N.rot (N.rot d)) := congrArg (⇑N.rot⁻¹) hrot2.symm
    _ = N.rot d := N.rot.left_inv (N.rot d)

private lemma completeTripartiteGraph_twoConnected {m : ℕ} (hm : 1 ≤ m) :
    (completeTripartiteGraph 1 1 m).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; norm_cast; simp; omega, fun s hs ↦ ?_⟩
  have hfin : s.Finite := Set.toFinite s
  let fs : Finset (Fin 1 ⊕ Fin 1 ⊕ Fin m) := hfin.toFinset
  have hcard : fs.card ≤ 1 := by
    have he := hfin.encard_eq_coe_toFinset_card
    rw [he] at hs
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hs)
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases hw1 : (Sum.inl 0 : Fin 1 ⊕ Fin 1 ⊕ Fin m) ∈ s
  · have hw1_eq : s = {Sum.inl 0} := by
      ext z; constructor
      · intro hz
        by_contra hne
        have h2 : ({Sum.inl 0, z} : Finset _).card ≤ fs.card := Finset.card_le_card (fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact hfin.mem_toFinset.mpr (by assumption))
        rw [Finset.card_pair (Ne.symm hne)] at h2; omega
      · rintro rfl; exact hw1
    let w₂ : ↥(sᶜ) := ⟨.inr (.inl 0), by simp [hw1_eq]⟩
    have hadj : ∀ x : ↥(sᶜ), x ≠ w₂ →
        ((completeTripartiteGraph 1 1 m).induce sᶜ).Adj x w₂ := fun ⟨x, hx⟩ hxw ↦ by
      rcases x with a | b | c
      · fin_cases a; exact absurd (hw1_eq ▸ rfl) hx
      · fin_cases b; exact absurd rfl hxw
      · simp [w₂]
    have hto : ∀ x : ↥(sᶜ),
        ((completeTripartiteGraph 1 1 m).induce sᶜ).Reachable x w₂ := fun x ↦ by
      by_cases hx : x = w₂
      · subst hx; exact Reachable.refl _
      · exact (hadj x hx).reachable
    exact (hto ⟨u, hu⟩).trans (hto ⟨v, hv⟩).symm
  · let w₁ : ↥(sᶜ) := ⟨.inl 0, hw1⟩
    have hadj : ∀ x : ↥(sᶜ), x ≠ w₁ →
        ((completeTripartiteGraph 1 1 m).induce sᶜ).Adj x w₁ := fun ⟨x, hx⟩ hxw ↦ by
      rcases x with a | b | c
      · fin_cases a; exact absurd rfl hxw
      · simp [w₁]
      · simp [w₁]
    have hto : ∀ x : ↥(sᶜ),
        ((completeTripartiteGraph 1 1 m).induce sᶜ).Reachable x w₁ := fun x ↦ by
      by_cases hx : x = w₁
      · subst hx; exact Reachable.refl _
      · exact (hadj x hx).reachable
    exact (hto ⟨u, hu⟩).trans (hto ⟨v, hv⟩).symm

private lemma walk_even_of_bipartite_darts {W : Type*} {K : SimpleGraph W}
    (part : W → Bool) : ∀ {u v : W} (w : K.Walk u v),
      (∀ d ∈ w.darts, part d.fst ≠ part d.snd) → (part u == part v) = decide (Even w.length)
  | u, _, .nil, _ => by simp
  | u, z, .cons hadj w, hd => by
    have ih := walk_even_of_bipartite_darts part w (fun d hmem ↦ hd d (List.mem_cons_of_mem _ hmem))
    have hflip : part u ≠ part _ := hd ⟨(u, _), hadj⟩ (List.mem_cons_self)
    have hdec : decide (Even (w.length + 1)) = !decide (Even w.length) := by
      by_cases hw : Even w.length
      · simp [hw, Nat.even_add_one]
      · simp [hw, Nat.even_add_one]
    rw [Walk.length_cons, hdec, ← ih]
    cases hu : part u <;> cases hv : part _ <;> cases hz : part z <;> simp_all

theorem not_isEdgeSimpleFace_dualSubgraph_of_K11m {m : ℕ} (hm : 1 ≤ m)
    (e : (twistedSubgraph hM h3 T).coe ≃g completeTripartiteGraph 1 1 m) :
    ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      ¬ (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r := by
  classical
  let H := twistedSubgraph hM h3 T
  let ρ := twistedSubgraphRotMap hM h3 T
  let E_H := dualSubgraphReembed hM h3 T
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite H.verts := Subtype.finite
  have _ : Fintype H.verts := Fintype.ofFinite _
  have _ : DecidableEq H.verts := Classical.decEq _
  have _ : DecidableRel H.coe.Adj := Classical.decRel _
  have _ : Finite H.coe.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Fintype H.coe.Dart := Fintype.ofFinite _
  have _ : Finite ρ.Face := Quotient.finite _
  have _ : Fintype ρ.Face := Fintype.ofFinite _
  have hcardV : Fintype.card H.verts = m + 2 := by
    rw [Fintype.card_congr e.toEquiv]; simp; omega
  have heEdge : H.coe.edgeSet ≃ (completeTripartiteGraph 1 1 m).edgeSet :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.map e, by
        induction x using Sym2.ind with
        | _ u v => simpa using (e.map_rel_iff).mpr hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.map e.symm, by
        induction x using Sym2.ind with
        | _ u v => simpa using (e.symm.map_rel_iff).mpr hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        induction x using Sym2.ind with | _ u v => simp
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        induction x using Sym2.ind with | _ u v => simp }
  have hcardE : Nat.card H.coe.edgeSet = 2 * m + 1 := by
    have hsum := (completeTripartiteGraph 1 1 m).sum_degrees_eq_twice_card_edges
    have hdeg_sum : (∑ v : Fin 1 ⊕ Fin 1 ⊕ Fin m, (completeTripartiteGraph 1 1 m).degree v) =
        4 * m + 2 := by
      simp [Fintype.sum_sum_type]; omega
    rw [hdeg_sum] at hsum
    rw [Nat.card_congr heEdge, Nat.card_eq_fintype_card]
    have hcard_eq : Fintype.card (completeTripartiteGraph 1 1 m).edgeSet =
        (completeTripartiteGraph 1 1 m).edgeFinset.card := by
      rw [← Fintype.card_coe (completeTripartiteGraph 1 1 m).edgeFinset]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (completeTripartiteGraph 1 1 m).mem_edgeFinset.mpr hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, (completeTripartiteGraph 1 1 m).mem_edgeFinset.mp hx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    omega
  have h2conn : H.coe.IsVertexConnected 2 :=
    e.isVertexConnected_iff.mp (completeTripartiteGraph_twoConnected hm)
  have hconnH : H.coe.Connected := h2conn.connected (by decide)
  let w₁ : H.verts := e.symm (.inl 0)
  let w₂ : H.verts := e.symm (.inr (.inl 0))
  have hadj12 : H.coe.Adj w₁ w₂ := (e.symm.map_rel_iff).mpr (by simp)
  let d₁₂ : H.coe.Dart := ⟨(w₁, w₂), hadj12⟩
  have _ : Nonempty H.coe.Dart := ⟨d₁₂⟩
  have hcardF : Fintype.card ρ.Face = m + 1 := by
    have hs := (ρ.isSpherical_iff_of_connected hconnH).mp
      (twistedSubgraphRotMap_isSpherical hM h3 T)
    rw [ρ.orbitCount_rot_eq_card (twistedSubgraph_no_isolated hM h3 T),
      RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet, TauCeti.orbitCount_def] at hs
    have hd2 : Nat.card H.coe.Dart = 4 * m + 2 := by
      have := RotationMap.two_mul_card_edgeSet_eq_card_dart H.coe; omega
    have hVnat : Nat.card H.verts = m + 2 := (Nat.card_eq_fintype_card).trans hcardV
    change Nat.card H.verts + Nat.card H.coe.edgeSet + Nat.card ρ.Face =
      Nat.card H.coe.Dart + 2 at hs
    rw [← Nat.card_eq_fintype_card]; omega
  have hρ := twistedSubgraphRotMap_isSpherical hM h3 T
  have hV3 : 3 ≤ Nat.card H.verts := by rw [Nat.card_eq_fintype_card, hcardV]; omega
  let f₁ := ρ.faceOf d₁₂
  let f₂ := ρ.faceOf d₁₂.symm
  have hf12 : f₁ ≠ f₂ := fun heq ↦
    hρ.not_sameCycle_facePerm_symm_of_twoConnected h2conn hV3 d₁₂ (ρ.faceOf_eq_iff.mp heq)
  let flen (f : ρ.Face) : ℕ := (Finset.univ.filter fun d : H.coe.Dart ↦ ρ.faceOf d = f).card
  have hflen_eq : ∀ d : H.coe.Dart, flen (ρ.faceOf d) = (ρ.faceCycle d).length := fun d ↦ by
    change (Finset.univ.filter fun x : H.coe.Dart ↦ ρ.faceOf x = ρ.faceOf d).card = _
    rw [← Fintype.card_subtype, ρ.faceCycle_length,
      ← Fintype.card_fin (Function.minimalPeriod ρ.facePerm d)]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun i : Fin (Function.minimalPeriod ρ.facePerm d) ↦
        (⟨(ρ.facePerm^[i.1]) d, ρ.faceOf_facePerm_iterate i.1 d⟩ :
          {x : H.coe.Dart // ρ.faceOf x = ρ.faceOf d}))
      ⟨fun i j h ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
          (congrArg Subtype.val h)),
        fun ⟨x, hx⟩ ↦ by
          obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq (ρ.faceOf_eq_iff.mp hx.symm)
          have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
            (ρ.facePerm.injective.mem_periodicPts d)
          refine ⟨⟨k % Function.minimalPeriod ρ.facePerm d, Nat.mod_lt k hpos⟩, Subtype.ext ?_⟩
          change (ρ.facePerm^[k % Function.minimalPeriod ρ.facePerm d]) d = x
          rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]⟩).symm
  have hflen_ge3 : ∀ f : ρ.Face, 3 ≤ flen f := fun f ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, ρ.faceOf d = f := ⟨Quotient.out f, Quotient.out_eq f⟩
    rw [hflen_eq d]; exact (hρ.isCycle_faceCycle h2conn hV3 d).three_le_length
  have hflen_ge4 : ∀ f : ρ.Face, f ≠ f₁ → f ≠ f₂ → 4 ≤ flen f := fun f hf1 hf2 ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, ρ.faceOf d = f := ⟨Quotient.out f, Quotient.out_eq f⟩
    have h3le := hflen_ge3 (ρ.faceOf d)
    have heven : Even (flen (ρ.faceOf d)) := by
      rw [hflen_eq d]
      let part : H.verts → Bool := fun v ↦
        match e v with | .inl _ => true | .inr (.inl _) => true | .inr (.inr _) => false
      have hdarts : ∀ x ∈ (ρ.faceCycle d).darts, part x.fst ≠ part x.snd := fun x hx ↦ by
        rw [ρ.mem_faceCycle_darts_iff, ← ρ.faceOf_eq_iff] at hx
        have hx1 : x ≠ d₁₂ := fun heq ↦ hf1 (hx.trans (heq ▸ rfl))
        have hx2 : x ≠ d₁₂.symm := fun heq ↦ hf2 (hx.trans (heq ▸ rfl))
        have hadj := e.map_rel_iff.mpr x.adj
        rcases h1 : e x.fst with a | b | c <;> rcases h2 : e x.snd with a' | b' | c' <;>
          simp only [part, h1, h2]
        · fin_cases a; fin_cases a'
          exact absurd (e.injective (h1.trans h2.symm)) x.adj.ne
        · exfalso; apply hx1
          refine Dart.ext _ _ (Prod.ext (e.injective ?_) (e.injective ?_))
          · fin_cases a; exact h1.trans (e.apply_symm_apply _).symm
          · fin_cases b'; exact h2.trans (e.apply_symm_apply _).symm
        · simp
        · exfalso; apply hx2
          refine Dart.ext _ _ (Prod.ext (e.injective ?_) (e.injective ?_))
          · fin_cases b; exact h1.trans (e.apply_symm_apply _).symm
          · fin_cases a'; exact h2.trans (e.apply_symm_apply _).symm
        · fin_cases b; fin_cases b'
          exact absurd (e.injective (h1.trans h2.symm)) x.adj.ne
        · simp
        · simp
        · simp
        · rw [h1, h2] at hadj; exact absurd hadj (by simp)
      have hpar := walk_even_of_bipartite_darts part (ρ.faceCycle d) hdarts
      rw [beq_self_eq_true] at hpar
      exact of_decide_eq_true hpar.symm
    rcases Nat.even_iff.mp heven with hmod
    omega
  have hsum_fl : ∑ f : ρ.Face, flen f = 4 * m + 2 := by
    have hpart : ∑ f ∈ (Finset.univ : Finset ρ.Face),
        (Finset.univ.filter fun d : H.coe.Dart ↦ ρ.faceOf d = f).card =
        (Finset.univ : Finset H.coe.Dart).card :=
      (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm
    have hD : (Finset.univ : Finset H.coe.Dart).card = 4 * m + 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← RotationMap.two_mul_card_edgeSet_eq_card_dart H.coe, hcardE]
      omega
    exact hpart.trans hD
  have hfl_f1 : flen f₁ = 3 := by
    have hle := hflen_ge3 f₁
    let R : Finset ρ.Face := Finset.univ.erase f₁ |>.erase f₂
    have hsum_R : ∑ f ∈ R, 4 ≤ ∑ f ∈ R, flen f :=
      Finset.sum_le_sum fun f hf ↦ hflen_ge4 f (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hf))
        (Finset.ne_of_mem_erase hf)
    have hR_card : R.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hf12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardF]; omega
    have hsum_split : ∑ f : ρ.Face, flen f = flen f₁ + flen f₂ + ∑ f ∈ R, flen f := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hf12.symm, Finset.mem_univ f₂⟩),
        add_assoc]
    have hge_f2 := hflen_ge3 f₂
    rw [Finset.sum_const, smul_eq_mul, hR_card] at hsum_R
    omega
  have hper3 : (ρ.facePerm^[3]) d₁₂ = d₁₂ := by
    rw [← hfl_f1, hflen_eq d₁₂, ρ.faceCycle_length]; exact Function.iterate_minimalPeriod
  let d₁ := ρ.facePerm d₁₂
  let d₂ := ρ.facePerm d₁
  have hd₁_fst : d₁.fst = w₂ := ρ.fst_facePerm d₁₂
  have hdeg_iso : ∀ v : H.verts, H.coe.degree v = (completeTripartiteGraph 1 1 m).degree (e v) :=
    fun v ↦ by convert (e.degree_eq v).symm
  have hd₁_deg : H.coe.degree w₁ = m + 1 := by
    rw [hdeg_iso w₁]; simp [w₁]; omega
  have hw₂_deg : H.coe.degree w₂ = m + 1 := by
    rw [hdeg_iso w₂]; simp [w₂]; omega
  have hd₁_ne : d₁ ≠ d₁₂.symm := by
    change ρ.rot d₁₂.symm ≠ d₁₂.symm
    have hfst12 : d₁₂.symm.fst = w₂ := rfl
    have hw2' : 2 ≤ H.coe.degree d₁₂.symm.fst := by
      rw [hfst12]; convert (by omega : 2 ≤ H.coe.degree w₂)
    exact rot_ne_self_of_two_le_degree ρ (by convert hw2')
  obtain ⟨a, ha_snd⟩ : ∃ a : Fin m, d₁.snd = e.symm (.inr (.inr a)) := by
    have hadj := e.map_rel_iff.mpr d₁.adj
    rw [hd₁_fst] at hadj
    have hed₁ : e w₂ = .inr (.inl 0) := by simp [w₂]
    rcases he2 : e d₁.snd with x | y | a
    · fin_cases x
      exfalso; apply hd₁_ne
      refine Dart.ext _ _ (Prod.ext hd₁_fst (e.injective ?_))
      exact he2.trans (e.apply_symm_apply _).symm
    · rw [hed₁, he2] at hadj; exact absurd hadj (by simp)
    · exact ⟨a, (e.symm_apply_eq.mpr he2.symm).symm⟩
  have hd₁s_deg : H.coe.degree d₁.symm.fst = 2 := by
    rw [Dart.fst_symm, ha_snd, hdeg_iso]; simp
  have hd₂_rot : ρ.rot⁻¹ d₁.symm = d₂ :=
    (rot_inv_eq_rot_of_degree_two ρ (d := d₁.symm) (by convert hd₁s_deg)).trans
      (ρ.facePerm_apply d₁).symm
  have hd₃_rot : ρ.rot d₂.symm = d₁₂ := by
    change ρ.facePerm d₂ = d₁₂
    change (ρ.facePerm^[3]) d₁₂ = d₁₂ at hper3
    exact hper3
  have hstep1 : E_H.faceStep (d₁₂, true) = (d₁, false) := by
    simp only [E_H, EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
      EmbeddingScheme.signedRot_true, dualSubgraphReembed_sig]
    refine Prod.ext ?_ rfl
    exact (ρ.facePerm_apply d₁₂).symm
  have hstep2 : E_H.faceStep (d₁, false) = (d₂, true) := by
    simp only [E_H, EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
      EmbeddingScheme.signedRot_false, dualSubgraphReembed_sig]
    refine Prod.ext ?_ rfl
    exact hd₂_rot
  have hstep3 : E_H.faceStep (d₂, true) = (d₁₂, false) := by
    simp only [E_H, EmbeddingScheme.faceStep_apply, dualSubgraphReembed_rotMap,
      EmbeddingScheme.signedRot_true, dualSubgraphReembed_sig]
    refine Prod.ext ?_ rfl
    exact hd₃_rot
  have hd₁_fst_ne : d₁.fst ≠ w₁ := by
    rw [hd₁_fst]; exact fun h ↦ absurd (congrArg e h) (by simp [w₁, w₂])
  have hd₂_fst_ne : d₂.fst ≠ w₁ := by
    have : d₂.fst = d₁.snd := ρ.fst_facePerm d₁
    rw [this, ha_snd]; exact fun h ↦ absurd (congrArg e h) (by simp [w₁])
  have hlen_gt3 : 3 < E_H.faceWalkLen (d₁₂, true) := by
    by_contra hle
    have hperE : (E_H.faceStep^[E_H.faceWalkLen (d₁₂, true)]) (d₁₂, true) = (d₁₂, true) :=
      Function.iterate_minimalPeriod
    have hpos := E_H.faceWalkLen_pos (d₁₂, true)
    rcases show E_H.faceWalkLen (d₁₂, true) = 1 ∨ E_H.faceWalkLen (d₁₂, true) = 2 ∨
        E_H.faceWalkLen (d₁₂, true) = 3 by omega with h | h | h
    · rw [h, Function.iterate_one, hstep1] at hperE
      exact Bool.noConfusion (congrArg Prod.snd hperE)
    · rw [h, Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2] at hperE
      exact hd₂_fst_ne (congrArg (fun x ↦ x.1.fst) hperE)
    · rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
        hstep1, hstep2, hstep3] at hperE
      exact Bool.noConfusion (congrArg Prod.snd hperE)
  refine ⟨(d₁₂, true), fun hes ↦ ?_⟩
  have heq03 : E_H.faceWalkEdge (d₁₂, true) 0 = E_H.faceWalkEdge (d₁₂, true) 3 := by
    change ((E_H.faceStep ^ 0) (d₁₂, true)).1.edge = ((E_H.faceStep ^ 3) (d₁₂, true)).1.edge
    rw [pow_zero, Perm.one_apply, Perm.coe_pow,
      show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2, hstep3]
  have h03 := hes (a₁ := ⟨0, Nat.zero_lt_of_lt hlen_gt3⟩) (a₂ := ⟨3, hlen_gt3⟩) heq03
  exact (by decide : (0 : ℕ) ≠ 3) (congrArg Fin.val h03)

/-- **Lemma 13**: if `twistedSubgraph hM h3 T` has a vertex of degree `1` or is
isomorphic to $K_{1,1,m}$ for `1 ≤ m`, then `EmbeddingScheme.reembed M T` is not strong. -/
theorem not_isStrong_of_degree_one_or_K11m
    [Fintype (twistedSubgraph hM h3 T).verts] [DecidableRel (twistedSubgraph hM h3 T).coe.Adj]
    (h : (∃ v : (twistedSubgraph hM h3 T).verts, (twistedSubgraph hM h3 T).coe.degree v = 1) ∨
      ∃ m ≥ 1, Nonempty ((twistedSubgraph hM h3 T).coe ≃g completeTripartiteGraph 1 1 m)) :
    ¬ (EmbeddingScheme.reembed M T).IsStrong := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  rcases h with ⟨v, hv⟩ | ⟨m, hm, ⟨e⟩⟩
  · obtain ⟨e, he, hb⟩ := exists_isBridge_of_degree_eq_one hv
    exact not_isStrong_of_isBridge_twistedSubgraph hM h3 T he hb
  · obtain ⟨_, hr⟩ := not_isEdgeSimpleFace_dualSubgraph_of_K11m hM h3 T hm e
    exact not_isStrong_of_not_isEdgeSimpleFace_dualSubgraph hM h3 T hr

end ObstructionSec

/-! ### 3. Theorem 14 and Remark 15 -/

private lemma list_pairwise_iff_ne_getElem {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (l : List α) :
    l.Pairwise R ↔ ∀ i j : Fin l.length, i ≠ j → R l[i] l[j] := by
  rw [List.pairwise_iff_getElem]
  refine ⟨fun h i j hne ↦ ?_,
    fun h i j hi hj hij ↦ h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq ↦ absurd (congrArg Fin.val heq) hij.ne)⟩
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact h i.1 j.1 i.2 j.2 hlt
  · exact absurd (Fin.ext heq) hne
  · exact hsym _ _ (h j.1 i.1 j.2 i.2 hgt)

private lemma list_pairwise_rotate_iff {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (l : List α) (k : ℕ) :
    (l.rotate k).Pairwise R ↔ l.Pairwise R := by
  rw [list_pairwise_iff_ne_getElem hsym, list_pairwise_iff_ne_getElem hsym]
  by_cases hl0 : l.length = 0
  · have h1 : (l.rotate k).length = 0 := by simp [hl0]
    exact ⟨fun _ i ↦ absurd i.2 (by omega), fun _ i ↦ absurd i.2 (by omega)⟩
  have hlpos : 0 < l.length := Nat.pos_of_ne_zero hl0
  have hlen : (l.rotate k).length = l.length := List.length_rotate l k
  have hmul_eq : k + (l.length - k % l.length) = (k / l.length + 1) * l.length := by
    have hkl := Nat.mod_lt k hlpos
    calc k + (l.length - k % l.length)
        = (l.length * (k / l.length) + k % l.length) + (l.length - k % l.length) := by
          rw [Nat.div_add_mod]
      _ = l.length * (k / l.length) + (k % l.length + (l.length - k % l.length)) := by ring
      _ = l.length * (k / l.length) + l.length := by rw [Nat.add_sub_cancel' hkl.le]
      _ = (k / l.length + 1) * l.length := by ring
  let e : Fin (l.rotate k).length ≃ Fin l.length :=
    { toFun := fun i ↦ ⟨(i.1 + k) % l.length, Nat.mod_lt _ hlpos⟩
      invFun := fun i ↦ ⟨(i.1 + (l.length - k % l.length)) % l.length,
        by rw [hlen]; exact Nat.mod_lt _ hlpos⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hlt : i.1 < l.length := hlen ▸ i.2
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, hmul_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, add_comm (l.length - k % l.length) k, hmul_eq,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2] }
  refine ⟨fun h i j hne ↦ ?_, fun h i j hne ↦ ?_⟩
  · have h1 := h (e.symm i) (e.symm j) (e.symm.injective.ne hne)
    simp only [Fin.getElem_fin, List.getElem_rotate, ← hlen] at h1
    have he1 : ((e.symm i).1 + k) % l.length = i.1 := congrArg Fin.val (e.apply_symm_apply i)
    have he2 : ((e.symm j).1 + k) % l.length = j.1 := congrArg Fin.val (e.apply_symm_apply j)
    simpa [he1, he2] using h1
  · have he := h (e i) (e j) (e.injective.ne hne)
    simpa [Fin.getElem_fin, List.getElem_rotate, e] using he

private lemma list_pairwise_reverse_map_rev_iff {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (l : List (DualVertexVisit M)) :
    (l.reverse.map DualVertexVisit.rev).Pairwise (fun a b ↦ List.Disjoint a.visited b.visited) ↔
      l.Pairwise (fun a b ↦ List.Disjoint a.visited b.visited) := by
  have hsym : ∀ a b : DualVertexVisit M,
      List.Disjoint a.visited b.visited → List.Disjoint b.visited a.visited := fun _ _ h ↦ h.symm
  rw [list_pairwise_iff_ne_getElem hsym, list_pairwise_iff_ne_getElem hsym]
  have hlen : (l.reverse.map DualVertexVisit.rev).length = l.length := by simp
  let e : Fin (l.reverse.map DualVertexVisit.rev).length ≃ Fin l.length :=
    { toFun := fun i ↦ ⟨l.length - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨l.length - 1 - i.1, by rw [hlen]; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  have hget : ∀ i : Fin (l.reverse.map DualVertexVisit.rev).length,
      (l.reverse.map DualVertexVisit.rev)[i].visited = l[e i].visited.reverse := fun i ↦ by
    simp [e]
  have hget' : ∀ i : Fin l.length, l[e (e.symm i)] = l[i] := fun i ↦ by
    congr 1; exact e.apply_symm_apply i
  refine ⟨fun h i j hne ↦ ?_, fun h i j hne ↦ ?_⟩
  · have h1 := h (e.symm i) (e.symm j) (e.symm.injective.ne hne)
    rw [hget, hget, hget', hget'] at h1
    intro x hx1 hx2; exact h1 (List.mem_reverse.mpr hx1) (List.mem_reverse.mpr hx2)
  · have h1 := h (e i) (e j) (e.injective.ne hne)
    rw [hget, hget]
    intro x hx1 hx2; exact h1 (List.mem_reverse.mp hx1) (List.mem_reverse.mp hx2)

section StrongCriterionSec

variable {V : Type*} [Finite V] {G : SimpleGraph V}
  {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))

private lemma isEdgeSimpleFace_revState_iff {W : Type*} [Finite W] {K : SimpleGraph W}
    (E : EmbeddingScheme K) (p : K.Dart × Bool) :
    E.IsEdgeSimpleFace (E.revState p) ↔ E.IsEdgeSimpleFace p := by
  suffices ∀ q : K.Dart × Bool, E.IsEdgeSimpleFace q → E.IsEdgeSimpleFace (E.revState q) from
    ⟨fun h ↦ (E.revState_revState p) ▸ this (E.revState p) h, this p⟩
  intro q hq
  rw [EmbeddingScheme.isEdgeSimpleFace_iff_eq_of_sameCycle_edge_eq]
  intro q₁ q₂ hsc1 hsc2 hedge
  have to_q : ∀ x, E.faceStep.SameCycle (E.revState q) x →
      E.faceStep.SameCycle q (E.revState x) := fun x ⟨n, hn⟩ ↦ ⟨-n, by
    have hz := E.revState_faceStep_zpow n (E.revState q)
    rw [hn, E.revState_revState] at hz; exact hz.symm⟩
  have h1 := to_q q₁ hsc1; have h2 := to_q q₂ hsc2
  have he' : (E.revState q₁).1.edge = (E.revState q₂).1.edge := by
    rw [EmbeddingScheme.revState_apply, EmbeddingScheme.revState_apply]
    simpa using hedge
  have hrev := ((EmbeddingScheme.isEdgeSimpleFace_iff_eq_of_sameCycle_edge_eq).mp hq)
    _ _ h1 h2 he'
  exact E.revState.injective hrev

private lemma isEdgeSimpleFace_of_untwisted
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {p : G.Dart × Bool}
    (hnot : ¬ FaceWalkHasTwisted M T ((EmbeddingScheme.reembed M T).faceWalkOf p)) :
    (EmbeddingScheme.reembed M T).IsEdgeSimpleFace p := by
  let E := EmbeddingScheme.reembed M T
  obtain ⟨d₀, hwalk⟩ : ∃ d₀ : G.Dart, E.faceWalkOf (d₀, true) = E.faceWalkOf p := by
    rcases p with ⟨d, _ | _⟩
    · have hd_not : d.edge ∉ T := fun hm ↦ hnot ⟨(d, false), rfl, hm⟩
      have hsig : E.sig d = true := (EmbeddingScheme.reembed_sig_eq_true_iff M T d).mpr hd_not
      have hrev : E.revState (d, false) = (d.symm, true) := by simp [hsig]
      exact ⟨d.symm, hrev ▸ E.faceWalkOf_revState (d, false)⟩
    · exact ⟨d, rfl⟩
  have hnot₀ : ¬ FaceWalkHasTwisted M T (E.faceWalkOf (d₀, true)) := hwalk.symm ▸ hnot
  have hstep_not : ∀ j : ℕ, ((E.faceStep^[j]) (d₀, true)).1.edge ∉ T := fun j hm ↦
    hnot₀ ((faceWalkHasTwisted_faceWalkOf_iff M T (d₀, true)).mpr
      ⟨_, ⟨(j : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩, hm⟩)
  have hiter : ∀ j : ℕ, (E.faceStep^[j]) (d₀, true) = ((M.facePerm^[j]) d₀, true) := fun j ↦ by
    induction j with | zero => rfl | succ j ih =>
      have h1 : (E.faceStep^[j + 1]) (d₀, true) =
          ((M.facePerm^[j + 1]) d₀, true == E.sig ((M.facePerm^[j + 1]) d₀)) := by
        rw [Function.iterate_succ_apply', ih, EmbeddingScheme.faceStep_apply,
          EmbeddingScheme.signedRot_true, EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
          (Function.iterate_succ_apply' M.facePerm j d₀).symm]
      have hn := hstep_not (j + 1)
      rw [h1] at hn
      rw [h1, (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr hn]; rfl
  have hes_d₀ : E.IsEdgeSimpleFace (d₀, true) := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    have hnd : ((M.faceCycle d₀).darts.map Dart.edge).Nodup :=
      (RotationMap.IsSpherical.isCycle_faceCycle (isVertexConnected_two_of_three h3)
        (isVertexConnected_two_of_three h3 |>.add_one_le_natCard (n := 2)) hM d₀).edges_nodup
    rw [M.faceCycle_darts, List.map_map, List.nodup_map_iff_inj_on List.nodup_range] at hnd
    have hper_eq : E.faceWalkLen (d₀, true) = Function.minimalPeriod M.facePerm d₀ := by
      change Function.minimalPeriod E.faceStep (d₀, true) = Function.minimalPeriod M.facePerm d₀
      rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
      exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩
    intro i j hij
    change ((E.faceStep ^ i.1) (d₀, true)).1.edge = ((E.faceStep ^ j.1) (d₀, true)).1.edge at hij
    rw [Perm.coe_pow, Perm.coe_pow, hiter, hiter] at hij
    have hi : i.1 < Function.minimalPeriod M.facePerm d₀ := hper_eq ▸ i.2
    have hj : j.1 < Function.minimalPeriod M.facePerm d₀ := hper_eq ▸ j.2
    exact Fin.ext (hnd i.1 (List.mem_range.mpr hi) j.1 (List.mem_range.mpr hj) hij)
  rcases (EmbeddingScheme.faceWalkOf_eq_iff E).mp hwalk with hsc | hsc
  · exact (EmbeddingScheme.isEdgeSimpleFace_of_sameCycle hsc).mp hes_d₀
  · exact (isEdgeSimpleFace_revState_iff E p).mp
      ((EmbeddingScheme.isEdgeSimpleFace_of_sameCycle hsc).mp hes_d₀)

end StrongCriterionSec

/-- **Theorem 14 (step-indexed form)**: assuming every facial walk of
`dualSubgraphReembed hM h3 T` is edge-simple, `EmbeddingScheme.reembed M T` is strong iff for every
starting state `r`, the visited-edge lists `visitedEdges` at distinct steps along `r` are pairwise
disjoint. -/
theorem isStrong_reembed_iff_visitedEdges_pairwiseDisjoint
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hcubic : G.IsRegularOfDegree 3)
    (hsimple : ∀ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r) :
    (EmbeddingScheme.reembed M T).IsStrong ↔
      ∀ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
        Pairwise fun i₁ i₂ : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r) ↦
          List.Disjoint
            (visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1))
            (visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1)) := by
  let E := EmbeddingScheme.reembed M T
  let E_H := dualSubgraphReembed hM h3 T
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  constructor
  · intro hstrong r i₁ i₂ hne e he₁ he₂
    have he_dual : e ∈ (dualGraph M).edgeSet :=
      visitedEdges_subset_dualGraph_edgeSet hM h3 T _ he₁
    obtain ⟨e_G, he_bij⟩ := (dualEdgeBij hM h3).surjective ⟨e, he_dual⟩
    have he_val : (dualEdgeBij hM h3 e_G).1 = e := congrArg Subtype.val he_bij
    have he_notT : e_G.1 ∉ T := by
      intro hm
      obtain ⟨u, v, huv, huv_eq⟩ : ∃ u v : V, G.Adj u v ∧ s(u, v) = e_G.1 := by
        obtain ⟨x, hx⟩ := e_G
        induction x using Sym2.ind with
        | _ u v => exact ⟨u, v, hx, rfl⟩
      let d : G.Dart := ⟨(u, v), huv⟩
      have hd_edge : d.edge = e_G.1 := huv_eq
      have hdT : d.edge ∈ T := hd_edge.symm ▸ hm
      have hmemH : e ∈ (twistedSubgraph hM h3 T).edgeSet := by
        rw [twistedSubgraph_edgeSet, dualTwistedEdges_def]
        refine ⟨d, hdT, ?_⟩
        have he2 : e_G = ⟨d.edge, d.edge_mem⟩ := Subtype.ext hd_edge.symm
        rw [← he_val, he2, dualEdgeBij_apply_dart]
      exact visitedEdges_not_mem_twistedSubgraph hM h3 T _ he₁ hmemH
    obtain ⟨n₁, n₂, hne_n, hn₁, hn₂⟩ :=
      (visitedEdges_two_occurrences_iff_primal hM h3 T r he_notT).mpr
        ⟨i₁, i₂, hne, he_val ▸ he₁, he_val ▸ he₂⟩
    exact hne_n ((hstrong _).isEdgeSimpleFace (hn₁.trans hn₂.symm))
  · intro hdisj
    rw [E.isStrong_iff_forall_edgeSimple_of_cubic hcubic]
    intro p
    by_cases htw : FaceWalkHasTwisted M T (E.faceWalkOf p)
    · obtain ⟨q, hq_walk, hqT⟩ := htw
      let r := twistedStateEquiv hM h3 T ⟨q, hqT⟩
      have hx_walk : E.faceWalkOf ((twistedStateEquiv hM h3 T).symm r).1 = E.faceWalkOf p := by
        simpa [r] using hq_walk
      suffices hes : E.IsEdgeSimpleFace ((twistedStateEquiv hM h3 T).symm r).1 by
        rcases (EmbeddingScheme.faceWalkOf_eq_iff E).mp hx_walk with hsc | hsc
        · exact (EmbeddingScheme.isEdgeSimpleFace_of_sameCycle hsc).mp hes
        · exact (isEdgeSimpleFace_revState_iff E p).mp
            ((EmbeddingScheme.isEdgeSimpleFace_of_sameCycle hsc).mp hes)
      intro n₁ n₂ hn
      dsimp only [E] at hn
      obtain ⟨⟨i₁, ⟨j₁, hj₁⟩⟩, rfl⟩ := (primalBlockEquiv hM h3 T r).surjective n₁
      obtain ⟨⟨i₂, ⟨j₂, hj₂⟩⟩, rfl⟩ := (primalBlockEquiv hM h3 T r).surjective n₂
      by_cases heT : (EmbeddingScheme.reembed M T).faceWalkEdge
          ((twistedStateEquiv hM h3 T).symm r).1
          (primalBlockEquiv hM h3 T r ⟨i₁, ⟨j₁, hj₁⟩⟩).1 ∈ T
      · have hj1_0 : j₁ = 0 := by
          rcases j₁ with _ | j₁; · rfl
          · exact absurd heT (primalBlockEquiv_succ hM h3 T r i₁ hj₁).1
        have hj2_0 : j₂ = 0 := by
          rcases j₂ with _ | j₂; · rfl
          · exact absurd (by rw [← hn]; exact heT) (primalBlockEquiv_succ hM h3 T r i₂ hj₂).1
        subst hj1_0; subst hj2_0
        have hi_eq : i₁ = i₂ := by
          have h1 := (primalBlockEquiv_zero hM h3 T r i₁).2
          have h2 := (primalBlockEquiv_zero hM h3 T r i₂).2
          have hbij : (dualEdgeBij hM h3 ⟨_, ((E.faceWalkState _ _).1).edge_mem⟩).1 =
              (dualEdgeBij hM h3 ⟨_, ((E.faceWalkState _ _).1).edge_mem⟩).1 :=
            congrArg (fun x : G.edgeSet ↦ (dualEdgeBij hM h3 x).1) (Subtype.ext hn)
          have hedge : E_H.faceWalkEdge r i₁.1 = E_H.faceWalkEdge r i₂.1 := by
            have hsub := h1.symm.trans (hbij.trans h2)
            exact Sym2.map.injective Subtype.val_injective hsub
          exact hsimple r hedge
        subst hi_eq; rfl
      · rcases j₁ with _ | j₁
        · exact absurd (primalBlockEquiv_zero hM h3 T r i₁).1 heT
        rcases j₂ with _ | j₂
        · exact absurd (primalBlockEquiv_zero hM h3 T r i₂).1 (by rw [← hn]; exact heT)
        obtain ⟨_, hd1⟩ := primalBlockEquiv_succ hM h3 T r i₁ hj₁
        obtain ⟨_, hd2⟩ := primalBlockEquiv_succ hM h3 T r i₂ hj₂
        have hbij_eq : (visitedEdges hM h3 T (E_H.faceWalkState r i₁.1))[j₁]'(by
              simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₁) =
            (visitedEdges hM h3 T (E_H.faceWalkState r i₂.1))[j₂]'(by
              simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₂) := by
          rw [← hd1, ← hd2]
          exact congrArg (fun x : G.edgeSet ↦ (dualEdgeBij hM h3 x).1) (Subtype.ext hn)
        have hi_eq : i₁ = i₂ := by
          by_contra hi_ne
          have hmem1 := List.getElem_mem (l := visitedEdges hM h3 T (E_H.faceWalkState r i₁.1))
            (by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₁)
          have hmem2 := List.getElem_mem (l := visitedEdges hM h3 T (E_H.faceWalkState r i₂.1))
            (by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₂)
          exact hdisj r hi_ne hmem1 (by rw [hbij_eq]; exact hmem2)
        subst hi_eq
        have hj_eq : j₁ = j₂ := Fin.val_eq_of_eq <| List.nodup_iff_injective_getElem.mp
          (visitedEdges_nodup hM h3 T (E_H.faceWalkState r i₁.1))
          (a₁ := ⟨j₁, by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₁⟩)
          (a₂ := ⟨j₂, by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₂⟩) hbij_eq
        subst hj_eq; rfl
    · exact isEdgeSimpleFace_of_untwisted hM h3 T htw

/-- Predicate asserting that the visited-edge sets $M_1, \dots, M_\ell$ along a `DualFacialWalk`
are pairwise disjoint across distinct steps. -/
def DualWalkVisitedPairwiseDisjoint {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (w : DualFacialWalk hM h3 T) : Prop :=
  Quotient.liftOn w
    (fun s ↦ s.1.Pairwise fun a b ↦ List.Disjoint a.visited b.visited)
    (fun ⟨s₁, _⟩ ⟨s₂, _⟩ h ↦ propext <| by
      change (dualWalkSetoid hM h3 T).r _ _ at h
      rw [dualWalkSetoid_r_iff] at h
      have hsym : ∀ a b : DualVertexVisit M,
          List.Disjoint a.visited b.visited → List.Disjoint b.visited a.visited :=
        fun _ _ h ↦ h.symm
      rcases h with ⟨k, hrot | hrev⟩
      · rw [hrot, list_pairwise_rotate_iff hsym]
      · rw [hrev, list_pairwise_rotate_iff hsym, list_pairwise_reverse_map_rev_iff M])

theorem dualWalkVisitedPairwiseDisjoint_mk
    {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    DualWalkVisitedPairwiseDisjoint hM h3 T
        (Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩) ↔
      (dualWalkSeq hM h3 T r).Pairwise fun a b ↦ List.Disjoint a.visited b.visited := by
  dsimp only [DualWalkVisitedPairwiseDisjoint]
  rfl

/-- **Theorem 14 (`DualFacialWalk` form)**: assuming every facial walk of
`dualSubgraphReembed hM h3 T` is edge-simple, `EmbeddingScheme.reembed M T` is strong iff for every
dual facial walk $w \in \mathcal{D}(H_\mathcal{T})$, its visited-edge tuples are pairwise
disjoint. -/
theorem isStrong_reembed_iff_dualFacialWalk_pairwiseDisjoint
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hcubic : G.IsRegularOfDegree 3)
    (hsimple : ∀ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r) :
    (EmbeddingScheme.reembed M T).IsStrong ↔
      ∀ w : DualFacialWalk hM h3 T, DualWalkVisitedPairwiseDisjoint hM h3 T w := by
  rw [isStrong_reembed_iff_visitedEdges_pairwiseDisjoint hM h3 T hcubic hsimple]
  have hsym : ∀ a b : DualVertexVisit M,
      List.Disjoint a.visited b.visited → List.Disjoint b.visited a.visited := fun _ _ h ↦ h.symm
  constructor
  · intro hall w
    refine Quotient.inductionOn w fun ⟨s, r, hr⟩ ↦ ?_
    subst hr
    change DualWalkVisitedPairwiseDisjoint hM h3 T
      (Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩)
    rw [dualWalkVisitedPairwiseDisjoint_mk, list_pairwise_iff_ne_getElem hsym]
    intro i₁ i₂ hne
    have hlen : (dualWalkSeq hM h3 T r).length = (dualSubgraphReembed hM h3 T).faceWalkLen r :=
      dualWalkSeq_length hM h3 T r
    have h1 := @hall r (i₁.cast hlen) (i₂.cast hlen)
      (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    dsimp only [Fin.val_cast] at h1
    rwa [Fin.getElem_fin, Fin.getElem_fin, dualWalkSeq_getElem, dualWalkSeq_getElem,
      dualWalkEntry_visited, dualWalkEntry_visited]
  · intro hall r i₁ i₂ hne
    have hw := hall (Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩)
    rw [dualWalkVisitedPairwiseDisjoint_mk, list_pairwise_iff_ne_getElem hsym] at hw
    have hlen : (dualWalkSeq hM h3 T r).length = (dualSubgraphReembed hM h3 T).faceWalkLen r :=
      dualWalkSeq_length hM h3 T r
    have h1 := @hw (i₁.cast hlen.symm) (i₂.cast hlen.symm)
      (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    rw [Fin.getElem_fin, Fin.getElem_fin, dualWalkSeq_getElem, dualWalkSeq_getElem,
      dualWalkEntry_visited, dualWalkEntry_visited] at h1
    exact h1

private lemma reachable_snd_faceWalkState
    {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    ∀ k : ℕ, (twistedSubgraph hM h3 T).coe.Reachable r.1.snd
      ((dualSubgraphReembed hM h3 T).faceWalkState r k).1.snd
  | 0 => Reachable.refl _
  | k + 1 => by
    have ih := reachable_snd_faceWalkState hM h3 T r k
    have hf := (dualSubgraphReembed hM h3 T).fst_faceStep_fst
      ((dualSubgraphReembed hM h3 T).faceWalkState r k)
    rw [← (dualSubgraphReembed hM h3 T).faceWalkState_succ] at hf
    exact ih.trans (Adj.reachable (by
      rw [← hf]
      exact ((dualSubgraphReembed hM h3 T).faceWalkState r (k + 1)).1.adj))

/-- **Remark 15**: assuming every facial walk of `dualSubgraphReembed hM h3 T` is
edge-simple, if along every dual facial walk any two distinct steps `i₁ ≠ i₂` with nonempty visited
edges lie in distinct corner sector faces of `twistedSubgraphRotMap hM h3 T`, then
`EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_distinct_sectorFaces
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (hcubic : G.IsRegularOfDegree 3)
    (hsimple : ∀ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      (dualSubgraphReembed hM h3 T).IsEdgeSimpleFace r)
    (hdistinct : ∀ (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
      (i₁ i₂ : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r)),
      i₁ ≠ i₂ →
      visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1) ≠ [] →
      visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1) ≠ [] →
      dualCornerSectorFace hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1) ≠
        dualCornerSectorFace hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1)) :
    (EmbeddingScheme.reembed M T).IsStrong := by
  rw [isStrong_reembed_iff_visitedEdges_pairwiseDisjoint hM h3 T hcubic hsimple]
  intro r i₁ i₂ hne e he₁ he₂
  have hne1 : visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1) ≠ [] :=
    List.ne_nil_of_mem he₁
  have hne2 : visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1) ≠ [] :=
    List.ne_nil_of_mem he₂
  have hreach : (twistedSubgraph hM h3 T).coe.Reachable
      ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1).1.snd
      ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1).1.snd :=
    (reachable_snd_faceWalkState hM h3 T r i₁.1).symm.trans
      (reachable_snd_faceWalkState hM h3 T r i₂.1)
  exact hdistinct r i₁ i₂ hne hne1 hne2
    (dualCornerSectorFace_eq_of_mem_visitedEdges hM h3 T hreach he₁ he₂)

end Papers.arxiv_2407_17972
