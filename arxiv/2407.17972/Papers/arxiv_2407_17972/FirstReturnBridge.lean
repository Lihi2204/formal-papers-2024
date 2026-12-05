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

public import Papers.arxiv_2407_17972.ReembeddingDefs
public import PaperLib.Combinatorics.SurfaceEmbedding.PetrieLaplacian

/-!
# First-Return Facial-Walk Bijection and the Euler–Laplacian Re-Embedding Bridge

This module establishes the first-return twisted-state correspondence and Euler–Laplacian surface
characterizations for re-embeddings of 3-connected finite planar graphs under standard Lean axioms:

1. **Twisted signed-dart bijection and first-return trajectories**: canonical embedding of primal
   twisted darts into the dual twisted subgraph (`twistedSubDart`), signed-dart bijection
   `twistedStateEquiv`, reversal conjugation (`twistedStateEquiv_revState`), minimal positive
   return step `twistedFirstReturnSteps`, explicit intermediate/landing state formulas, and orbit
   equivalence (`sameCycle_faceStep_twistedStateEquiv_iff`).
2. **Facial-walk decomposition**: partition of facial walks of `EmbeddingScheme.reembed M T` into
   twisted facial walks bijecting with facial walks of `dualSubgraphReembed hM h3 T`
   (`FaceWalkHasTwisted`, `twistedFaceWalkEquiv`) and untwisted facial walks bijecting with
   non-subgraph primal faces (`untwistedFaceWalkEquiv`).
3. **Petrie–Euler–Laplacian bridge and surface characterizations**: Petrie-walk orbit identity
   (`two_mul_natCard_dualSubgraphReembed_faceWalk`), exact Euler-characteristic formula
   `reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2`, and parity/rank characterizations for the
   projective plane, torus, and Klein bottle (`reembed_isOnProjectivePlane_iff_laplacianZMod2`,
   `reembed_isOnTorus_iff_laplacianZMod2`, `reembed_isOnKleinBottle_iff_laplacianZMod2`).

## Main declarations

* `Papers.«arxiv-2407.17972».twistedSubDart`, `Papers.«arxiv-2407.17972».twistedStateEquiv`,
  `Papers.«arxiv-2407.17972».twistedStateEquiv_revState`,
  `Papers.«arxiv-2407.17972».twistedFirstReturnSteps`,
  `Papers.«arxiv-2407.17972».twistedStateEquiv_faceStep_firstReturn`,
  `Papers.«arxiv-2407.17972».sameCycle_faceStep_twistedStateEquiv_iff`.
* `Papers.«arxiv-2407.17972».FaceWalkHasTwisted`,
  `Papers.«arxiv-2407.17972».twistedFaceWalkEquiv`,
  `Papers.«arxiv-2407.17972».untwistedFaceWalkEquiv`,
  `Papers.«arxiv-2407.17972».two_mul_natCard_dualSubgraphReembed_faceWalk`.
* `Papers.«arxiv-2407.17972».reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».reembed_isOnProjectivePlane_iff_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».reembed_isOnTorus_iff_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».reembed_isOnKleinBottle_iff_laplacianZMod2`.

## Source correspondence

* `main_final.tex`: Section 2.2 (`L121-135`), Theorem 4 (`L136-144`), Definition 7 (`L204-213`),
  Definition 8 (`L240-248`), Lemma 9 (`L252-257`).
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. First-Return Bijection on Twisted Signed Darts -/

/-- Canonical embedding of a primal dart with `d.edge ∈ T` as a dart of
`(twistedSubgraph hM h3 T).coe`. -/
@[expose] noncomputable def twistedSubDart {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) : (twistedSubgraph hM h3 T).coe.Dart :=
  (subDartEquiv (twistedSubgraph hM h3 T)).symm
    ⟨dualDartBij hM h3 d, (twistedSubgraph_adj_dualDartBij_iff hM h3 T d).mpr hd⟩

theorem twistedSubDart_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) :
    twistedSubDart hM h3 hd =
      (subDartEquiv (twistedSubgraph hM h3 T)).symm
        ⟨dualDartBij hM h3 d, (twistedSubgraph_adj_dualDartBij_iff hM h3 T d).mpr hd⟩ := rfl

@[simp, grind =] theorem subDartIncl_twistedSubDart {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) :
    subDartIncl (twistedSubDart hM h3 hd) = dualDartBij hM h3 d := by
  change (subDartEquiv _ ((subDartEquiv _).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem twistedSubDart_fst_val {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) :
    (twistedSubDart hM h3 hd).fst.1 = M.faceOf d := by
  rw [← subDartIncl_fst, subDartIncl_twistedSubDart, dualDartBij_fst]

@[simp, grind =] theorem twistedSubDart_snd_val {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) :
    (twistedSubDart hM h3 hd).snd.1 = M.faceOf d.symm := by
  rw [← subDartIncl_snd, subDartIncl_twistedSubDart, dualDartBij_snd]

@[simp, grind =] theorem twistedSubDart_symm {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) {T : Set (Sym2 V)}
    {d : G.Dart} (hd : d.edge ∈ T) :
    (twistedSubDart hM h3 hd).symm =
      twistedSubDart hM h3 (show d.symm.edge ∈ T by simpa using hd) := by
  apply subDartIncl_injective
  simp

/-- Canonical bijection between twisted signed darts `{p : G.Dart × Bool // p.1.edge ∈ T}` of `G`
and signed darts `(twistedSubgraph hM h3 T).coe.Dart × Bool` of the twisted dual subgraph:
* `(⟨(d, true), hd⟩) ↦ (twistedSubDart hM h3 (d := d.symm) _, true)`
* `(⟨(d, false), hd⟩) ↦ (twistedSubDart hM h3 (d := d) hd, false)`. -/
@[expose] noncomputable def twistedStateEquiv {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    {p : G.Dart × Bool // p.1.edge ∈ T} ≃ (twistedSubgraph hM h3 T).coe.Dart × Bool where
  toFun x :=
    if x.1.2 then
      (twistedSubDart hM h3 (d := x.1.1.symm) (by simpa using x.2), true)
    else
      (twistedSubDart hM h3 (d := x.1.1) x.2, false)
  invFun y :=
    let d₀ := (dualDartBij hM h3).symm (subDartIncl y.1)
    have hd₀ : d₀.edge ∈ T := by
      have hadj : (twistedSubgraph hM h3 T).Adj (dualDartBij hM h3 d₀).fst
          (dualDartBij hM h3 d₀).snd := by
        simpa [d₀] using y.1.adj
      exact (twistedSubgraph_adj_dualDartBij_iff hM h3 T d₀).mp hadj
    if y.2 then ⟨(d₀.symm, true), by simpa using hd₀⟩ else ⟨(d₀, false), hd₀⟩
  left_inv := fun ⟨⟨d, κ⟩, hd⟩ ↦ by
    cases κ <;> simp
  right_inv := fun ⟨e, κ⟩ ↦ by
    cases κ <;>
    · dsimp only
      ext1
      · apply subDartIncl_injective; simp
      · rfl

@[simp, grind =] theorem twistedStateEquiv_apply_true {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (d : G.Dart) (hd : d.edge ∈ T) :
    twistedStateEquiv hM h3 T ⟨(d, true), hd⟩ =
      (twistedSubDart hM h3 (d := d.symm) (by simpa using hd), true) := rfl

@[simp, grind =] theorem twistedStateEquiv_apply_false {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (d : G.Dart) (hd : d.edge ∈ T) :
    twistedStateEquiv hM h3 T ⟨(d, false), hd⟩ =
      (twistedSubDart hM h3 (d := d) hd, false) := rfl

@[simp, grind =] theorem twistedStateEquiv_snd {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    (twistedStateEquiv hM h3 T x).2 = x.1.2 := by
  rcases x with ⟨⟨d, _ | _⟩, hd⟩ <;> rfl

private lemma edge_fst_revState {V : Type*} {G : SimpleGraph V} (E : EmbeddingScheme G)
    (p : G.Dart × Bool) :
    (E.revState p).1.edge = p.1.edge := by
  rcases p with ⟨d, κ⟩
  simp [EmbeddingScheme.revState_apply]

/-- `twistedStateEquiv` conjugates `(EmbeddingScheme.reembed M T).revState` (restricted to twisted
states) to `(dualSubgraphReembed hM h3 T).revState`. -/
theorem twistedStateEquiv_revState {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    twistedStateEquiv hM h3 T
        ⟨(EmbeddingScheme.reembed M T).revState x.1,
          by rcases x with ⟨⟨d, κ⟩, hd⟩; simpa [EmbeddingScheme.revState_apply] using hd⟩ =
      (dualSubgraphReembed hM h3 T).revState (twistedStateEquiv hM h3 T x) := by
  rcases x with ⟨⟨d, κ⟩, hd⟩
  have hsig : (EmbeddingScheme.reembed M T).sig d = false :=
    (EmbeddingScheme.reembed_sig_eq_false_iff M T d).mpr hd
  cases κ <;> simp [hsig]

private lemma reembed_faceStep_iterate_true_aux {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (T : Set (Sym2 V)) (d : G.Dart) :
    ∀ {k : ℕ}, (∀ j : ℕ, 0 < j → j < k → ((M.facePerm^[j]) d).edge ∉ T) →
      ∀ j : ℕ, j < k →
        ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, true) = ((M.facePerm^[j]) d, true) := by
  intro k hmin j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), EmbeddingScheme.faceStep_apply,
      EmbeddingScheme.signedRot_true, EmbeddingScheme.reembed_rotMap,
      ← M.facePerm_apply, (Function.iterate_succ_apply' M.facePerm j d).symm]
    have hsig : (EmbeddingScheme.reembed M T).sig ((M.facePerm^[j + 1]) d) = true :=
      (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr (hmin (j + 1) (by omega) hj)
    rw [hsig]; rfl

private lemma rot_inv_symm_eq_facePerm_inv_symm {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (y : G.Dart) :
    M.rot⁻¹ y.symm = (M.facePerm⁻¹ y.symm).symm := by
  apply M.rot.injective
  rw [Perm.inv_def, M.rot.apply_symm_apply, ← M.facePerm_apply, Perm.inv_def,
    M.facePerm.apply_symm_apply]

private lemma reembed_faceStep_iterate_false_aux {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (T : Set (Sym2 V)) (d : G.Dart) :
    ∀ {k : ℕ},
      (∀ j : ℕ, 0 < j → j < k → (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).edge ∉ T) →
      ∀ j : ℕ, j < k →
        ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, false) =
          ((((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).symm, false) := by
  intro k hmin j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), EmbeddingScheme.faceStep_apply,
      EmbeddingScheme.signedRot_false, EmbeddingScheme.reembed_rotMap,
      rot_inv_symm_eq_facePerm_inv_symm, Dart.symm_symm,
      (Function.iterate_succ_apply' (M.facePerm⁻¹ : Perm G.Dart) j d.symm).symm]
    have hnot : ((((M.facePerm⁻¹ : Perm G.Dart)^[j + 1]) d.symm).symm).edge ∉ T := by
      simpa using hmin (j + 1) (by omega) hj
    have hsig : (EmbeddingScheme.reembed M T).sig
        ((((M.facePerm⁻¹ : Perm G.Dart)^[j + 1]) d.symm).symm) = true :=
      (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr hnot
    rw [hsig]; rfl

private lemma iterate_inv_eq_iterate_sub {α : Type*} (σ : Perm α) (x : α) :
    ∀ k j : ℕ, j ≤ k → ((σ⁻¹ : Perm α)^[j]) ((σ^[k]) x) = (σ^[k - j]) x
  | _, 0, _ => by simp
  | k, j + 1, hjk => by
    rw [Function.iterate_succ_apply', iterate_inv_eq_iterate_sub σ x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact σ.left_inv _

private lemma exists_twisted_firstReturn_full {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    ∃ k : ℕ, 0 < k ∧
      ∃ hx' : (((EmbeddingScheme.reembed M T).faceStep^[k]) x.1).1.edge ∈ T,
        twistedStateEquiv hM h3 T ⟨((EmbeddingScheme.reembed M T).faceStep^[k]) x.1, hx'⟩ =
          (dualSubgraphReembed hM h3 T).faceStep (twistedStateEquiv hM h3 T x) ∧
        ∀ j : ℕ, 0 < j → j < k →
          (((EmbeddingScheme.reembed M T).faceStep^[j]) x.1).1.edge ∉ T := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  rcases x with ⟨⟨d, κ⟩, hd⟩
  dsimp only at hd
  cases κ
  · -- Case `κ = false`
    let e₀ := twistedSubDart hM h3 hd
    let e₁ := (twistedSubgraphRotMap hM h3 T).rot⁻¹ e₀.symm
    have he₁_rot : (twistedSubgraphRotMap hM h3 T).rot e₁ = e₀.symm :=
      (twistedSubgraphRotMap hM h3 T).rot.apply_symm_apply e₀.symm
    obtain ⟨k, hk0, hkeq, hkmin⟩ := RotationMap.restrictSubgraph_rot_spec (dualRotMap hM h3)
      (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T) e₁
    change subDartIncl ((twistedSubgraphRotMap hM h3 T).rot e₁) = _ at hkeq
    rw [he₁_rot, subDartIncl_symm, subDartIncl_twistedSubDart, ← dualDartBij_symm_dart] at hkeq
    have hinv_k : subDartIncl e₁ =
        dualDartBij hM h3 (((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm) := by
      have h1 := congrArg (((dualRotMap hM h3).rot⁻¹ : Perm (dualGraph M).Dart)^[k]) hkeq
      rw [dualRotMap_rot_inv_iterate_dualDartBij,
        iterate_inv_eq_iterate_sub (dualRotMap hM h3).rot (subDartIncl e₁) k k le_rfl,
        Nat.sub_self, Function.iterate_zero_apply] at h1
      exact h1.symm
    have hmin_fp : ∀ j, 0 < j → j < k →
        (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).edge ∉ T := fun j hj0 hjk ↦ by
      have hsub : (((dualRotMap hM h3).rot⁻¹ : Perm (dualGraph M).Dart)^[j])
          (dualDartBij hM h3 d.symm) = ((dualRotMap hM h3).rot^[k - j]) (subDartIncl e₁) := by
        rw [hkeq, iterate_inv_eq_iterate_sub (dualRotMap hM h3).rot _ k j hjk.le]
      have hnadj := hkmin (k - j) (by omega) (by omega)
      rw [← hsub, dualRotMap_rot_inv_iterate_dualDartBij, twistedSubgraph_adj_dualDartBij_iff]
        at hnadj
      exact hnadj
    have hstep_pred : ((EmbeddingScheme.reembed M T).faceStep^[k - 1]) (d, false) =
        ((((M.facePerm⁻¹ : Perm G.Dart)^[k - 1]) d.symm).symm, false) :=
      reembed_faceStep_iterate_false_aux M T d hmin_fp (k - 1) (by omega)
    have hmem_k : ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm).edge ∈ T := by
      have hadj : (twistedSubgraph hM h3 T).Adj (subDartIncl e₁).fst (subDartIncl e₁).snd :=
        e₁.adj
      rw [hinv_k, twistedSubgraph_adj_dualDartBij_iff] at hadj
      simpa using hadj
    have hstep_k : ((EmbeddingScheme.reembed M T).faceStep^[k]) (d, false) =
        ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm, true) := by
      rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hstep_pred,
        EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_false,
        EmbeddingScheme.reembed_rotMap, rot_inv_symm_eq_facePerm_inv_symm, Dart.symm_symm,
        (Function.iterate_succ_apply' (M.facePerm⁻¹ : Perm G.Dart) (k - 1) d.symm).symm,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
      have hsig : (EmbeddingScheme.reembed M T).sig
          ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm) = false :=
        (EmbeddingScheme.reembed_sig_eq_false_iff M T _).mpr hmem_k
      rw [hsig]; rfl
    refine ⟨k, hk0, by rw [hstep_k]; exact hmem_k, ?_, fun j hj0 hjk ↦ ?_⟩
    · simp only [twistedStateEquiv_apply_false, EmbeddingScheme.faceStep_apply,
        EmbeddingScheme.signedRot_false, dualSubgraphReembed_rotMap, dualSubgraphReembed_sig]
      have hcongr : twistedStateEquiv hM h3 T
          ⟨((EmbeddingScheme.reembed M T).faceStep^[k]) (d, false),
            by rw [hstep_k]; exact hmem_k⟩ =
          twistedStateEquiv hM h3 T
            ⟨((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm, true), hmem_k⟩ := by
        congr 1; exact Subtype.ext hstep_k
      rw [hcongr, twistedStateEquiv_apply_true]
      refine Prod.ext (subDartIncl_injective (by simpa [e₁, e₀] using hinv_k.symm)) rfl
    · rw [reembed_faceStep_iterate_false_aux M T d hmin_fp j hjk]
      simpa using hmin_fp j hj0 hjk
  · -- Case `κ = true`
    let hd_symm : d.symm.edge ∈ T := by simpa using hd
    let e₀ := twistedSubDart hM h3 hd_symm
    obtain ⟨k, hk0, hkeq, hkmin⟩ := RotationMap.restrictSubgraph_rot_spec (dualRotMap hM h3)
      (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T) e₀.symm
    change subDartIncl ((twistedSubgraphRotMap hM h3 T).rot e₀.symm) = _ at hkeq
    have he₀_symm : subDartIncl e₀.symm = dualDartBij hM h3 d := by simp [e₀]
    rw [he₀_symm, dualRotMap_rot_iterate_dualDartBij] at hkeq
    have hmin_fp : ∀ j, 0 < j → j < k → ((M.facePerm^[j]) d).edge ∉ T := fun j hj0 hjk ↦ by
      have hnadj := hkmin j hj0 hjk
      rwa [he₀_symm, dualRotMap_rot_iterate_dualDartBij, twistedSubgraph_adj_dualDartBij_iff]
        at hnadj
    have hmem_k : ((M.facePerm^[k]) d).edge ∈ T := by
      have hadj := ((twistedSubgraphRotMap hM h3 T).rot e₀.symm).adj
      change (twistedSubgraph hM h3 T).Adj
        (subDartIncl ((twistedSubgraphRotMap hM h3 T).rot e₀.symm)).fst
        (subDartIncl ((twistedSubgraphRotMap hM h3 T).rot e₀.symm)).snd at hadj
      rwa [hkeq, twistedSubgraph_adj_dualDartBij_iff] at hadj
    have hstep_pred : ((EmbeddingScheme.reembed M T).faceStep^[k - 1]) (d, true) =
        ((M.facePerm^[k - 1]) d, true) :=
      reembed_faceStep_iterate_true_aux M T d hmin_fp (k - 1) (by omega)
    have hstep_k : ((EmbeddingScheme.reembed M T).faceStep^[k]) (d, true) =
        ((M.facePerm^[k]) d, false) := by
      rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hstep_pred,
        EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
        EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
        (Function.iterate_succ_apply' M.facePerm (k - 1) d).symm,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
      have hsig : (EmbeddingScheme.reembed M T).sig ((M.facePerm^[k]) d) = false :=
        (EmbeddingScheme.reembed_sig_eq_false_iff M T _).mpr hmem_k
      rw [hsig]; rfl
    refine ⟨k, hk0, by rw [hstep_k]; exact hmem_k, ?_, fun j hj0 hjk ↦ ?_⟩
    · simp only [twistedStateEquiv_apply_true, EmbeddingScheme.faceStep_apply,
        EmbeddingScheme.signedRot_true, dualSubgraphReembed_rotMap, dualSubgraphReembed_sig]
      have hcongr : twistedStateEquiv hM h3 T
          ⟨((EmbeddingScheme.reembed M T).faceStep^[k]) (d, true),
            by rw [hstep_k]; exact hmem_k⟩ =
          twistedStateEquiv hM h3 T ⟨((M.facePerm^[k]) d, false), hmem_k⟩ := by
        congr 1; exact Subtype.ext hstep_k
      rw [hcongr, twistedStateEquiv_apply_false]
      refine Prod.ext (subDartIncl_injective (by simpa [e₀] using hkeq.symm)) rfl
    · rw [reembed_faceStep_iterate_true_aux M T d hmin_fp j hjk]
      exact hmin_fp j hj0 hjk

private lemma exists_twisted_return_step {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    ∃ k : ℕ, 0 < k ∧ (((EmbeddingScheme.reembed M T).faceStep^[k]) x.1).1.edge ∈ T := by
  obtain ⟨k, hk0, hmem, _, _⟩ := exists_twisted_firstReturn_full hM h3 T x
  exact ⟨k, hk0, hmem⟩

/-- Number of primal `faceStep` steps from a twisted signed dart `x` until the first positive
return to a twisted edge in `T`. -/
noncomputable def twistedFirstReturnSteps {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_twisted_return_step hM h3 T x)

theorem twistedFirstReturnSteps_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    0 < twistedFirstReturnSteps hM h3 T x :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_twisted_return_step hM h3 T x)).1

theorem twistedFirstReturnSteps_edge_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    (((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T x]) x.1).1.edge ∈
      T :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_twisted_return_step hM h3 T x)).2

theorem twistedFirstReturnSteps_not_mem_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) {j : ℕ} (hj0 : 0 < j)
    (hjlt : j < twistedFirstReturnSteps hM h3 T x) :
    (((EmbeddingScheme.reembed M T).faceStep^[j]) x.1).1.edge ∉ T := fun hmem ↦
  @Nat.find_min _ (Classical.decPred _) (exists_twisted_return_step hM h3 T x) j hjlt ⟨hj0, hmem⟩

theorem twistedFirstReturnSteps_eq_of_minimal {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) {k : ℕ} (hk0 : 0 < k)
    (hkmem : (((EmbeddingScheme.reembed M T).faceStep^[k]) x.1).1.edge ∈ T)
    (hkmin : ∀ j : ℕ, 0 < j → j < k →
      (((EmbeddingScheme.reembed M T).faceStep^[j]) x.1).1.edge ∉ T) :
    twistedFirstReturnSteps hM h3 T x = k := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    exact twistedFirstReturnSteps_not_mem_of_lt hM h3 T x hk0 (Nat.lt_of_not_ge hlt) hkmem
  · by_contra hlt
    exact hkmin _ (twistedFirstReturnSteps_pos hM h3 T x) (Nat.lt_of_not_ge hlt)
      (twistedFirstReturnSteps_edge_mem hM h3 T x)

/-- Advancing `x` by `twistedFirstReturnSteps hM h3 T x` steps of `(reembed M T).faceStep`
corresponds under `twistedStateEquiv` to one step of `(dualSubgraphReembed hM h3 T).faceStep`. -/
theorem twistedStateEquiv_faceStep_firstReturn {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    twistedStateEquiv hM h3 T
        ⟨((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T x]) x.1,
          twistedFirstReturnSteps_edge_mem hM h3 T x⟩ =
      (dualSubgraphReembed hM h3 T).faceStep (twistedStateEquiv hM h3 T x) := by
  obtain ⟨k, hk0, hkmem, hstep, hkmin⟩ := exists_twisted_firstReturn_full hM h3 T x
  have hkeq := twistedFirstReturnSteps_eq_of_minimal hM h3 T x hk0 hkmem hkmin
  subst hkeq
  exact hstep

/-- Explicit untwisted intermediate trajectory starting from `(d, true)` (`d.edge ∈ T`). -/
theorem reembed_faceStep_iterate_true_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {d : G.Dart} (hd : d.edge ∈ T) {j : ℕ}
    (hj : j < twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩) :
    ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, true) = ((M.facePerm^[j]) d, true) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep : ((EmbeddingScheme.reembed M T).faceStep^[j + 1]) (d, true) =
        ((M.facePerm^[j + 1]) d,
          true == (EmbeddingScheme.reembed M T).sig ((M.facePerm^[j + 1]) d)) := by
      rw [Function.iterate_succ_apply', ih (by omega), EmbeddingScheme.faceStep_apply,
        EmbeddingScheme.signedRot_true, EmbeddingScheme.reembed_rotMap,
        ← M.facePerm_apply, (Function.iterate_succ_apply' M.facePerm j d).symm]
    have hnot : ((M.facePerm^[j + 1]) d).edge ∉ T := by
      have hm := twistedFirstReturnSteps_not_mem_of_lt hM h3 T ⟨(d, true), hd⟩ (by omega) hj
      rwa [hstep] at hm
    rw [hstep, (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr hnot]; rfl

/-- Explicit first-return landing state starting from `(d, true)` (`d.edge ∈ T`). -/
theorem reembed_faceStep_iterate_true_firstReturn {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {d : G.Dart} (hd : d.edge ∈ T) :
    ((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩])
        (d, true) =
      ((M.facePerm^[twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩]) d, false) := by
  set k := twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩
  have hk0 : 0 < k := twistedFirstReturnSteps_pos hM h3 T ⟨(d, true), hd⟩
  have hprev := reembed_faceStep_iterate_true_lt hM h3 T hd (j := k - 1) (by omega)
  have hstep : ((EmbeddingScheme.reembed M T).faceStep^[k]) (d, true) =
      ((M.facePerm^[k]) d, true == (EmbeddingScheme.reembed M T).sig ((M.facePerm^[k]) d)) := by
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
      EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
      (Function.iterate_succ_apply' M.facePerm (k - 1) d).symm,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
  have hmem : ((M.facePerm^[k]) d).edge ∈ T := by
    have hm := twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, true), hd⟩; rwa [hstep] at hm
  rw [hstep, (EmbeddingScheme.reembed_sig_eq_false_iff M T _).mpr hmem]; rfl

/-- Explicit untwisted intermediate trajectory starting from `(d, false)` (`d.edge ∈ T`). -/
theorem reembed_faceStep_iterate_false_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {d : G.Dart} (hd : d.edge ∈ T) {j : ℕ}
    (hj : j < twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩) :
    ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, false) =
      ((((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).symm, false) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ((EmbeddingScheme.reembed M T).faceStep^[j + 1]) (d, false) =
        ((((M.facePerm⁻¹ : Perm G.Dart)^[j + 1]) d.symm).symm,
          false == (EmbeddingScheme.reembed M T).sig
            ((((M.facePerm⁻¹ : Perm G.Dart)^[j + 1]) d.symm).symm)) := by
      rw [Function.iterate_succ_apply', ih (by omega), EmbeddingScheme.faceStep_apply,
        EmbeddingScheme.signedRot_false, EmbeddingScheme.reembed_rotMap,
        rot_inv_symm_eq_facePerm_inv_symm, Dart.symm_symm,
        (Function.iterate_succ_apply' (M.facePerm⁻¹ : Perm G.Dart) j d.symm).symm]
    have hnot : ((((M.facePerm⁻¹ : Perm G.Dart)^[j + 1]) d.symm).symm).edge ∉ T := by
      have hm := twistedFirstReturnSteps_not_mem_of_lt hM h3 T ⟨(d, false), hd⟩ (by omega) hj
      rwa [hstep] at hm
    rw [hstep, (EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr hnot]; rfl

/-- Explicit first-return landing state starting from `(d, false)` (`d.edge ∈ T`). -/
theorem reembed_faceStep_iterate_false_firstReturn {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {d : G.Dart} (hd : d.edge ∈ T) :
    ((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩])
        (d, false) =
      ((((M.facePerm⁻¹ : Perm G.Dart)^[twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩])
        d.symm).symm, true) := by
  set k := twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩
  have hk0 : 0 < k := twistedFirstReturnSteps_pos hM h3 T ⟨(d, false), hd⟩
  have hprev := reembed_faceStep_iterate_false_lt hM h3 T hd (j := k - 1) (by omega)
  have hstep : ((EmbeddingScheme.reembed M T).faceStep^[k]) (d, false) =
      ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm,
        false == (EmbeddingScheme.reembed M T).sig
          ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm)) := by
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
      EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_false,
      EmbeddingScheme.reembed_rotMap, rot_inv_symm_eq_facePerm_inv_symm, Dart.symm_symm,
      (Function.iterate_succ_apply' (M.facePerm⁻¹ : Perm G.Dart) (k - 1) d.symm).symm,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
  have hmem : ((((M.facePerm⁻¹ : Perm G.Dart)^[k]) d.symm).symm).edge ∈ T := by
    have hm := twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, false), hd⟩; rwa [hstep] at hm
  rw [hstep, (EmbeddingScheme.reembed_sig_eq_false_iff M T _).mpr hmem]; rfl

private lemma exists_nat_iterate_of_sameCycle {α : Type*} [Finite α] {σ : Perm α} {x y : α}
    (h : σ.SameCycle x y) : ∃ r : ℕ, (σ^[r]) x = y :=
  let ⟨r, hr⟩ := h.exists_nat_pow_eq; ⟨r, by rwa [← Perm.coe_pow]⟩

/-- Two twisted signed darts lie in the same primal `faceStep`-cycle if and only if their images
under `twistedStateEquiv` lie in the same `(dualSubgraphReembed hM h3 T).faceStep`-cycle. -/
theorem sameCycle_faceStep_twistedStateEquiv_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (x y : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    (EmbeddingScheme.reembed M T).faceStep.SameCycle x.1 y.1 ↔
      (dualSubgraphReembed hM h3 T).faceStep.SameCycle
        (twistedStateEquiv hM h3 T x) (twistedStateEquiv hM h3 T y) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).coe.Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  constructor
  · intro hsc
    obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
    clear hsc; revert x
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro x hr
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [Subtype.ext hr]
      · let k := twistedFirstReturnSteps hM h3 T x
        have hk0 : 0 < k := twistedFirstReturnSteps_pos hM h3 T x
        have hkr : k ≤ r := by
          by_contra hlt
          exact twistedFirstReturnSteps_not_mem_of_lt hM h3 T x hrpos (Nat.lt_of_not_ge hlt)
            (hr ▸ y.2)
        let x₁ : {p : G.Dart × Bool // p.1.edge ∈ T} :=
          ⟨((EmbeddingScheme.reembed M T).faceStep^[k]) x.1,
            twistedFirstReturnSteps_edge_mem hM h3 T x⟩
        have hr' : ((EmbeddingScheme.reembed M T).faceStep^[r - k]) x₁.1 = y.1 := by
          change ((EmbeddingScheme.reembed M T).faceStep^[r - k])
            (((EmbeddingScheme.reembed M T).faceStep^[k]) x.1) = y.1
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkr, hr]
        exact Perm.SameCycle.trans ⟨1, (twistedStateEquiv_faceStep_firstReturn hM h3 T x).symm⟩
          (ih (r - k) (by omega) x₁ hr')
  · intro hsc
    obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
    clear hsc; revert x
    induction r with
    | zero => intro x hr; rw [(twistedStateEquiv hM h3 T).injective hr]
    | succ r ih =>
      intro x hr
      let k := twistedFirstReturnSteps hM h3 T x
      let x₁ : {p : G.Dart × Bool // p.1.edge ∈ T} :=
        ⟨((EmbeddingScheme.reembed M T).faceStep^[k]) x.1,
          twistedFirstReturnSteps_edge_mem hM h3 T x⟩
      have hr' : ((dualSubgraphReembed hM h3 T).faceStep^[r]) (twistedStateEquiv hM h3 T x₁) =
          twistedStateEquiv hM h3 T y := by
        rw [twistedStateEquiv_faceStep_firstReturn hM h3 T x,
          (Function.iterate_succ_apply (dualSubgraphReembed hM h3 T).faceStep r
            (twistedStateEquiv hM h3 T x)).symm, hr]
      exact Perm.SameCycle.trans ⟨k, by rw [zpow_natCast, Perm.coe_pow]⟩ (ih x₁ hr')

/-! ### 2. Facial-Walk Decomposition -/

/-- Predicate characterizing facial walks of `EmbeddingScheme.reembed M T` that traverse at least
one twisted edge in `T`. -/
@[expose] def FaceWalkHasTwisted {V : Type*} {G : SimpleGraph V} (M : RotationMap G)
    (T : Set (Sym2 V)) (w : (EmbeddingScheme.reembed M T).FaceWalk) : Prop :=
  ∃ p : G.Dart × Bool, (EmbeddingScheme.reembed M T).faceWalkOf p = w ∧ p.1.edge ∈ T

theorem faceWalkHasTwisted_def {V : Type*} {G : SimpleGraph V} (M : RotationMap G)
    (T : Set (Sym2 V)) (w : (EmbeddingScheme.reembed M T).FaceWalk) :
    FaceWalkHasTwisted M T w =
      (∃ p : G.Dart × Bool, (EmbeddingScheme.reembed M T).faceWalkOf p = w ∧ p.1.edge ∈ T) := rfl

@[simp, grind =] theorem faceWalkHasTwisted_faceWalkOf_iff {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (T : Set (Sym2 V)) (p : G.Dart × Bool) :
    FaceWalkHasTwisted M T ((EmbeddingScheme.reembed M T).faceWalkOf p) ↔
      ∃ q : G.Dart × Bool,
        (EmbeddingScheme.reembed M T).faceStep.SameCycle p q ∧ q.1.edge ∈ T := by
  constructor
  · rintro ⟨q, hq, hmem⟩
    rcases (EmbeddingScheme.faceWalkOf_eq_iff _).mp hq with hsc | hsc
    · exact ⟨q, hsc.symm, hmem⟩
    · refine ⟨(EmbeddingScheme.reembed M T).revState q, ?_, by rwa [edge_fst_revState]⟩
      obtain ⟨n, hn⟩ := hsc.symm
      have h := congrArg (EmbeddingScheme.reembed M T).revState hn
      rw [(EmbeddingScheme.reembed M T).revState_faceStep_zpow,
        (EmbeddingScheme.reembed M T).revState_revState] at h
      exact ⟨-n, h⟩
  · rintro ⟨q, hsc, hmem⟩
    exact ⟨q, (EmbeddingScheme.faceWalkOf_eq_iff _).mpr (Or.inl hsc.symm), hmem⟩

/-- Canonical bijection between facial walks of `dualSubgraphReembed hM h3 T` and facial walks of
`EmbeddingScheme.reembed M T` containing at least one twisted edge. -/
noncomputable def twistedFaceWalkEquiv {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (dualSubgraphReembed hM h3 T).FaceWalk ≃
      {w : (EmbeddingScheme.reembed M T).FaceWalk // FaceWalkHasTwisted M T w} := by
  let E := EmbeddingScheme.reembed M T
  let E_H := dualSubgraphReembed hM h3 T
  let Φ := twistedStateEquiv hM h3 T
  let toTwisted (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
      {w : E.FaceWalk // FaceWalkHasTwisted M T w} :=
    ⟨E.faceWalkOf (Φ.symm r).1, ⟨(Φ.symm r).1, rfl, (Φ.symm r).2⟩⟩
  have hiff : ∀ r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      toTwisted r₁ = toTwisted r₂ ↔ E_H.faceWalkOf r₁ = E_H.faceWalkOf r₂ := fun r₁ r₂ ↦ by
    rw [Subtype.ext_iff]; dsimp only [toTwisted]
    rw [EmbeddingScheme.faceWalkOf_eq_iff, EmbeddingScheme.faceWalkOf_eq_iff]
    let x₁ := Φ.symm r₁
    let x₂ := Φ.symm r₂
    let x₂_rev : {p : G.Dart × Bool // p.1.edge ∈ T} :=
      ⟨E.revState x₂.1, (edge_fst_revState E x₂.1).symm ▸ x₂.2⟩
    have h1 := sameCycle_faceStep_twistedStateEquiv_iff hM h3 T x₁ x₂
    have h2 := sameCycle_faceStep_twistedStateEquiv_iff hM h3 T x₁ x₂_rev
    have hx₂_rev : Φ x₂_rev = E_H.revState r₂ := by
      rw [← Φ.apply_symm_apply r₂]; exact twistedStateEquiv_revState hM h3 T x₂
    rw [Φ.apply_symm_apply r₁, Φ.apply_symm_apply r₂] at h1
    rw [Φ.apply_symm_apply r₁, hx₂_rev] at h2
    exact or_congr h1 h2
  let fDir : E_H.DirFace → {w : E.FaceWalk // FaceWalkHasTwisted M T w} :=
    Quotient.lift toTwisted fun r₁ r₂ hsc ↦ (hiff r₁ r₂).mpr
      ((EmbeddingScheme.faceWalkOf_eq_iff E_H).mpr (Or.inl hsc))
  let fWalk : E_H.FaceWalk → {w : E.FaceWalk // FaceWalkHasTwisted M T w} :=
    Quotient.lift fDir fun d₁ d₂ hrel ↦ by
      rcases hrel with rfl | rfl
      · rfl
      · exact Quotient.inductionOn d₂ fun r ↦
          (hiff (E_H.revState r) r).mpr (E_H.faceWalkOf_revState r)
  refine Equiv.ofBijective fWalk ⟨fun w₁ w₂ ↦ ?_, ?_⟩
  · exact Quotient.inductionOn₂ w₁ w₂ fun d₁ d₂ ↦
      Quotient.inductionOn₂ d₁ d₂ fun r₁ r₂ h ↦ (hiff r₁ r₂).mp h
  · rintro ⟨w, p, rfl, hp⟩
    refine ⟨E_H.faceWalkOf (Φ ⟨p, hp⟩), ?_⟩
    change toTwisted (Φ ⟨p, hp⟩) = ⟨E.faceWalkOf p, _⟩; simp [toTwisted]

@[simp, grind =] theorem twistedFaceWalkEquiv_apply_faceWalkOf {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    (twistedFaceWalkEquiv hM h3 T
        ((dualSubgraphReembed hM h3 T).faceWalkOf (twistedStateEquiv hM h3 T x))).1 =
      (EmbeddingScheme.reembed M T).faceWalkOf x.1 := by
  change (EmbeddingScheme.reembed M T).faceWalkOf
    ((twistedStateEquiv hM h3 T).symm (twistedStateEquiv hM h3 T x)).1 = _
  simp

private lemma untwisted_faceStep_iterate {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {d : G.Dart} (hf : M.faceOf d ∉ (twistedSubgraph hM h3 T).verts) (j : ℕ) :
    ((EmbeddingScheme.reembed M T).faceStep^[j]) (d, true) = ((M.facePerm^[j]) d, true) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, EmbeddingScheme.faceStep_apply,
      EmbeddingScheme.signedRot_true, EmbeddingScheme.reembed_rotMap,
      ← M.facePerm_apply, (Function.iterate_succ_apply' M.facePerm j d).symm]
    have hnot : ((M.facePerm^[j + 1]) d).edge ∉ T := fun hmem ↦
      hf ((mem_twistedSubgraph_verts_iff hM h3 T).mpr
        ⟨(M.facePerm^[j + 1]) d, M.faceOf_facePerm_iterate (j + 1) d, hmem⟩)
    rw [(EmbeddingScheme.reembed_sig_eq_true_iff M T _).mpr hnot]; rfl

/-- Canonical bijection between untwisted primal faces
`{f : M.Face // f ∉ (twistedSubgraph hM h3 T).verts}` and facial walks of
`EmbeddingScheme.reembed M T` that contain no twisted edges. -/
noncomputable def untwistedFaceWalkEquiv {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    {f : M.Face // f ∉ (twistedSubgraph hM h3 T).verts} ≃
      {w : (EmbeddingScheme.reembed M T).FaceWalk // ¬ FaceWalkHasTwisted M T w} := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let E := EmbeddingScheme.reembed M T
  let H := twistedSubgraph hM h3 T
  have hnot_tw : ∀ (d : G.Dart), M.faceOf d ∉ H.verts →
      ¬ FaceWalkHasTwisted M T (E.faceWalkOf (d, true)) := fun d hf htw ↦ by
    obtain ⟨q, hsc, hqT⟩ := (faceWalkHasTwisted_faceWalkOf_iff M T (d, true)).mp htw
    obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
    rw [untwisted_faceStep_iterate hM h3 T hf r] at hr; subst hr
    exact hf ((mem_twistedSubgraph_verts_iff hM h3 T).mpr
      ⟨(M.facePerm^[r]) d, M.faceOf_facePerm_iterate r d, hqT⟩)
  have hiff : ∀ (d₁ d₂ : G.Dart), M.faceOf d₁ ∉ H.verts → M.faceOf d₂ ∉ H.verts →
      (E.faceWalkOf (d₁, true) = E.faceWalkOf (d₂, true) ↔ M.faceOf d₁ = M.faceOf d₂) := by
    intro d₁ d₂ hf₁ hf₂
    rw [EmbeddingScheme.faceWalkOf_eq_iff, M.faceOf_eq_iff]
    refine ⟨?_, fun hsc ↦ ?_⟩
    · rintro (hsc | hsc)
      · obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
        rw [untwisted_faceStep_iterate hM h3 T hf₁ r] at hr
        exact ⟨r, by rw [zpow_natCast, Perm.coe_pow]; exact congrArg Prod.fst hr⟩
      · obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
        rw [untwisted_faceStep_iterate hM h3 T hf₁ r] at hr
        have hd₂_not : d₂.edge ∉ T := fun hm ↦
          hf₂ ((mem_twistedSubgraph_verts_iff hM h3 T).mpr ⟨d₂, rfl, hm⟩)
        have hsig₂ : E.sig d₂ = true :=
          (EmbeddingScheme.reembed_sig_eq_true_iff M T d₂).mpr hd₂_not
        simp [hsig₂] at hr
    · obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle hsc
      refine Or.inl ⟨r, ?_⟩
      rw [zpow_natCast, Perm.coe_pow, untwisted_faceStep_iterate hM h3 T hf₁ r, hr]
  let fStep (fallback : {w : E.FaceWalk // ¬ FaceWalkHasTwisted M T w}) (d : G.Dart) :
      {w : E.FaceWalk // ¬ FaceWalkHasTwisted M T w} :=
    if hd : M.faceOf d ∉ H.verts then ⟨E.faceWalkOf (d, true), hnot_tw d hd⟩ else fallback
  have hfStep_congr : ∀ (fallback : {w : E.FaceWalk // ¬ FaceWalkHasTwisted M T w})
      (d₁ d₂ : G.Dart), M.facePerm.SameCycle d₁ d₂ → fStep fallback d₁ = fStep fallback d₂ := by
    intro fallback d₁ d₂ hsc
    have hfeq : M.faceOf d₁ = M.faceOf d₂ := M.faceOf_eq_iff.mpr hsc
    by_cases hd₁ : M.faceOf d₁ ∉ H.verts
    · have hd₂ : M.faceOf d₂ ∉ H.verts := hfeq ▸ hd₁
      dsimp only [fStep]
      rw [dite_eq_left_of_eq_true (eq_true hd₁), dite_eq_left_of_eq_true (eq_true hd₂)]
      exact Subtype.ext ((hiff d₁ d₂ hd₁ hd₂).mpr hfeq)
    · have hd₂ : ¬ M.faceOf d₂ ∉ H.verts := hfeq ▸ hd₁
      dsimp only [fStep]
      rw [dite_eq_right_iff.mpr fun h ↦ (hd₁ h).elim, dite_eq_right_iff.mpr fun h ↦ (hd₂ h).elim]
  let fMap (x : {f : M.Face // f ∉ H.verts}) : {w : E.FaceWalk // ¬ FaceWalkHasTwisted M T w} :=
    let hne : Nonempty {w : E.FaceWalk // ¬ FaceWalkHasTwisted M T w} := by
      rcases x with ⟨f, hf⟩; revert hf
      exact Quotient.inductionOn f fun d hd ↦ ⟨⟨E.faceWalkOf (d, true), hnot_tw d hd⟩⟩
    Quotient.liftOn x.1 (fStep (Classical.choice hne)) (hfStep_congr (Classical.choice hne))
  have hfMap_faceOf : ∀ (d : G.Dart) (hd : M.faceOf d ∉ H.verts),
      fMap ⟨M.faceOf d, hd⟩ = ⟨E.faceWalkOf (d, true), hnot_tw d hd⟩ := fun d hd ↦ by
    change fStep _ d = _; dsimp only [fStep]; exact dite_eq_left_of_eq_true (eq_true hd)
  refine Equiv.ofBijective fMap ⟨?_, ?_⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
    refine Subtype.ext ?_; revert hf₁ hf₂ h
    refine Quotient.inductionOn₂ f₁ f₂ fun d₁ d₂ ↦ ?_
    change ∀ (hf₁ : M.faceOf d₁ ∉ H.verts) (hf₂ : M.faceOf d₂ ∉ H.verts),
      fMap ⟨M.faceOf d₁, hf₁⟩ = fMap ⟨M.faceOf d₂, hf₂⟩ → M.faceOf d₁ = M.faceOf d₂
    intro hf₁ hf₂ h
    rw [hfMap_faceOf d₁ hf₁, hfMap_faceOf d₂ hf₂, Subtype.mk.injEq] at h
    exact (hiff d₁ d₂ hf₁ hf₂).mp h
  · rintro ⟨w, hw⟩
    obtain ⟨⟨d, κ⟩, rfl⟩ : ∃ p : G.Dart × Bool, E.faceWalkOf p = w :=
      Quotient.inductionOn w fun dirF ↦ Quotient.inductionOn dirF fun p ↦ ⟨p, rfl⟩
    obtain ⟨d₀, hwalk₀⟩ : ∃ d₀ : G.Dart, E.faceWalkOf (d₀, true) = E.faceWalkOf (d, κ) := by
      cases κ
      · have hd_not : d.edge ∉ T := fun hm ↦ hw ⟨(d, false), rfl, hm⟩
        have hsig : E.sig d = true := (EmbeddingScheme.reembed_sig_eq_true_iff M T d).mpr hd_not
        have hrev : E.revState (d, false) = (d.symm, true) := by simp [hsig]
        exact ⟨d.symm, hrev ▸ E.faceWalkOf_revState (d, false)⟩
      · exact ⟨d, rfl⟩
    have hw₀ : ¬ FaceWalkHasTwisted M T (E.faceWalkOf (d₀, true)) := hwalk₀.symm ▸ hw
    have hf₀ : M.faceOf d₀ ∉ H.verts := fun hmem ↦ by
      obtain ⟨d', hd', hd'T⟩ := (mem_twistedSubgraph_verts_iff hM h3 T).mp hmem
      obtain ⟨r, hr⟩ := exists_nat_iterate_of_sameCycle (M.faceOf_eq_iff.mp hd'.symm)
      have hex : ∃ j : ℕ, ((M.facePerm^[j]) d₀).edge ∈ T := ⟨r, hr ▸ hd'T⟩
      let j₀ := Nat.find hex
      have hj₀_mem : ((M.facePerm^[j₀]) d₀).edge ∈ T := Nat.find_spec hex
      rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
      · rw [hj0] at hj₀_mem; exact hw₀ ⟨(d₀, true), rfl, hj₀_mem⟩
      · have hmin : ∀ i : ℕ, 0 < i → i < j₀ → ((M.facePerm^[i]) d₀).edge ∉ T :=
          fun i _ hilt hm ↦ Nat.find_min hex hilt hm
        have hprev := reembed_faceStep_iterate_true_aux M T d₀ hmin (j₀ - 1) (by omega)
        have hland : ((E.faceStep^[j₀]) (d₀, true)).1 = (M.facePerm^[j₀]) d₀ := by
          rw [show j₀ = (j₀ - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
            EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
            EmbeddingScheme.reembed_rotMap, ← M.facePerm_apply,
            (Function.iterate_succ_apply' M.facePerm (j₀ - 1) d₀).symm,
            Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos]
        exact hw₀ ((faceWalkHasTwisted_faceWalkOf_iff M T (d₀, true)).mpr
          ⟨(E.faceStep^[j₀]) (d₀, true), ⟨j₀, by rw [zpow_natCast, Perm.coe_pow]⟩,
            hland.symm ▸ hj₀_mem⟩)
    exact ⟨⟨M.faceOf d₀, hf₀⟩,
      Subtype.ext ((congrArg Subtype.val (hfMap_faceOf d₀ hf₀)).trans hwalk₀)⟩

/-! ### 3. Petrie–Euler–Laplacian Bridge and Surface Characterizations -/

/-- Twice the number of facial walks of `dualSubgraphReembed hM h3 T` equals the Petrie-walk orbit
count of `twistedSubgraphRotMap hM h3 T`. -/
theorem two_mul_natCard_dualSubgraphReembed_faceWalk {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    2 * Nat.card (dualSubgraphReembed hM h3 T).FaceWalk =
      orbitCount (twistedSubgraphRotMap hM h3 T).petrieStep := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  let ρ := twistedSubgraphRotMap hM h3 T
  let E_H := dualSubgraphReembed hM h3 T
  rw [E_H.two_mul_natCard_faceWalk, TauCeti.orbitCount_def]
  have hsq : ∀ e : (twistedSubgraph hM h3 T).coe.Dart,
      (E_H.faceStep ^ (2 : ℤ)) (e, true) = (ρ.petrieStep e, true) := fun e ↦ by
    change E_H.faceStep (E_H.faceStep (e, true)) = (ρ.petrieStep e, true)
    simp [E_H, ρ, EmbeddingScheme.faceStep_apply, RotationMap.petrieStep_apply]
  have hsq_inv : ∀ e : (twistedSubgraph hM h3 T).coe.Dart,
      (E_H.faceStep ^ (-2 : ℤ)) (e, true) = (ρ.petrieStep⁻¹ e, true) := fun e ↦ by
    apply (E_H.faceStep ^ (2 : ℤ)).injective
    have hmul : (E_H.faceStep ^ (2 : ℤ)) ((E_H.faceStep ^ (-2 : ℤ)) (e, true)) = (e, true) := by
      rw [← Perm.mul_apply, ← zpow_add, show (2 : ℤ) + -2 = 0 by omega, zpow_zero, Perm.one_apply]
    rw [hmul, hsq]; simp
  have heven : ∀ (k : ℤ) (e : (twistedSubgraph hM h3 T).coe.Dart),
      (E_H.faceStep ^ (2 * k)) (e, true) = ((ρ.petrieStep ^ k) e, true) := fun k ↦ by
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
  have hparity : ∀ (n : ℤ) (e : (twistedSubgraph hM h3 T).coe.Dart),
      ((E_H.faceStep ^ n) (e, true)).2 = decide (Even n) := fun n e ↦ by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, heven]; simp
    · rw [add_comm (2 * k) 1, zpow_add, zpow_one, Perm.mul_apply, heven,
        EmbeddingScheme.faceStep_apply]; simp [E_H]
  have hsc : ∀ e₁ e₂ : (twistedSubgraph hM h3 T).coe.Dart,
      E_H.faceStep.SameCycle (e₁, true) (e₂, true) ↔ ρ.petrieStep.SameCycle e₁ e₂ := fun e₁ e₂ ↦
    ⟨fun ⟨n, hn⟩ ↦ by
      obtain ⟨k, rfl⟩ : Even n := of_decide_eq_true (hparity n e₁ ▸ congrArg Prod.snd hn)
      rw [show k + k = 2 * k by omega, heven] at hn; exact ⟨k, congrArg Prod.fst hn⟩,
     fun ⟨k, hk⟩ ↦ ⟨2 * k, by rw [heven, hk]⟩⟩
  let φ : Quotient (Perm.SameCycle.setoid ρ.petrieStep) → E_H.DirFace :=
    Quotient.lift (fun e ↦ E_H.dirFaceOf (e, true)) fun e₁ e₂ h ↦
      (E_H.dirFaceOf_eq_iff).mpr ((hsc e₁ e₂).mpr h)
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨fun q₁ q₂ ↦ ?_, fun f ↦ ?_⟩)).symm
  · exact Quotient.inductionOn₂ q₁ q₂ fun e₁ e₂ h ↦
      Quotient.sound ((hsc e₁ e₂).mp ((E_H.dirFaceOf_eq_iff).mp h))
  · refine Quotient.inductionOn f fun ⟨e, κ⟩ ↦ ?_
    cases κ
    · refine ⟨Quotient.mk _ (ρ.rot⁻¹ e.symm), ?_⟩
      have hstep : E_H.faceStep (e, false) = (ρ.rot⁻¹ e.symm, true) := by
        simp [E_H, ρ, EmbeddingScheme.faceStep_apply]
      change E_H.dirFaceOf (ρ.rot⁻¹ e.symm, true) = E_H.dirFaceOf (e, false)
      rw [← hstep, E_H.dirFaceOf_faceStep]
    · exact ⟨Quotient.mk _ e, rfl⟩

private lemma natCard_subtype_add_compl {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card]
  have hc1 := Fintype.card_subtype_compl p
  have hc2 := Fintype.card_subtype_le p
  omega

/-- **Euler–Laplacian Re-Embedding Formula**: for any spherical rotation map `M` on a finite
3-connected graph `G` and any edge subset `T : Set (Sym2 V)`, the Euler characteristic of
`EmbeddingScheme.reembed M T` equals `2 - finrank_{𝔽₂}(range (laplacianZMod2 H_T))`. -/
theorem reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2 {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableEq (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] :
    (EmbeddingScheme.reembed M T).eulerChar =
      2 - (Module.finrank (ZMod 2)
        (LinearMap.range (laplacianZMod2 (twistedSubgraph hM h3 T).coe)) : ℤ) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (EmbeddingScheme.reembed M T).DirFace := Quotient.finite _
  have _ : Finite (EmbeddingScheme.reembed M T).FaceWalk := Quotient.finite _
  have hsplit_fw : Nat.card (EmbeddingScheme.reembed M T).FaceWalk =
      Nat.card {w : (EmbeddingScheme.reembed M T).FaceWalk // FaceWalkHasTwisted M T w} +
        Nat.card {w : (EmbeddingScheme.reembed M T).FaceWalk // ¬ FaceWalkHasTwisted M T w} :=
    (natCard_subtype_add_compl (FaceWalkHasTwisted M T)).symm
  have hcard_tw :
      Nat.card {w : (EmbeddingScheme.reembed M T).FaceWalk // FaceWalkHasTwisted M T w} =
        Nat.card (dualSubgraphReembed hM h3 T).FaceWalk :=
    (Nat.card_congr (twistedFaceWalkEquiv hM h3 T)).symm
  have hcard_untw :
      Nat.card {w : (EmbeddingScheme.reembed M T).FaceWalk // ¬ FaceWalkHasTwisted M T w} =
        Nat.card {f : M.Face // f ∉ (twistedSubgraph hM h3 T).verts} :=
    (Nat.card_congr (untwistedFaceWalkEquiv hM h3 T)).symm
  have hsplit_face :
      Nat.card (twistedSubgraph hM h3 T).verts +
        Nat.card {f : M.Face // f ∉ (twistedSubgraph hM h3 T).verts} = Nat.card M.Face :=
    natCard_subtype_add_compl (fun f : M.Face ↦ f ∈ (twistedSubgraph hM h3 T).verts)
  have hpetrie := orbitCount_petrieStep_add_two_mul_finrank_laplacianZMod2
    (twistedSubgraph_no_isolated hM h3 T) (twistedSubgraphRotMap_isSpherical hM h3 T)
  rw [← two_mul_natCard_dualSubgraphReembed_faceWalk hM h3 T, ← Nat.card_eq_fintype_card]
    at hpetrie
  have heuler_G := spherical_euler_formula hM h3
  rw [EmbeddingScheme.eulerChar_def]
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
    (Nat.card (EmbeddingScheme.reembed M T).FaceWalk : ℤ) = _
  rw [hsplit_fw, hcard_tw, hcard_untw]
  omega

/-- Characterization of projective-plane re-embeddings in terms of odd dual vertex degree and
$\mathbb{F}_2$-Laplacian rank `1`. -/
theorem reembed_isOnProjectivePlane_iff_laplacianZMod2 {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableEq (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] :
    (EmbeddingScheme.reembed M T).IsOnProjectivePlane ↔
      (∃ v : (twistedSubgraph hM h3 T).verts, Odd ((twistedSubgraph hM h3 T).coe.degree v)) ∧
        Module.finrank (ZMod 2)
          (LinearMap.range (laplacianZMod2 (twistedSubgraph hM h3 T).coe)) = 1 := by
  change ¬ (EmbeddingScheme.reembed M T).IsOrientable ∧
    (EmbeddingScheme.reembed M T).eulerChar = 1 ↔ _
  rw [reembed_isOrientable_iff_even_degree hM h3 T,
    reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2 hM h3 T]
  push Not
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Characterization of torus re-embeddings in terms of even dual vertex degrees and
$\mathbb{F}_2$-Laplacian rank `2`. -/
theorem reembed_isOnTorus_iff_laplacianZMod2 {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableEq (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] :
    (EmbeddingScheme.reembed M T).IsOnTorus ↔
      (∀ v : (twistedSubgraph hM h3 T).verts, Even ((twistedSubgraph hM h3 T).coe.degree v)) ∧
        Module.finrank (ZMod 2)
          (LinearMap.range (laplacianZMod2 (twistedSubgraph hM h3 T).coe)) = 2 := by
  change (EmbeddingScheme.reembed M T).IsOrientable ∧
    (EmbeddingScheme.reembed M T).eulerChar = 0 ↔ _
  rw [reembed_isOrientable_iff_even_degree hM h3 T,
    reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2 hM h3 T]
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Characterization of Klein-bottle re-embeddings in terms of odd dual vertex degree and
$\mathbb{F}_2$-Laplacian rank `2`. -/
theorem reembed_isOnKleinBottle_iff_laplacianZMod2 {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableEq (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] :
    (EmbeddingScheme.reembed M T).IsOnKleinBottle ↔
      (∃ v : (twistedSubgraph hM h3 T).verts, Odd ((twistedSubgraph hM h3 T).coe.degree v)) ∧
        Module.finrank (ZMod 2)
          (LinearMap.range (laplacianZMod2 (twistedSubgraph hM h3 T).coe)) = 2 := by
  change ¬ (EmbeddingScheme.reembed M T).IsOrientable ∧
    (EmbeddingScheme.reembed M T).eulerChar = 0 ↔ _
  rw [reembed_isOrientable_iff_even_degree hM h3 T,
    reembed_eulerChar_eq_two_sub_finrank_laplacianZMod2 hM h3 T]
  push Not
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

end Papers.arxiv_2407_17972
