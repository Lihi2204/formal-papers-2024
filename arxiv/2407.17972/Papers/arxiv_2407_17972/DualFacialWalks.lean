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

public import Papers.arxiv_2407_17972.VisitedDualEdges

import Mathlib.Tactic.Linarith

/-!
# Dual Facial Walks and the Primal–Dual Bijection

Formalizes dual facial walk sequences `DualFacialWalk` and the bijections
`dualFacialWalkPhi`/`dualFacialWalkPsi` from Section 3.1 of Weiß–Niemeyer (`arXiv:2407.17972`)
under standard Lean axioms:

1. **Annotated dual walk sequences (`dualWalkEntry`, `dualWalkSeq`)**: full period sequences
   `(w_0^{M_0}, ..., w_{\ell-1}^{M_{\ell-1}})` of dual vertex visits, injectivity on
   `(twistedSubgraph hM h3 T).coe.Dart × Bool`, and equivariance under cyclic shifts and reversal.
2. **Dihedral equivalence and `DualFacialWalk` (`DihedralDualRel`, `dualWalkSetoid`,
   `DualFacialWalk`)**: quotient by cyclic shift and reversal matching `dualSubgraphReembed` facial
   walks (`dualFacialWalkOfFaceWalk`).
3. **Primal–dual facial walk bijections (`dualFacialWalkPhi`, `dualFacialWalkPsi`)**:
   Lemma 9 identifying twisted primal facial walks of `EmbeddingScheme.reembed M T`
   with dual facial walks of `H_\mathcal{T}` in $G^\ast$.

## Main declarations

* `Papers.«arxiv-2407.17972».dualWalkEntry`,
  `Papers.«arxiv-2407.17972».dualWalkSeq`,
  `Papers.«arxiv-2407.17972».DihedralDualRel`,
  `Papers.«arxiv-2407.17972».dualWalkSetoid`,
  `Papers.«arxiv-2407.17972».DualFacialWalk`,
  `Papers.«arxiv-2407.17972».dualFacialWalkOfFaceWalk`,
  `Papers.«arxiv-2407.17972».dualFacialWalkPhi`,
  `Papers.«arxiv-2407.17972».dualFacialWalkPsi`.

## Source correspondence

* `main_final.tex`: Definition 7 (`L204-213`), Definition 8 (`L240-248`), Lemma 9 (`L252-257`).
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

private lemma faceWalkLen_faceWalkState {V : Type*} {G : SimpleGraph V} (E : EmbeddingScheme G)
    (p : G.Dart × Bool) (k : ℕ) : E.faceWalkLen (E.faceWalkState p k) = E.faceWalkLen p := by
  change Function.minimalPeriod E.faceStep ((E.faceStep ^ k) p) =
    Function.minimalPeriod E.faceStep p
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  rw [← Perm.mul_apply, ← pow_add, Nat.add_comm n k, pow_add, Perm.mul_apply]
  exact (E.faceStep ^ k).injective.eq_iff

private lemma perm_zpow_add_mul_minimalPeriod {α : Type*} (σ : Perm α) (x : α) (a q : ℤ) :
    (σ ^ (a + q * (Function.minimalPeriod σ x : ℤ))) x = (σ ^ a) x := by
  have hfix : Function.IsFixedPt (⇑(σ ^ (Function.minimalPeriod σ x : ℤ))) x := by
    rw [Function.IsFixedPt, zpow_natCast, Perm.coe_pow]; exact Function.iterate_minimalPeriod
  rw [zpow_add, Perm.mul_apply, mul_comm q _, zpow_mul, (hfix.perm_zpow q).eq]

section DualWalkSeqSec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
  (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))

/-- The `DualVertexVisit` entry at step `r` along a dual facial walk of
`dualSubgraphReembed hM h3 T`. -/
noncomputable def dualWalkEntry (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    DualVertexVisit M := ⟨r.1.snd.1, visitedEdges hM h3 T r⟩

@[simp] theorem dualWalkEntry_vertex (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (dualWalkEntry hM h3 T r).vertex = r.1.snd.1 := by
  simp [dualWalkEntry]

@[simp] theorem dualWalkEntry_visited (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (dualWalkEntry hM h3 T r).visited = visitedEdges hM h3 T r := by
  simp [dualWalkEntry]

/-- The full directed period sequence `(w_0^{M_0}, ..., w_{\ell-1}^{M_{\ell-1}})` of a dual
facial walk starting at `r`. -/
noncomputable def dualWalkSeq (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    List (DualVertexVisit M) :=
  List.ofFn fun i : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r) ↦
    dualWalkEntry hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1)

@[simp] theorem dualWalkSeq_length (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (dualWalkSeq hM h3 T r).length = (dualSubgraphReembed hM h3 T).faceWalkLen r := by
  simp [dualWalkSeq]

@[simp] theorem dualWalkSeq_getElem (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {i : ℕ} (hi : i < (dualWalkSeq hM h3 T r).length) :
    (dualWalkSeq hM h3 T r)[i] =
      dualWalkEntry hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i) := by
  simp [dualWalkSeq]

/-- Every dual facial walk of `dualSubgraphReembed hM h3 T` has length at least `2`. -/
theorem two_le_faceWalkLen_dualSubgraphReembed
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    2 ≤ (dualSubgraphReembed hM h3 T).faceWalkLen r := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have hpos := (dualSubgraphReembed hM h3 T).faceWalkLen_pos r
  have hne1 : (dualSubgraphReembed hM h3 T).faceWalkLen r ≠ 1 := fun h1 ↦ by
    have hper : (dualSubgraphReembed hM h3 T).faceStep r = r := by
      have hp : ((dualSubgraphReembed hM h3 T).faceStep^[
          (dualSubgraphReembed hM h3 T).faceWalkLen r]) r = r := Function.iterate_minimalPeriod
      rwa [h1, Function.iterate_one] at hp
    rcases r with ⟨e, _ | _⟩ <;> simp [EmbeddingScheme.faceStep_apply] at hper
  omega

private lemma dualWalkSeq_true_ne_false (e₁ : (twistedSubgraph hM h3 T).coe.Dart)
    (hvis : visitedEdges hM h3 T (e₁, true) = visitedEdges hM h3 T (e₁, false))
    (hnext : ((twistedSubgraphRotMap hM h3 T).rot e₁.symm).snd.1 =
      ((twistedSubgraphRotMap hM h3 T).rot⁻¹ e₁.symm).snd.1) : False := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have hrot_eq : (twistedSubgraphRotMap hM h3 T).rot e₁.symm =
      (twistedSubgraphRotMap hM h3 T).rot⁻¹ e₁.symm :=
    Dart.ext _ _ (Prod.ext
      ((twistedSubgraphRotMap hM h3 T).fst_rot _ |>.trans
        ((twistedSubgraphRotMap hM h3 T).fst_rot_inv _).symm) (Subtype.ext hnext))
  set L := Function.minimalPeriod (dualRotMap hM h3).rot (subDartIncl e₁.symm)
  set k₁ := dualReturnSteps hM h3 T (e₁, true)
  set k₂ := dualReturnSteps hM h3 T (e₁, false)
  have hLge3 : 3 ≤ L := dualRotMap_rot_period_ge_three hM h3 (subDartIncl e₁.symm)
  have hk₁_le : k₁ ≤ L := dualReturnSteps_le_facePeriod hM h3 T (e₁, true)
  have hk₂_le : k₂ ≤ L := dualReturnSteps_le_facePeriod hM h3 T (e₁, false)
  have hk₁_pos : 0 < k₁ := dualReturnSteps_pos hM h3 T (e₁, true)
  have hk₂_pos : 0 < k₂ := dualReturnSteps_pos hM h3 T (e₁, false)
  have hk_eq : k₁ = k₂ := by
    have hl := congrArg List.length hvis; simp only [visitedEdges_length] at hl
    change k₁ - 1 = k₂ - 1 at hl; omega
  have hspec₁ := subDartIncl_faceStep_dualSubgraphReembed hM h3 T (e₁, true)
  have hspec₂ := subDartIncl_faceStep_dualSubgraphReembed hM h3 T (e₁, false)
  simp only [EmbeddingScheme.faceStep_apply, EmbeddingScheme.signedRot_true,
    EmbeddingScheme.signedRot_false, dualSubgraphReembed_rotMap] at hspec₁ hspec₂
  rw [hrot_eq] at hspec₁
  have heq_it : (((dualRotMap hM h3).rot^[k₁]) (subDartIncl e₁.symm)) =
      ((((dualRotMap hM h3).rot⁻¹ : Perm (dualGraph M).Dart)^[k₂]) (subDartIncl e₁.symm)) :=
    hspec₁.symm.trans hspec₂
  rw [dualRotMap_rot_inv_iterate_eq_rot_sub hM h3 (subDartIncl e₁.symm) hk₂_le] at heq_it
  have hk₁_ge2 : 2 ≤ k₁ := by
    rcases eq_or_lt_of_le hk₁_le with hkL | hklt
    · omega
    · have := Function.iterate_injOn_Iio_minimalPeriod (f := (dualRotMap hM h3).rot)
        (x := subDartIncl e₁.symm) hklt (show L - k₂ < L by omega) heq_it
      omega
  have h0_1 : 0 < (visitedEdges hM h3 T (e₁, true)).length := by
    simp only [visitedEdges_length]; change 0 < k₁ - 1; omega
  have h0_2 : 0 < (visitedEdges hM h3 T (e₁, false)).length := by
    simp only [visitedEdges_length]; change 0 < k₂ - 1; omega
  have hhead : (visitedEdges hM h3 T (e₁, true))[0]'h0_1 =
      (visitedEdges hM h3 T (e₁, false))[0]'h0_2 := by
    have h0q := congrArg (·[0]?) hvis
    rwa [List.getElem?_eq_getElem h0_1, List.getElem?_eq_getElem h0_2, Option.some.injEq] at h0q
  simp only [visitedEdges_def, visitedDualDarts_def, List.getElem_map, List.getElem_ofFn,
    signedRot_true_eq, signedRot_false_eq, zero_add] at hhead
  rw [dualRotMap_rot_inv_iterate_eq_rot_sub hM h3 (subDartIncl e₁.symm) (by omega)] at hhead
  have := dualRotMap_rot_iterate_edge_injOn hM h3 (subDartIncl e₁.symm)
    (Set.mem_Iio.mpr (by omega : 1 < L)) (Set.mem_Iio.mpr (by omega : L - 1 < L)) hhead
  omega

private lemma dualWalkSeq_injective : Function.Injective (dualWalkSeq hM h3 T) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  intro r₁ r₂ heq
  obtain ⟨hlen, hget⟩ := List.ext_getElem_iff.mp heq
  simp only [dualWalkSeq_length] at hlen
  have hget' : ∀ i : ℕ, (hi : i < (dualSubgraphReembed hM h3 T).faceWalkLen r₁) →
      dualWalkEntry hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r₁ i) =
        dualWalkEntry hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r₂ i) := fun i hi ↦ by
    simpa [dualWalkSeq] using hget i (by simpa using hi) (by simpa [hlen] using hi)
  have h2_1 := two_le_faceWalkLen_dualSubgraphReembed hM h3 T r₁
  have hsnd : r₁.1.snd = r₂.1.snd := Subtype.ext <| by
    simpa [dualWalkEntry] using congrArg DualVertexVisit.vertex (hget' 0 (by omega))
  have hL1 : ∀ r : (twistedSubgraph hM h3 T).coe.Dart × Bool,
      ((dualSubgraphReembed hM h3 T).faceWalkState r
        ((dualSubgraphReembed hM h3 T).faceWalkLen r - 1)).1.snd = r.1.fst := fun r ↦ by
    have hpos := two_le_faceWalkLen_dualSubgraphReembed hM h3 T r
    have hst := (dualSubgraphReembed hM h3 T).fst_faceStep_fst
      ((dualSubgraphReembed hM h3 T).faceWalkState r
        ((dualSubgraphReembed hM h3 T).faceWalkLen r - 1))
    rw [← (dualSubgraphReembed hM h3 T).faceWalkState_succ, Nat.sub_add_cancel (by omega)] at hst
    have hper : (dualSubgraphReembed hM h3 T).faceWalkState r
        ((dualSubgraphReembed hM h3 T).faceWalkLen r) = r := by
      change ((dualSubgraphReembed hM h3 T).faceStep ^
        (dualSubgraphReembed hM h3 T).faceWalkLen r) r = r
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    rw [hper] at hst; exact hst.symm
  have hfst : r₁.1.fst = r₂.1.fst := Subtype.ext <| by
    have hlast := congrArg DualVertexVisit.vertex
      (hget' ((dualSubgraphReembed hM h3 T).faceWalkLen r₁ - 1) (by omega))
    have ha2 := hL1 r₂; rw [← hlen] at ha2
    dsimp only [dualWalkEntry] at hlast; rw [hL1 r₁, ha2] at hlast; exact hlast
  have hdart : r₁.1 = r₂.1 := Dart.ext _ _ (Prod.ext hfst hsnd)
  rcases r₁ with ⟨e₁, κ₁⟩; rcases r₂ with ⟨e₂, κ₂⟩; dsimp only at hdart; subst hdart
  cases κ₁ <;> cases κ₂
  · rfl
  · exfalso
    have h2' := two_le_faceWalkLen_dualSubgraphReembed hM h3 T (e₁, false)
    have hvis := congrArg DualVertexVisit.visited (hget' 0 (by omega))
    have hnext := congrArg DualVertexVisit.vertex (hget' 1 (by omega))
    simp only [dualWalkEntry, EmbeddingScheme.faceWalkState_zero,
      EmbeddingScheme.faceWalkState_succ, EmbeddingScheme.faceStep_apply,
      EmbeddingScheme.signedRot_false, EmbeddingScheme.signedRot_true,
      dualSubgraphReembed_rotMap] at hvis hnext
    exact dualWalkSeq_true_ne_false hM h3 T e₁ hvis.symm hnext.symm
  · exfalso
    have h2' := two_le_faceWalkLen_dualSubgraphReembed hM h3 T (e₁, true)
    have hvis := congrArg DualVertexVisit.visited (hget' 0 (by omega))
    have hnext := congrArg DualVertexVisit.vertex (hget' 1 (by omega))
    simp only [dualWalkEntry, EmbeddingScheme.faceWalkState_zero,
      EmbeddingScheme.faceWalkState_succ, EmbeddingScheme.faceStep_apply,
      EmbeddingScheme.signedRot_false, EmbeddingScheme.signedRot_true,
      dualSubgraphReembed_rotMap] at hvis hnext
    exact dualWalkSeq_true_ne_false hM h3 T e₁ hvis hnext
  · rfl

private lemma dualWalkSeq_faceWalkState (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) (k : ℕ) :
    dualWalkSeq hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r k) =
      (dualWalkSeq hM h3 T r).rotate k := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  apply List.ext_getElem (by simp [List.length_rotate, faceWalkLen_faceWalkState])
  intro i _ _
  simp only [List.getElem_rotate, dualWalkSeq, List.getElem_ofFn, List.length_ofFn]
  congr 1
  change ((dualSubgraphReembed hM h3 T).faceStep ^ i)
      (((dualSubgraphReembed hM h3 T).faceStep ^ k) r) =
    ((dualSubgraphReembed hM h3 T).faceStep ^
      ((i + k) % (dualSubgraphReembed hM h3 T).faceWalkLen r)) r
  rw [← Perm.mul_apply, ← pow_add, Perm.coe_pow, Perm.coe_pow]
  exact (Function.iterate_mod_minimalPeriod_eq
    (f := (dualSubgraphReembed hM h3 T).faceStep) (x := r) (n := i + k)).symm

private lemma dualWalkSeq_revState_faceStep (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualWalkSeq hM h3 T
        ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) =
      ((dualWalkSeq hM h3 T r).reverse.map DualVertexVisit.rev).rotate
        ((dualSubgraphReembed hM h3 T).faceWalkLen r - 1) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have hLge2 := two_le_faceWalkLen_dualSubgraphReembed hM h3 T r
  have hlen_r' : (dualSubgraphReembed hM h3 T).faceWalkLen
      ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) =
      (dualSubgraphReembed hM h3 T).faceWalkLen r := by
    rw [(dualSubgraphReembed hM h3 T).faceWalkLen_revState]
    exact faceWalkLen_faceWalkState (dualSubgraphReembed hM h3 T) r 1
  have hrev_state : ∀ i : ℕ,
      (dualSubgraphReembed hM h3 T).faceWalkState
        ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) i =
      (dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep
        ((dualSubgraphReembed hM h3 T).faceWalkState r
          (((dualSubgraphReembed hM h3 T).faceWalkLen r -
            i % (dualSubgraphReembed hM h3 T).faceWalkLen r) %
            (dualSubgraphReembed hM h3 T).faceWalkLen r))) := fun i ↦ by
    set L := (dualSubgraphReembed hM h3 T).faceWalkLen r
    change ((dualSubgraphReembed hM h3 T).faceStep ^ (i : ℤ))
      ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) = _
    have hz := (dualSubgraphReembed hM h3 T).revState_faceStep_zpow (-(i : ℤ))
      ((dualSubgraphReembed hM h3 T).faceStep r)
    rw [neg_neg] at hz; rw [← hz]; congr 1
    change ((dualSubgraphReembed hM h3 T).faceStep ^ (-(i : ℤ)))
        ((dualSubgraphReembed hM h3 T).faceStep r) =
      (dualSubgraphReembed hM h3 T).faceStep (((dualSubgraphReembed hM h3 T).faceStep ^
        ((L - i % L) % L : ℕ)) r)
    rw [← Perm.mul_apply, ← zpow_add_one, ← Perm.mul_apply, ← zpow_natCast, ← zpow_one_add]
    have hm_lt : i % L < L :=
      Nat.mod_lt i (by change 0 < (dualSubgraphReembed hM h3 T).faceWalkLen r; omega)
    have hdivz : ((i / L : ℕ) : ℤ) * (L : ℤ) + ((i % L : ℕ) : ℤ) = (i : ℤ) := by
      rw [mul_comm]; exact_mod_cast Nat.div_add_mod i L
    by_cases hm0 : i % L = 0
    · have hidx : (1 : ℤ) + (((L - i % L) % L : ℕ) : ℤ) =
          (-(i : ℤ) + 1) + ((i / L : ℕ) : ℤ) * (L : ℤ) := by
        rw [hm0, Nat.sub_zero, Nat.mod_self]; rw [hm0, Nat.cast_zero] at hdivz
        change (1 : ℤ) + 0 = (-(i : ℤ) + 1) + ((i / L : ℕ) : ℤ) * (L : ℤ)
        linarith
      rw [hidx]; exact (perm_zpow_add_mul_minimalPeriod _ r _ _).symm
    · have hsub : ((L - i % L : ℕ) : ℤ) = (L : ℤ) - ((i % L : ℕ) : ℤ) := by omega
      have hidx : (1 : ℤ) + (((L - i % L) % L : ℕ) : ℤ) =
          (-(i : ℤ) + 1) + ((i / L + 1 : ℕ) : ℤ) * (L : ℤ) := by
        rw [Nat.mod_eq_of_lt (by omega), hsub, Nat.cast_add, Nat.cast_one]
        linarith
      rw [hidx]; exact (perm_zpow_add_mul_minimalPeriod _ r _ _).symm
  apply List.ext_getElem (by simp [List.length_rotate, hlen_r'])
  intro i hi₁ _
  have hi : i < (dualSubgraphReembed hM h3 T).faceWalkLen r := by simpa [hlen_r'] using hi₁
  simp only [List.getElem_rotate, dualWalkSeq, List.getElem_map, List.getElem_reverse,
    List.getElem_ofFn, List.length_map, List.length_reverse, List.length_ofFn]
  set L := (dualSubgraphReembed hM h3 T).faceWalkLen r
  have hidx : L - 1 - (i + (L - 1)) % L = (L - i % L) % L := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)]
    · rw [Nat.mod_eq_of_lt hi, show i + (L - 1) = (i - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hidx, hrev_state i]
  refine DualVertexVisit.ext ?_ (visitedEdges_revState_faceStep hM h3 T _)
  change ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep
    ((dualSubgraphReembed hM h3 T).faceWalkState r ((L - i % L) % L)))).1.snd.1 = _
  have hf := (dualSubgraphReembed hM h3 T).fst_faceStep_fst
    ((dualSubgraphReembed hM h3 T).faceWalkState r ((L - i % L) % L))
  rw [EmbeddingScheme.revState_apply]; exact congrArg Subtype.val hf

/-- Dihedral equivalence (cyclic rotation + reversal) on valid dual walk sequences. -/
def DihedralDualRel
    (s₁ s₂ : {s : List (DualVertexVisit M) //
      ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool, dualWalkSeq hM h3 T r = s}) : Prop :=
  ∃ k : ℕ, s₁.1 = s₂.1.rotate k ∨ s₁.1 = (s₂.1.reverse.map DualVertexVisit.rev).rotate k

private lemma dihedralDualRel_iff_faceWalkOf_eq
    (r₁ r₂ : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    DihedralDualRel hM h3 T ⟨dualWalkSeq hM h3 T r₁, r₁, rfl⟩
        ⟨dualWalkSeq hM h3 T r₂, r₂, rfl⟩ ↔
      (dualSubgraphReembed hM h3 T).faceWalkOf r₁ =
        (dualSubgraphReembed hM h3 T).faceWalkOf r₂ := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Finite (twistedSubgraph hM h3 T).coe.Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  constructor
  · rintro ⟨k, hrot | hrev⟩
    · dsimp only [DihedralDualRel] at hrot
      rw [← dualWalkSeq_faceWalkState hM h3 T r₂ k] at hrot
      rw [dualWalkSeq_injective hM h3 T hrot, EmbeddingScheme.faceWalkOf_eq_iff]
      exact Or.inl ⟨-(k : ℤ), by
        change ((dualSubgraphReembed hM h3 T).faceStep ^ (-(k : ℤ)))
          (((dualSubgraphReembed hM h3 T).faceStep ^ k) r₂) = r₂
        rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    · dsimp only [DihedralDualRel] at hrev
      have hLpos := (dualSubgraphReembed hM h3 T).faceWalkLen_pos r₂
      have hlen : ((dualWalkSeq hM h3 T r₂).reverse.map DualVertexVisit.rev).length =
          (dualSubgraphReembed hM h3 T).faceWalkLen r₂ := by simp
      have hrot_rev : ((dualWalkSeq hM h3 T r₂).reverse.map DualVertexVisit.rev).rotate k =
          dualWalkSeq hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState
            ((dualSubgraphReembed hM h3 T).revState
              ((dualSubgraphReembed hM h3 T).faceStep r₂)) (k + 1)) := by
        rw [dualWalkSeq_faceWalkState hM h3 T _ (k + 1), dualWalkSeq_revState_faceStep,
          List.rotate_rotate, ← List.rotate_mod _ k, ← List.rotate_mod _ (_ + (k + 1)), hlen]
        congr 1
        rw [Nat.add_comm ((dualSubgraphReembed hM h3 T).faceWalkLen r₂ - 1) (k + 1),
          add_assoc, Nat.add_sub_cancel' hLpos, Nat.add_mod_right]
      rw [hrot_rev] at hrev; rw [dualWalkSeq_injective hM h3 T hrev]
      have hw₁ : (dualSubgraphReembed hM h3 T).faceWalkOf
          ((dualSubgraphReembed hM h3 T).faceWalkState
            ((dualSubgraphReembed hM h3 T).revState
              ((dualSubgraphReembed hM h3 T).faceStep r₂)) (k + 1)) =
          (dualSubgraphReembed hM h3 T).faceWalkOf ((dualSubgraphReembed hM h3 T).revState
            ((dualSubgraphReembed hM h3 T).faceStep r₂)) := by
        rw [EmbeddingScheme.faceWalkOf_eq_iff]
        exact Or.inl ⟨-(k + 1 : ℤ), by
          change ((dualSubgraphReembed hM h3 T).faceStep ^ (-(k + 1 : ℤ)))
            (((dualSubgraphReembed hM h3 T).faceStep ^ (k + 1)) _) = _
          rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
      rw [hw₁, (dualSubgraphReembed hM h3 T).faceWalkOf_revState,
        (dualSubgraphReembed hM h3 T).faceWalkOf_faceStep]
  · intro hfw; rw [EmbeddingScheme.faceWalkOf_eq_iff] at hfw
    rcases hfw with hsc | hsc
    · obtain ⟨k, hk⟩ := hsc.symm.exists_nat_pow_eq
      refine ⟨k, Or.inl ?_⟩
      change dualWalkSeq hM h3 T r₁ = (dualWalkSeq hM h3 T r₂).rotate k
      rw [← dualWalkSeq_faceWalkState hM h3 T r₂ k]
      change dualWalkSeq hM h3 T r₁ =
        dualWalkSeq hM h3 T (((dualSubgraphReembed hM h3 T).faceStep ^ k) r₂)
      rw [hk]
    · have hstep : (dualSubgraphReembed hM h3 T).faceStep.SameCycle
          ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r₂))
          ((dualSubgraphReembed hM h3 T).revState r₂) :=
        ⟨1, by rw [zpow_one, (dualSubgraphReembed hM h3 T).revState_faceStep]; simp⟩
      obtain ⟨k, hk⟩ := (hstep.trans hsc.symm).exists_nat_pow_eq
      refine ⟨k + ((dualSubgraphReembed hM h3 T).faceWalkLen r₂ - 1), Or.inr ?_⟩
      have hr₁ : r₁ = (dualSubgraphReembed hM h3 T).faceWalkState
          ((dualSubgraphReembed hM h3 T).revState
            ((dualSubgraphReembed hM h3 T).faceStep r₂)) k := by
        change r₁ = ((dualSubgraphReembed hM h3 T).faceStep ^ k) _
        rw [Perm.coe_pow]; exact hk.symm
      change dualWalkSeq hM h3 T r₁ =
        ((dualWalkSeq hM h3 T r₂).reverse.map DualVertexVisit.rev).rotate
          (k + ((dualSubgraphReembed hM h3 T).faceWalkLen r₂ - 1))
      rw [hr₁, dualWalkSeq_faceWalkState, dualWalkSeq_revState_faceStep, List.rotate_rotate,
        Nat.add_comm]

/-- Setoid identifying cyclic shifts and reversals of dual facial walk sequences. -/
def dualWalkSetoid :
    Setoid {s : List (DualVertexVisit M) //
      ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool, dualWalkSeq hM h3 T r = s} where
  r := DihedralDualRel hM h3 T
  iseqv :=
    { refl := fun ⟨_, r, hr⟩ ↦ by
        subst hr; exact (dihedralDualRel_iff_faceWalkOf_eq hM h3 T r r).mpr rfl
      symm := fun {s₁ s₂} h ↦ by
        rcases s₁ with ⟨_, r₁, rfl⟩; rcases s₂ with ⟨_, r₂, rfl⟩
        rw [dihedralDualRel_iff_faceWalkOf_eq] at h ⊢; exact h.symm
      trans := fun {s₁ s₂ s₃} h₁ h₂ ↦ by
        rcases s₁ with ⟨_, r₁, rfl⟩; rcases s₂ with ⟨_, r₂, rfl⟩; rcases s₃ with ⟨_, r₃, rfl⟩
        rw [dihedralDualRel_iff_faceWalkOf_eq] at h₁ h₂ ⊢; exact h₁.trans h₂ }

theorem dihedralDualRel_iff
    (s₁ s₂ : {s : List (DualVertexVisit M) //
      ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool, dualWalkSeq hM h3 T r = s}) :
    DihedralDualRel hM h3 T s₁ s₂ ↔
      ∃ k : ℕ, s₁.1 = s₂.1.rotate k ∨ s₁.1 = (s₂.1.reverse.map DualVertexVisit.rev).rotate k :=
  Iff.rfl

theorem dualWalkSetoid_r_iff
    (s₁ s₂ : {s : List (DualVertexVisit M) //
      ∃ r : (twistedSubgraph hM h3 T).coe.Dart × Bool, dualWalkSeq hM h3 T r = s}) :
    (dualWalkSetoid hM h3 T).r s₁ s₂ ↔
      ∃ k : ℕ, s₁.1 = s₂.1.rotate k ∨ s₁.1 = (s₂.1.reverse.map DualVertexVisit.rev).rotate k :=
  Iff.rfl

/-- A **dual facial walk** of $H_\mathcal{T}$ in $G^\ast$: an equivalence class of annotated
sequences $(w_1^{M_1}, \dots, w_\ell^{M_\ell})$ up to cyclic shift and reversal. -/
abbrev DualFacialWalk : Type _ := Quotient (dualWalkSetoid hM h3 T)

/-- Canonical equivalence between facial walks of `dualSubgraphReembed hM h3 T` and dual facial
walks `DualFacialWalk hM h3 T`. -/
noncomputable def dualFacialWalkOfFaceWalk :
    (dualSubgraphReembed hM h3 T).FaceWalk ≃ DualFacialWalk hM h3 T := by
  let E_H := dualSubgraphReembed hM h3 T
  let toDFW : E_H.DirFace → DualFacialWalk hM h3 T :=
    Quotient.lift (fun r ↦ Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩)
      fun r₁ r₂ hsc ↦ Quotient.sound ((dihedralDualRel_iff_faceWalkOf_eq hM h3 T r₁ r₂).mpr
        ((E_H.faceWalkOf_eq_iff).mpr (Or.inl hsc)))
  let f : E_H.FaceWalk → DualFacialWalk hM h3 T :=
    Quotient.lift toDFW fun d₁ d₂ hrel ↦ by
      rcases hrel with rfl | rfl
      · rfl
      · exact Quotient.inductionOn d₂ fun r ↦
          Quotient.sound ((dihedralDualRel_iff_faceWalkOf_eq hM h3 T _ r).mpr
            (E_H.faceWalkOf_revState r))
  refine Equiv.ofBijective f ⟨fun w₁ w₂ ↦ ?_, fun C ↦ ?_⟩
  · exact Quotient.inductionOn₂ w₁ w₂ fun d₁ d₂ ↦
      Quotient.inductionOn₂ d₁ d₂ fun r₁ r₂ h ↦
        (E_H.faceWalkOf_eq_iff).mpr ((E_H.faceWalkOf_eq_iff).mp
          ((dihedralDualRel_iff_faceWalkOf_eq hM h3 T r₁ r₂).mp (Quotient.exact h)))
  · refine Quotient.inductionOn C fun ⟨_, r, hr⟩ ↦ ?_
    subst hr; exact ⟨E_H.faceWalkOf r, rfl⟩

@[simp] theorem dualFacialWalkOfFaceWalk_faceWalkOf
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualFacialWalkOfFaceWalk hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkOf r) =
      Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩ := by
  dsimp only [dualFacialWalkOfFaceWalk]; rfl

/-- The bijection $\varphi : \mathcal{F}(\beta_\mathcal{T}(G)) \xrightarrow{\sim}
\mathcal{D}(H_\mathcal{T})$ between twisted primal facial walks of `EmbeddingScheme.reembed M T`
and dual facial walks `DualFacialWalk hM h3 T`. -/
noncomputable def dualFacialWalkPhi :
    {w : (EmbeddingScheme.reembed M T).FaceWalk // FaceWalkHasTwisted M T w} ≃
      DualFacialWalk hM h3 T :=
  (twistedFaceWalkEquiv hM h3 T).symm.trans (dualFacialWalkOfFaceWalk hM h3 T)

/-- The inverse bijection $\psi : \mathcal{D}(H_\mathcal{T}) \xrightarrow{\sim}
\mathcal{F}(\beta_\mathcal{T}(G))$. -/
noncomputable def dualFacialWalkPsi :
    DualFacialWalk hM h3 T ≃
      {w : (EmbeddingScheme.reembed M T).FaceWalk // FaceWalkHasTwisted M T w} :=
  (dualFacialWalkPhi hM h3 T).symm

@[simp] theorem dualFacialWalkPhi_faceWalkOf (x : {p : G.Dart × Bool // p.1.edge ∈ T}) :
    dualFacialWalkPhi hM h3 T ⟨(EmbeddingScheme.reembed M T).faceWalkOf x.1, x.1, rfl, x.2⟩ =
      Quotient.mk (dualWalkSetoid hM h3 T)
        ⟨dualWalkSeq hM h3 T (twistedStateEquiv hM h3 T x), twistedStateEquiv hM h3 T x, rfl⟩ := by
  have hw : ⟨(EmbeddingScheme.reembed M T).faceWalkOf x.1, x.1, rfl, x.2⟩ =
      twistedFaceWalkEquiv hM h3 T
        ((dualSubgraphReembed hM h3 T).faceWalkOf (twistedStateEquiv hM h3 T x)) :=
    Subtype.ext (twistedFaceWalkEquiv_apply_faceWalkOf hM h3 T x).symm
  rw [dualFacialWalkPhi, Equiv.trans_apply, hw, Equiv.symm_apply_apply]
  exact dualFacialWalkOfFaceWalk_faceWalkOf hM h3 T _

@[simp] theorem dualFacialWalkPsi_mk (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (dualFacialWalkPsi hM h3 T
      (Quotient.mk (dualWalkSetoid hM h3 T) ⟨dualWalkSeq hM h3 T r, r, rfl⟩)).1 =
      (EmbeddingScheme.reembed M T).faceWalkOf ((twistedStateEquiv hM h3 T).symm r).1 := by
  have h := dualFacialWalkPhi_faceWalkOf hM h3 T ((twistedStateEquiv hM h3 T).symm r)
  simp only [(twistedStateEquiv hM h3 T).apply_symm_apply] at h
  have hinv := congrArg (fun z : {w : (EmbeddingScheme.reembed M T).FaceWalk //
      FaceWalkHasTwisted M T w} ↦ z.1) ((dualFacialWalkPhi hM h3 T).symm_apply_eq.mpr h.symm)
  simpa [dualFacialWalkPsi] using hinv

end DualWalkSeqSec

end Papers.arxiv_2407_17972
