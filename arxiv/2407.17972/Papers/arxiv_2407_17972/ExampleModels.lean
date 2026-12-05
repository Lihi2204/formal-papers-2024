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
# Finite Cubic Rotation-Map Models for Worked Examples

Reusable finite computational models on `Fin n × Fin 3` for cubic planar graphs, spherical face
labelings, dual twisted subgraphs isomorphic to $K_{2,2}$, primal re-embedding facial walks, and
dual corner visited edges used in Examples `ex:torus` and `ex:dualcycle` of `arXiv:2407.17972`.

## Main declarations

* `Papers.«arxiv-2407.17972».anyFin3`, `Papers.«arxiv-2407.17972».cubic_isRegular`,
  `Papers.«arxiv-2407.17972».cubicDartEquiv`, `Papers.«arxiv-2407.17972».cubicRotModel`,
  `Papers.«arxiv-2407.17972».cubicSymmModel`, `Papers.«arxiv-2407.17972».cubicRotMap`.
* `Papers.«arxiv-2407.17972».faceEquivOfModel`,
  `Papers.«arxiv-2407.17972».isSpherical_of_cubicFaceEquiv`,
  `Papers.«arxiv-2407.17972».cubic_dualGraph_adj_iff`,
  `Papers.«arxiv-2407.17972».cubic_twistedSubgraph_adj_iff`,
  `Papers.«arxiv-2407.17972».cubic_mem_twistedSubgraph_verts_iff`.
* `Papers.«arxiv-2407.17972».cubicReembedStepM`,
  `Papers.«arxiv-2407.17972».reembed_faceStep_conjugate`,
  `Papers.«arxiv-2407.17972».isStrong_of_cubicModel`, `Papers.«arxiv-2407.17972».cubicK22Iso`,
  `Papers.«arxiv-2407.17972».cubicK22_isOnTorus`,
  `Papers.«arxiv-2407.17972».cubic_firstReturn_step_eq`,
  `Papers.«arxiv-2407.17972».cubic_mem_dualCornerVisitedEdges_iff`.

## Source correspondence

* `main_final.tex`: Example 5 (`L151-157`), Example 10 (`L283-291`), Example 16 (`L359-367`).
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjModel (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-- Boolean existential quantifier over `Fin 3`. -/
@[expose] def anyFin3 (p : Fin 3 → Bool) : Bool := p 0 || p 1 || p 2

theorem anyFin3_eq_true (p : Fin 3 → Bool) :
    anyFin3 p = true ↔ ∃ i : Fin 3, p i = true := by
  simp only [anyFin3, Bool.or_eq_true]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rintro ((h | h) | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
  · fin_cases i <;> [exact .inl (.inl hi); exact .inl (.inr hi); exact .inr hi]

theorem cubic_isRegular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) : G.IsRegularOfDegree 3 := fun u ↦ by
  have hnb : G.neighborFinset u = Finset.univ.image (nbr u) := by
    ext v; simp [mem_neighborFinset, hadj u v, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_image_of_injective _ (hinj u),
    Finset.card_fin]

/-- Equivalence between `Fin n × Fin 3` and `G.Dart` via a neighbor list `nbr`. -/
@[expose] def cubicDartEquiv {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) : (Fin n × Fin 3) ≃ G.Dart where
  toFun x := ⟨(x.1, nbr x.1 x.2), (hadj x.1 _).mpr ⟨x.2, rfl⟩⟩
  invFun d :=
    (d.fst, if nbr d.fst 0 = d.snd then 0 else if nbr d.fst 1 = d.snd then 1 else 2)
  left_inv := fun ⟨u, i⟩ ↦ by
    have h01 := (hinj u).ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := (hinj u).ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 := (hinj u).ne (by decide : (1 : Fin 3) ≠ 2)
    fin_cases i
    · simp
    · simp [ite_eq_right_iff.mpr fun h ↦ absurd h h01]
    · simp [ite_eq_right_iff.mpr fun h ↦ absurd h h02, ite_eq_right_iff.mpr fun h ↦ absurd h h12]
  right_inv := fun ⟨⟨u, v⟩, h⟩ ↦ Dart.ext _ _ (Prod.ext rfl <| by
    obtain ⟨i, hi⟩ := (hadj u v).mp h; dsimp only; split_ifs with h0 h1
    · exact h0
    · exact h1
    · fin_cases i <;> [exact absurd hi h0; exact absurd hi h1; exact hi])

@[simp] theorem cubicDartEquiv_edge {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) (x : Fin n × Fin 3) :
    (cubicDartEquiv G nbr hadj hinj x).edge = s(x.1, nbr x.1 x.2) := rfl

@[simp] theorem cubicDartEquiv_fst {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) (x : Fin n × Fin 3) :
    (cubicDartEquiv G nbr hadj hinj x).fst = x.1 := rfl

@[simp] theorem cubicDartEquiv_snd {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) (x : Fin n × Fin 3) :
    (cubicDartEquiv G nbr hadj hinj x).snd = nbr x.1 x.2 := rfl

/-- Cyclic shift model permutation on `Fin n × Fin 3`. -/
@[expose] def cubicRotModel (n : ℕ) : Perm (Fin n × Fin 3) where
  toFun x := (x.1, finRotate 3 x.2)
  invFun x := (x.1, (finRotate 3).symm x.2)
  left_inv := fun ⟨_, i⟩ ↦ Prod.ext rfl ((finRotate 3).symm_apply_apply i)
  right_inv := fun ⟨_, i⟩ ↦ Prod.ext rfl ((finRotate 3).apply_symm_apply i)

/-- Dart reversal model on `Fin n × Fin 3`. -/
@[expose] def cubicSymmModel {n : ℕ} (nbr : Fin n → Fin 3 → Fin n) (x : Fin n × Fin 3) :
    Fin n × Fin 3 :=
  let v := nbr x.1 x.2
  (v, if nbr v 0 = x.1 then 0 else if nbr v 1 = x.1 then 1 else 2)

theorem cubicDartEquiv_symmModel {n : ℕ} (G : SimpleGraph (Fin n))
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) (x : Fin n × Fin 3) :
    cubicDartEquiv G nbr hadj hinj (cubicSymmModel nbr x) =
      (cubicDartEquiv G nbr hadj hinj x).symm := by
  obtain ⟨j, hj⟩ := hsym x.1 (nbr x.1 x.2) ⟨x.2, rfl⟩
  refine Dart.ext _ _ (Prod.ext rfl ?_)
  dsimp only [cubicDartEquiv, cubicSymmModel, Dart.symm]; split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases j <;> [exact absurd hj h0; exact absurd hj h1; exact hj]

/-- Dart reversal permutation on `Fin n × Fin 3`. -/
@[expose] def cubicSymmModelPerm {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) : Perm (Fin n × Fin 3) where
  toFun := cubicSymmModel nbr
  invFun := cubicSymmModel nbr
  left_inv x := (cubicDartEquiv G nbr hadj hinj).injective <| by
    rw [cubicDartEquiv_symmModel G nbr hadj hsym hinj,
      cubicDartEquiv_symmModel G nbr hadj hsym hinj, Dart.symm_symm]
  right_inv x := (cubicDartEquiv G nbr hadj hinj).injective <| by
    rw [cubicDartEquiv_symmModel G nbr hadj hsym hinj,
      cubicDartEquiv_symmModel G nbr hadj hsym hinj, Dart.symm_symm]

/-- Rotation map induced by a cubic neighbor list `nbr` via `cubicDartEquiv`. -/
def cubicRotMap {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) : RotationMap G where
  rot := (cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n)
  fst_rot d := by
    obtain ⟨x, rfl⟩ := (cubicDartEquiv G nbr hadj hinj).surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
  sameCycle_rot {d₁ d₂} hfst := by
    obtain ⟨⟨u₁, i₁⟩, rfl⟩ := (cubicDartEquiv G nbr hadj hinj).surjective d₁
    obtain ⟨⟨u₂, i₂⟩, rfl⟩ := (cubicDartEquiv G nbr hadj hinj).surjective d₂
    change u₁ = u₂ at hfst; subst hfst
    have h0 : ∀ i : Fin 3, (cubicRotModel n).SameCycle (u₁, 0) (u₁, i) := fun i ↦ by
      fin_cases i <;> [exact ⟨(0 : ℕ), rfl⟩; exact ⟨(1 : ℕ), rfl⟩; exact ⟨(2 : ℕ), rfl⟩]
    obtain ⟨k, hk⟩ := (h0 i₁).symm.trans (h0 i₂); refine ⟨k, ?_⟩
    have hz : (cubicDartEquiv G nbr hadj hinj).permCongr ((cubicRotModel n) ^ k) =
        ((cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n)) ^ k := by
      simpa only [Equiv.permCongrHom_coe] using
        map_zpow (cubicDartEquiv G nbr hadj hinj).permCongrHom (cubicRotModel n) k
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]

theorem permCongr_iterate {α β : Type*} (e : α ≃ β) (σ : Perm α) (k : ℕ) (x : α) :
    ((e.permCongr σ)^[k]) (e x) = e ((σ^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem permCongr_minimalPeriod {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]; intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, permCongr_iterate, e.injective.eq_iff]

theorem minimalPeriod_eq_of_spec {α : Type*} [Finite α] (σ : Perm α) (x : α) {k : ℕ}
    (hk0 : 0 < k) (hk : (σ^[k]) x = x) (hmin : ∀ j : Fin k, 0 < j.1 → (σ^[j.1]) x ≠ x) :
    Function.minimalPeriod σ x = k := by
  refine le_antisymm (Nat.le_of_dvd hk0 (Function.IsPeriodicPt.minimalPeriod_dvd hk)) ?_
  by_contra hlt
  exact hmin ⟨_, Nat.lt_of_not_ge hlt⟩
    (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x))
    (Function.isPeriodicPt_minimalPeriod σ x).eq

theorem cubicRotMap_facePerm_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) :
    (cubicRotMap G nbr hadj hinj).facePerm = (cubicDartEquiv G nbr hadj hinj).permCongr
      (cubicRotModel n * cubicSymmModelPerm G nbr hadj hsym hinj) := by
  ext d : 1; obtain ⟨x, rfl⟩ := (cubicDartEquiv G nbr hadj hinj).surjective d
  rw [RotationMap.facePerm_apply, ← cubicDartEquiv_symmModel G nbr hadj hsym hinj x,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change (cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n) _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- Face bijection `(cubicRotMap G nbr hadj hinj).Face ≃ Fin F` from a face-label invariant. -/
def faceEquivOfModel {n F B : ℕ} (G : SimpleGraph (Fin n))
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) (faceStepM : Fin n × Fin 3 → Fin n × Fin 3)
    (hstep : ∀ x, faceStepM x = cubicRotModel n (cubicSymmModel nbr x))
    (label : Fin n × Fin 3 → Fin F) (rep : Fin F → Fin n × Fin 3)
    (hinv : ∀ x, label (faceStepM x) = label x) (hrep : ∀ f, label (rep f) = f)
    (hreach : ∀ x, ∃ k : Fin B, (faceStepM^[k.1]) (rep (label x)) = x) :
    (cubicRotMap G nbr hadj hinj).Face ≃ Fin F := by
  let M := cubicRotMap G nbr hadj hinj; let eD := cubicDartEquiv G nbr hadj hinj
  let fPerm : Perm (Fin n × Fin 3) := cubicRotModel n * cubicSymmModelPerm G nbr hadj hsym hinj
  have hfp_eq : M.facePerm = eD.permCongr fPerm := cubicRotMap_facePerm_eq G nbr hadj hsym hinj
  have hf_iter : ∀ (k : ℕ) (x : Fin n × Fin 3), (fPerm^[k]) x = (faceStepM^[k]) x := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        show fPerm ((faceStepM^[k]) x) = faceStepM ((faceStepM^[k]) x) from (hstep _).symm]
  have hinv_iter : ∀ (k : ℕ) (x : Fin n × Fin 3), label ((faceStepM^[k]) x) = label x :=
    fun k x ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hsc : ∀ x₁ x₂ : Fin n × Fin 3,
      M.facePerm.SameCycle (eD x₁) (eD x₂) ↔ label x₁ = label x₂ := fun x₁ x₂ ↦ by
    refine ⟨fun h ↦ ?_, fun hEq ↦ ?_⟩
    · have _ : Finite G.Dart := Finite.of_equiv (Fin n × Fin 3) eD
      obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq h
      rw [Perm.coe_pow, hfp_eq, permCongr_iterate, hf_iter] at hk
      rw [← eD.injective hk, hinv_iter]
    · obtain ⟨k₁, hk₁⟩ := hreach x₁; obtain ⟨k₂, hk₂⟩ := hreach x₂
      have sc1 : M.facePerm.SameCycle (eD (rep (label x₁))) (eD x₁) := ⟨(k₁.1 : ℤ), by
        rw [zpow_natCast, Perm.coe_pow, hfp_eq, permCongr_iterate, hf_iter, hk₁]⟩
      have sc2 : M.facePerm.SameCycle (eD (rep (label x₂))) (eD x₂) := ⟨(k₂.1 : ℤ), by
        rw [zpow_natCast, Perm.coe_pow, hfp_eq, permCongr_iterate, hf_iter, hk₂]⟩
      rw [hEq] at sc1; exact sc1.symm.trans sc2
  exact
    { toFun := Quotient.lift (fun d ↦ label (eD.symm d)) fun d₁ d₂ h ↦ by
        obtain ⟨x₁, rfl⟩ := eD.surjective d₁; obtain ⟨x₂, rfl⟩ := eD.surjective d₂
        simpa only [Equiv.symm_apply_apply] using (hsc x₁ x₂).mp h
      invFun := fun f ↦ M.faceOf (eD (rep f))
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
        obtain ⟨x, rfl⟩ := eD.surjective d
        change M.faceOf (eD (rep (label (eD.symm (eD x))))) = M.faceOf (eD x)
        rw [eD.symm_apply_apply, RotationMap.faceOf_eq_iff, hsc, hrep]
      right_inv := fun f ↦ by
        change label (eD.symm (eD (rep f))) = f; rw [eD.symm_apply_apply, hrep] }

@[simp] theorem faceEquivOfModel_faceOf {n F B : ℕ} (G : SimpleGraph (Fin n))
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) (faceStepM : Fin n × Fin 3 → Fin n × Fin 3)
    (hstep : ∀ x, faceStepM x = cubicRotModel n (cubicSymmModel nbr x))
    (label : Fin n × Fin 3 → Fin F) (rep : Fin F → Fin n × Fin 3)
    (hinv : ∀ x, label (faceStepM x) = label x) (hrep : ∀ f, label (rep f) = f)
    (hreach : ∀ x, ∃ k : Fin B, (faceStepM^[k.1]) (rep (label x)) = x)
    (x : Fin n × Fin 3) :
    faceEquivOfModel G nbr hadj hsym hinj faceStepM hstep label rep hinv hrep hreach
      ((cubicRotMap G nbr hadj hinj).faceOf (cubicDartEquiv G nbr hadj hinj x)) = label x := by
  change label ((cubicDartEquiv G nbr hadj hinj).symm (cubicDartEquiv G nbr hadj hinj x)) = _
  rw [Equiv.symm_apply_apply]

theorem isSpherical_of_cubicFaceEquiv {n F : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hinj : ∀ u, Function.Injective (nbr u)) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (heuler : 2 * F = n + 4) (hn : 0 < n) :
    (cubicRotMap G nbr hadj hinj).IsSpherical := by
  let M := cubicRotMap G nbr hadj hinj
  have _ : Nonempty G.Dart := ⟨cubicDartEquiv G nbr hadj hinj (⟨0, hn⟩, 0)⟩
  rw [M.isSpherical_iff_of_connected hconn]
  have hrot : orbitCount M.rot = n := by
    rw [M.orbitCount_rot_eq_card (fun v ↦ ⟨nbr v 0, (hadj v _).mpr ⟨0, rfl⟩⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdart : Nat.card G.Dart = 3 * n := by
    rw [Nat.card_congr (cubicDartEquiv G nbr hadj hinj).symm, Nat.card_prod,
      Nat.card_fin, Nat.card_fin]; ring
  have hedge : 2 * orbitCount (paDartSymm G) = 3 * n := by
    rw [RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet]
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart G; omega
  have hface : orbitCount M.facePerm = F := by
    rw [TauCeti.orbitCount_def]; change Nat.card M.Face = F
    rw [Nat.card_congr eF, Nat.card_fin]
  omega

theorem cubic_dualGraph_adj_iff {n F : ℕ} {G : SimpleGraph (Fin n)}
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F) (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (f₁ f₂ : (cubicRotMap G nbr hadj hinj).Face) :
    (dualGraph (cubicRotMap G nbr hadj hinj)).Adj f₁ f₂ ↔
      eF f₁ ≠ eF f₂ ∧ ∃ x : Fin n × Fin 3,
        label x = eF f₁ ∧ label (cubicSymmModel nbr x) = eF f₂ := by
  let eD := cubicDartEquiv G nbr hadj hinj; rw [dualGraph_adj_iff]
  refine and_congr (eF.injective.ne_iff.symm) ⟨fun ⟨d, hd1, hd2⟩ ↦ ?_, fun ⟨x, hx1, hx2⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eD.surjective d; refine ⟨x, hd1 ▸ (hlab x).symm, ?_⟩
    rw [← hd2, ← cubicDartEquiv_symmModel G nbr hadj hsym hinj x, hlab]
  · refine ⟨eD x, eF.injective ((hlab x).trans hx1), eF.injective ?_⟩
    rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj x, hlab, hx2]

theorem cubic_twistedSubgraph_adj_iff {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (f₁ f₂ : (cubicRotMap G nbr hadj hinj).Face) :
    (twistedSubgraph hM h3 T).Adj f₁ f₂ ↔
      eF f₁ ≠ eF f₂ ∧ ∃ x : Fin n × Fin 3,
        label x = eF f₁ ∧ label (cubicSymmModel nbr x) = eF f₂ ∧ s(x.1, nbr x.1 x.2) ∈ T := by
  let M := cubicRotMap G nbr hadj hinj; let eD := cubicDartEquiv G nbr hadj hinj
  rw [twistedSubgraph_def, edgeSubgraph_adj_iff, dualGraph_adj_iff]
  constructor
  · rintro ⟨⟨hne, d, rfl, rfl⟩, hmem⟩; rw [mem_dualTwistedEdges_dart_iff] at hmem
    obtain ⟨x, rfl⟩ := eD.surjective d; refine ⟨eF.injective.ne hne, x, (hlab x).symm, ?_, hmem⟩
    rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj x, hlab]
  · rintro ⟨hne, x, hx1, hx2, hxT⟩
    have hf1 : M.faceOf (eD x) = f₁ := eF.injective ((hlab x).trans hx1)
    have hf2 : M.faceOf (eD x).symm = f₂ := eF.injective <| by
      rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj x, hlab, hx2]
    refine ⟨⟨eF.injective.ne_iff.mp hne, eD x, hf1, hf2⟩, ?_⟩
    rw [← hf1, ← hf2, mem_dualTwistedEdges_dart_iff]; exact hxT

theorem cubic_mem_twistedSubgraph_verts_iff {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (f : (cubicRotMap G nbr hadj hinj).Face) :
    f ∈ (twistedSubgraph hM h3 T).verts ↔
      ∃ x : Fin n × Fin 3, label x = eF f ∧ s(x.1, nbr x.1 x.2) ∈ T := by
  let eD := cubicDartEquiv G nbr hadj hinj; rw [mem_twistedSubgraph_verts_iff]
  refine ⟨?_, fun ⟨x, hx1, hx2⟩ ↦ ⟨eD x, eF.injective ((hlab x).trans hx1), hx2⟩⟩
  rintro ⟨d, rfl, hd⟩; obtain ⟨x, rfl⟩ := eD.surjective d; exact ⟨x, (hlab x).symm, hd⟩

/-- Face-traversal step permutation on `(Fin n × Fin 3) × Bool` for re-embedding at `T`. -/
@[expose] def cubicReembedStepM {n : ℕ} (G : SimpleGraph (Fin n)) (nbr : Fin n → Fin 3 → Fin n)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (T : Set (Sym2 (Fin n))) [DecidablePred (· ∈ T)] : Perm ((Fin n × Fin 3) × Bool) where
  toFun p :=
    let s := cubicSymmModelPerm G nbr hadj hsym hinj p.1
    let rotV := if p.2 then cubicRotModel n s else (cubicRotModel n).symm s
    (rotV, p.2 == decide (s(s.1, nbr s.1 rotV.2) ∉ T))
  invFun p :=
    let κ_prev := p.2 == decide (s(p.1.1, nbr p.1.1 p.1.2) ∉ T)
    let rotPrev := if !κ_prev then cubicRotModel n p.1 else (cubicRotModel n).symm p.1
    ((cubicSymmModelPerm G nbr hadj hsym hinj).symm rotPrev, κ_prev)
  left_inv := fun ⟨x, κ⟩ ↦ by
    dsimp only
    let s := cubicSymmModelPerm G nbr hadj hsym hinj x
    let rotV := if κ then cubicRotModel n s else (cubicRotModel n).symm s
    have hfst : rotV.1 = s.1 := by cases κ <;> rfl
    have hκ : ((κ == decide (s(s.1, nbr s.1 rotV.2) ∉ T)) ==
        decide (s(rotV.1, nbr rotV.1 rotV.2) ∉ T)) = κ := by
      rw [hfst]; cases κ <;> cases decide (s(s.1, nbr s.1 rotV.2) ∉ T) <;> rfl
    refine Prod.ext ?_ hκ
    rw [hκ]; cases κ
    · change (cubicSymmModelPerm G nbr hadj hsym hinj).symm
        (cubicRotModel n ((cubicRotModel n).symm s)) = x
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · change (cubicSymmModelPerm G nbr hadj hsym hinj).symm
        ((cubicRotModel n).symm (cubicRotModel n s)) = x
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv := fun ⟨x, κ⟩ ↦ by
    dsimp only
    let κ_prev := κ == decide (s(x.1, nbr x.1 x.2) ∉ T)
    let rotPrev := if !κ_prev then cubicRotModel n x else (cubicRotModel n).symm x
    have hs1 : (cubicSymmModelPerm G nbr hadj hsym hinj
        ((cubicSymmModelPerm G nbr hadj hsym hinj).symm rotPrev)) = rotPrev :=
      Equiv.apply_symm_apply _ _
    have hrot : (if κ_prev then cubicRotModel n rotPrev else (cubicRotModel n).symm rotPrev) =
        x := by cases hkp : κ_prev <;> simp [rotPrev, hkp]
    have hfst : x.1 = rotPrev.1 := by cases hkp : κ_prev <;> simp [rotPrev, hkp] <;> rfl
    refine Prod.ext (by rw [hs1, hrot]) ?_
    rw [hs1, hrot, ← hfst]; dsimp only [κ_prev]
    cases κ <;> cases decide (s(x.1, nbr x.1 x.2) ∉ T) <;> rfl

theorem reembed_faceStep_conjugate {n : ℕ} (G : SimpleGraph (Fin n))
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) (T : Set (Sym2 (Fin n))) [DecidablePred (· ∈ T)] :
    let eB := (cubicDartEquiv G nbr hadj hinj).prodCongr (Equiv.refl Bool)
    (EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T).faceStep =
      eB.permCongr (cubicReembedStepM G nbr hadj hsym hinj T) := by
  intro eB; apply Equiv.Perm.ext; intro y; obtain ⟨⟨x, κ⟩, rfl⟩ := eB.surjective y
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change (EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T).faceStep
    (cubicDartEquiv G nbr hadj hinj x, κ) = eB _
  rw [EmbeddingScheme.faceStep_apply, EmbeddingScheme.reembed_rotMap]
  have hrot : EmbeddingScheme.signedRot (cubicRotMap G nbr hadj hinj) κ
      (cubicDartEquiv G nbr hadj hinj x).symm =
      cubicDartEquiv G nbr hadj hinj
        (if κ then cubicRotModel n (cubicSymmModel nbr x)
          else (cubicRotModel n).symm (cubicSymmModel nbr x)) := by
    rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj x]
    cases κ
    · simp only [EmbeddingScheme.signedRot_false, Bool.false_eq_true, ↓reduceIte]
      change ((cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n))⁻¹ _ = _
      apply ((cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n)).injective
      rw [Perm.inv_def, Equiv.apply_symm_apply]; symm
      change (cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n) _ = _
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · simp only [EmbeddingScheme.signedRot_true, ↓reduceIte]
      change (cubicDartEquiv G nbr hadj hinj).permCongr (cubicRotModel n) _ = _
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [hrot]; refine Prod.ext rfl ?_
  set rotV := if κ then cubicRotModel n (cubicSymmModel nbr x)
    else (cubicRotModel n).symm (cubicSymmModel nbr x)
  have hedge : (cubicDartEquiv G nbr hadj hinj rotV).edge =
      s((cubicSymmModel nbr x).1, nbr (cubicSymmModel nbr x).1 rotV.2) := by
    rw [cubicDartEquiv_edge]
    rw [show rotV.1 = (cubicSymmModel nbr x).1 by cases κ <;> rfl]
  have hdec : (EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T).sig
      (cubicDartEquiv G nbr hadj hinj rotV) =
      decide (s((cubicSymmModel nbr x).1, nbr (cubicSymmModel nbr x).1 rotV.2) ∉ T) := by
    by_cases hmem : (cubicDartEquiv G nbr hadj hinj rotV).edge ∈ T
    · rw [(EmbeddingScheme.reembed_sig_eq_false_iff _ _ _).mpr hmem,
        decide_eq_false (not_not.mpr (hedge ▸ hmem))]
    · rw [(EmbeddingScheme.reembed_sig_eq_true_iff _ _ _).mpr hmem, decide_eq_true (hedge ▸ hmem)]
  rw [hdec]; rfl

theorem isStrong_of_cubicModel {n R : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (nbr : Fin n → Fin 3 → Fin n) (hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v)
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u)) (hcubic : G.IsRegularOfDegree 3)
    (T : Set (Sym2 (Fin n))) [DecidablePred (· ∈ T)]
    (reps : Fin R → (Fin n × Fin 3) × Bool) (lens : Fin R → ℕ) (hlen_pos : ∀ r, 0 < lens r)
    (hcover : ∀ y, ∃ r : Fin R, ∃ k : Fin (lens r),
      ((cubicReembedStepM G nbr hadj hsym hinj T)^[k.1]) (reps r) = y)
    (hper : ∀ r, ((cubicReembedStepM G nbr hadj hsym hinj T)^[lens r]) (reps r) = reps r ∧
      ∀ j : Fin (lens r), 0 < j.1 →
        ((cubicReembedStepM G nbr hadj hsym hinj T)^[j.1]) (reps r) ≠ reps r)
    (hedges : ∀ r (i j : Fin (lens r)), i ≠ j →
      let yi := ((cubicReembedStepM G nbr hadj hsym hinj T)^[i.1]) (reps r)
      let yj := ((cubicReembedStepM G nbr hadj hsym hinj T)^[j.1]) (reps r)
      s(yi.1.1, nbr yi.1.1 yi.1.2) ≠ s(yj.1.1, nbr yj.1.1 yj.1.2)) :
    (EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T).IsStrong := by
  let E := EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T
  let stepM := cubicReembedStepM G nbr hadj hsym hinj T
  rw [E.isStrong_iff_forall_edgeSimple_of_cubic hcubic]
  let eD := cubicDartEquiv G nbr hadj hinj
  let eB : (Fin n × Fin 3) × Bool ≃ G.Dart × Bool := eD.prodCongr (Equiv.refl Bool)
  have hstepE : E.faceStep = eB.permCongr stepM :=
    reembed_faceStep_conjugate G nbr hadj hsym hinj T
  intro p; obtain ⟨y, rfl⟩ := eB.surjective p; obtain ⟨r, k, hk⟩ := hcover y
  have hsc : E.faceStep.SameCycle (eB (reps r)) (eB y) :=
    ⟨(k.1 : ℤ), by rw [zpow_natCast, Perm.coe_pow, hstepE, permCongr_iterate, hk]⟩
  refine (EmbeddingScheme.isEdgeSimpleFace_of_sameCycle hsc).mp ?_
  have hmin := minimalPeriod_eq_of_spec stepM (reps r) (hlen_pos r) (hper r).1 (hper r).2
  have hlen : E.faceWalkLen (eB (reps r)) = lens r := by
    change Function.minimalPeriod E.faceStep _ = _; rw [hstepE, permCongr_minimalPeriod, hmin]
  intro i j hij; by_contra hne
  apply hedges r (i.cast hlen) (j.cast hlen)
    (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
  change ((E.faceStep ^ i.1) (eB (reps r))).1.edge =
    ((E.faceStep ^ j.1) (eB (reps r))).1.edge at hij
  rw [Perm.coe_pow, Perm.coe_pow, hstepE, permCongr_iterate, permCongr_iterate] at hij
  exact hij

/-- Construct a $K_{2,2}$ isomorphism on `twistedSubgraph hM h3 T` from a vertex labeling. -/
@[expose] noncomputable def cubicK22Iso {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (k22Vert : Fin 2 ⊕ Fin 2 → Fin F) (k22Inv : Fin F → Fin 2 ⊕ Fin 2)
    (hverts : ∀ f, f ∈ (twistedSubgraph hM h3 T).verts ↔ ∃ u, k22Vert u = eF f)
    (hright : ∀ u, k22Inv (k22Vert u) = u)
    (hleft : ∀ u, k22Vert (k22Inv (k22Vert u)) = k22Vert u)
    (hrel : ∀ u v : Fin 2 ⊕ Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v ↔
        k22Vert u ≠ k22Vert v ∧ ∃ x : Fin n × Fin 3,
          label x = k22Vert u ∧ label (cubicSymmModel nbr x) = k22Vert v ∧
            s(x.1, nbr x.1 x.2) ∈ T) :
    (twistedSubgraph hM h3 T).coe ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun v := k22Inv (eF v.1)
  invFun u := ⟨eF.symm (k22Vert u), (hverts _).mpr ⟨u, (eF.apply_symm_apply _).symm⟩⟩
  left_inv v := Subtype.ext <| eF.injective <| by
    dsimp only; obtain ⟨u, hu⟩ := (hverts v.1).mp v.2
    rw [eF.apply_symm_apply, ← hu, hleft]
  right_inv u := by dsimp only; rw [eF.apply_symm_apply, hright]
  map_rel_iff' {u v} := by
    obtain ⟨a, ha⟩ := (hverts u.1).mp u.2; obtain ⟨b, hb⟩ := (hverts v.1).mp v.2
    change (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (k22Inv (eF u.1)) (k22Inv (eF v.1)) ↔
      (twistedSubgraph hM h3 T).Adj u.1 v.1
    rw [← ha, ← hb, hright, hright, hrel a b, ha, hb,
      cubic_twistedSubgraph_adj_iff hsym hinj hM h3 T eF label hlab]

@[simp] theorem cubicK22Iso_symm_coe {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (k22Vert : Fin 2 ⊕ Fin 2 → Fin F) (k22Inv : Fin F → Fin 2 ⊕ Fin 2)
    (hverts : ∀ f, f ∈ (twistedSubgraph hM h3 T).verts ↔ ∃ u, k22Vert u = eF f)
    (hright : ∀ u, k22Inv (k22Vert u) = u)
    (hleft : ∀ u, k22Vert (k22Inv (k22Vert u)) = k22Vert u)
    (hrel : ∀ u v : Fin 2 ⊕ Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v ↔
        k22Vert u ≠ k22Vert v ∧ ∃ x : Fin n × Fin 3,
          label x = k22Vert u ∧ label (cubicSymmModel nbr x) = k22Vert v ∧
            s(x.1, nbr x.1 x.2) ∈ T)
    (u : Fin 2 ⊕ Fin 2) :
    ((cubicK22Iso hsym hinj hM h3 T eF label hlab k22Vert k22Inv hverts hright hleft
      hrel).symm u).1 = eF.symm (k22Vert u) := rfl

theorem cubicK22_isOnTorus {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    {hinj : ∀ u, Function.Injective (nbr u)}
    {hM : (cubicRotMap G nbr hadj hinj).IsSpherical} (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F)
    (hIso : (twistedSubgraph hM h3 T).coe ≃g completeBipartiteGraph (Fin 2) (Fin 2)) :
    (EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T).IsOnTorus := by
  let H := twistedSubgraph hM h3 T
  have _ : Finite (cubicRotMap G nbr hadj hinj).Face := Finite.of_equiv (Fin F) eF.symm
  have _ : Finite H.verts := Subtype.finite
  have _ : Fintype H.verts := Fintype.ofFinite _
  have _ : DecidableEq H.verts := Classical.decEq _
  have _ : DecidableRel H.coe.Adj := Classical.decRel _
  have hEnami : Subgraph.IsEnamiTorus H :=
    (Subgraph.isEnamiTorus_iff H).mpr (Or.inr (Or.inl ⟨1, le_rfl, ⟨hIso⟩⟩))
  exact (reembed_isOnTorus_iff_laplacianZMod2 hM h3 T).mpr
    ⟨hEnami.even_degree, hEnami.finrank_range_laplacianZMod2⟩

theorem cubic_firstReturn_step_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) [DecidablePred (· ∈ T)] (x₀ : Fin n × Fin 3) (κ₀ : Bool)
    (hx₀ : (cubicDartEquiv G nbr hadj hinj x₀).edge ∈ T) {k : ℕ} (hk0 : 0 < k)
    (hkmem :
      let y := ((cubicReembedStepM G nbr hadj hsym hinj T)^[k]) (x₀, κ₀)
      s(y.1.1, nbr y.1.1 y.1.2) ∈ T)
    (hkmin : ∀ j : Fin k, 0 < j.1 →
      let y := ((cubicReembedStepM G nbr hadj hsym hinj T)^[j.1]) (x₀, κ₀)
      s(y.1.1, nbr y.1.1 y.1.2) ∉ T) :
    let eD := cubicDartEquiv G nbr hadj hinj
    let x : {p : G.Dart × Bool // p.1.edge ∈ T} := ⟨(eD x₀, κ₀), hx₀⟩
    let yk := ((cubicReembedStepM G nbr hadj hsym hinj T)^[k]) (x₀, κ₀)
    twistedFirstReturnSteps hM h3 T x = k ∧
      ∃ hyk : (eD yk.1).edge ∈ T,
        (dualSubgraphReembed hM h3 T).faceStep (twistedStateEquiv hM h3 T x) =
          twistedStateEquiv hM h3 T ⟨(eD yk.1, yk.2), hyk⟩ := by
  let E := EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T
  let eD := cubicDartEquiv G nbr hadj hinj
  let eB : (Fin n × Fin 3) × Bool ≃ G.Dart × Bool := eD.prodCongr (Equiv.refl Bool)
  let stepM := cubicReembedStepM G nbr hadj hsym hinj T
  have hstepE : E.faceStep = eB.permCongr stepM :=
    reembed_faceStep_conjugate G nbr hadj hsym hinj T
  have hiter : ∀ m : ℕ, (E.faceStep^[m]) (eD x₀, κ₀) = eB ((stepM^[m]) (x₀, κ₀)) := fun m ↦ by
    rw [hstepE, ← permCongr_iterate]; rfl
  have hk_eq : twistedFirstReturnSteps hM h3 T ⟨(eD x₀, κ₀), hx₀⟩ = k := by
    refine twistedFirstReturnSteps_eq_of_minimal _ _ _ ⟨(eD x₀, κ₀), hx₀⟩ hk0 ?_ ?_
    · change ((E.faceStep^[k]) (eD x₀, κ₀)).1.edge ∈ T; rw [hiter]; exact hkmem
    · intro j hj0 hjl; change ((E.faceStep^[j]) (eD x₀, κ₀)).1.edge ∉ T
      rw [hiter]; exact hkmin ⟨j, hjl⟩ hj0
  refine ⟨hk_eq, hkmem, ?_⟩
  rw [← twistedStateEquiv_faceStep_firstReturn]; congr 1; apply Subtype.ext
  change (E.faceStep^[twistedFirstReturnSteps hM h3 T ⟨(eD x₀, κ₀), hx₀⟩]) (eD x₀, κ₀) = _
  rw [hk_eq, hiter]; rfl

theorem cubic_mem_dualCornerVisitedEdges_iff {n F : ℕ} {G : SimpleGraph (Fin n)}
    {nbr : Fin n → Fin 3 → Fin n} {hadj : ∀ u v, G.Adj u v ↔ ∃ i : Fin 3, nbr u i = v}
    (hsym : ∀ u v, (∃ i : Fin 3, nbr u i = v) → ∃ j : Fin 3, nbr v j = u)
    (hinj : ∀ u, Function.Injective (nbr u))
    (hM : (cubicRotMap G nbr hadj hinj).IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 (Fin n))) [DecidablePred (· ∈ T)]
    (eF : (cubicRotMap G nbr hadj hinj).Face ≃ Fin F) (label : Fin n × Fin 3 → Fin F)
    (hlab : ∀ x, eF ((cubicRotMap G nbr hadj hinj).faceOf
      (cubicDartEquiv G nbr hadj hinj x)) = label x)
    (x₀ : Fin n × Fin 3) (κ₀ : Bool)
    (hx₀ : (cubicDartEquiv G nbr hadj hinj x₀).edge ∈ T) {k : ℕ}
    (hk_eq : twistedFirstReturnSteps hM h3 T
      ⟨(cubicDartEquiv G nbr hadj hinj x₀, κ₀), hx₀⟩ = k)
    (e : Sym2 (cubicRotMap G nbr hadj hinj).Face) :
    e ∈ dualCornerVisitedEdges hM h3 T
        (twistedStateEquiv hM h3 T ⟨(cubicDartEquiv G nbr hadj hinj x₀, κ₀), hx₀⟩) ↔
      ∃ j : Fin k, 0 < j.1 ∧
        let y := ((cubicReembedStepM G nbr hadj hsym hinj T)^[j.1]) (x₀, κ₀)
        Sym2.map eF.symm s(label y.1, label (cubicSymmModel nbr y.1)) = e := by
  let E := EmbeddingScheme.reembed (cubicRotMap G nbr hadj hinj) T
  let eD := cubicDartEquiv G nbr hadj hinj
  let eB : (Fin n × Fin 3) × Bool ≃ G.Dart × Bool := eD.prodCongr (Equiv.refl Bool)
  have hstepE : E.faceStep = eB.permCongr (cubicReembedStepM G nbr hadj hsym hinj T) :=
    reembed_faceStep_conjugate G nbr hadj hsym hinj T
  have hiter : ∀ m : ℕ, (E.faceStep^[m]) (eD x₀, κ₀) =
      eB (((cubicReembedStepM G nbr hadj hsym hinj T)^[m]) (x₀, κ₀)) := fun m ↦ by
    rw [hstepE, ← permCongr_iterate]; rfl
  have hlab' : ∀ z : Fin n × Fin 3,
      (cubicRotMap G nbr hadj hinj).faceOf (eD z) = eF.symm (label z) := fun z ↦
    eF.injective ((hlab z).trans (eF.apply_symm_apply _).symm)
  rw [mem_dualCornerVisitedEdges_iff, Equiv.symm_apply_apply, hk_eq]
  refine ⟨fun ⟨j, hj0, hjl, hj⟩ ↦ ⟨⟨j, hjl⟩, hj0, ?_⟩,
    fun ⟨j, hj0, hj⟩ ↦ ⟨j.1, hj0, j.2, ?_⟩⟩
  · dsimp only at hj ⊢; rw [hiter] at hj; rw [← hj]
    change _ = s((cubicRotMap G nbr hadj hinj).faceOf (eD _),
      (cubicRotMap G nbr hadj hinj).faceOf (eD _).symm)
    rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj, hlab', hlab']; rfl
  · dsimp only at hj ⊢; rw [hiter, ← hj]
    change s((cubicRotMap G nbr hadj hinj).faceOf (eD _),
      (cubicRotMap G nbr hadj hinj).faceOf (eD _).symm) = _
    rw [← cubicDartEquiv_symmModel G nbr hadj hsym hinj, hlab', hlab']; rfl

end Papers.arxiv_2407_17972
