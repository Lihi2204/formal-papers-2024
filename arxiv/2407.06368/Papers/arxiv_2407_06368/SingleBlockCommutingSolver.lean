/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_06368.PlanarTransport
public import Papers.arxiv_2407_06368.SingleBlockAtlas
public import Papers.arxiv_2407_06368.SingleBlockDualAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Constructive Local Smooth Solver for Commuting Weak-Eventual Identities

Compatibility of the combined single-block `Atlas` and `[E_sec, v₂] = 0` PDE system and
constructive local smooth existence (`exists_local_commuting_weakEventual_v2`) of a weak-eventual
identity `v₂` (`v₂^0 = 0`, `v₂^1 ≠ 0`) commuting with any eventual identity `E_sec`, proved by
inductive cylindrical Frobenius/Poincaré integration and 2D characteristic linear transport under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.exists_local_commuting_weakEventual_v2`: around any point `p : U`
  where `E_sec^0(p) ≠ 0`, constructs an open neighborhood `V ≤ U` of `p` and a smooth vector field
  `v₂` on `V` satisfying `IsSingleBlockWeakEventualIdentity v₂`, `v₂^0 = 0`, `v₂^1(x) ≠ 0` on `V`,
  and `[E_sec|_V, v₂] = 0`.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 2.3 (lines 615–704):
  compatibility and inductive local integration of the weak-eventual commutation PDE system for
  `v₂`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Filter Manifold Set TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

local notation "EuclFin(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin(" n ")" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "VF(" n ", " U ")" =>
  Cₛ^∞⟮IEuclFin(n); EuclFin(n), (TangentSpace (IEuclFin(n)) : U → Type _)⟯
local notation "sbBr(" n ", " U ")" => LieAlgebroid.bracket (LieAlgebroid.tangent (IEuclFin(n)) U)


section CommutingSolver

private def extEuclFun {m : ℕ} {U : Opens (EuclFin(m))} (f : C^∞⟮IEuclFin(m), U; ℝ⟯) :
    EuclFin(m) → ℝ := fun z ↦ by classical exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

private theorem extEuclFun_of_mem {m : ℕ} {U : Opens (EuclFin(m))} (f : C^∞⟮IEuclFin(m), U; ℝ⟯)
    {z : EuclFin(m)} (hz : z ∈ U) : extEuclFun f z = f ⟨z, hz⟩ := by
  dsimp [extEuclFun]; exact dite_eq_left hz

private theorem extEuclFun_comp_val {m : ℕ} {U : Opens (EuclFin(m))} (f : C^∞⟮IEuclFin(m), U; ℝ⟯) :
    extEuclFun f ∘ (Subtype.val : U → EuclFin(m)) = f := funext fun x ↦ extEuclFun_of_mem f x.2

private theorem contDiffOn_extEuclFun {m : ℕ} {U : Opens (EuclFin(m))}
    (f : C^∞⟮IEuclFin(m), U; ℝ⟯) : ContDiffOn ℝ ∞ (extEuclFun f) (U : Set (EuclFin(m))) :=
  fun z hz ↦ (contMDiffAt_iff_contDiffAt.1 <| contMDiffAt_subtype_iff.1 <| by
    change ContMDiffAt (IEuclFin(m)) 𝓘(ℝ) ∞ (extEuclFun f ∘ Subtype.val) (⟨z, hz⟩ : U)
    rw [extEuclFun_comp_val]; exact f.contMDiff.contMDiffAt).contDiffWithinAt

private def nonZeroFunOpens {m : ℕ} (U : Opens (EuclFin(m))) (f : C^∞⟮IEuclFin(m), U; ℝ⟯) :
    Opens (EuclFin(m)) :=
  ⟨(U : Set (EuclFin(m))) ∩ extEuclFun f ⁻¹' ({0} : Set ℝ)ᶜ,
    (contDiffOn_extEuclFun f).continuousOn.isOpen_inter_preimage U.isOpen isOpen_compl_singleton⟩

private theorem nonZeroFunOpens_le {m : ℕ} (U : Opens (EuclFin(m))) (f : C^∞⟮IEuclFin(m), U; ℝ⟯) :
    nonZeroFunOpens U f ≤ U := fun _ hx ↦ hx.1

private theorem mem_nonZeroFunOpens {m : ℕ} {U : Opens (EuclFin(m))} {f : C^∞⟮IEuclFin(m), U; ℝ⟯}
    {x : U} (hx : f x ≠ 0) : (x : EuclFin(m)) ∈ nonZeroFunOpens U f :=
  ⟨x.2, by change extEuclFun f (x : EuclFin(m)) ≠ 0; rwa [extEuclFun_of_mem f x.2]⟩

private theorem nonZeroFunOpens_apply_ne {m : ℕ} {U : Opens (EuclFin(m))}
    {f : C^∞⟮IEuclFin(m), U; ℝ⟯} (y : nonZeroFunOpens U f) :
    restrictSmoothFun (nonZeroFunOpens_le U f) f y ≠ 0 := by
  rw [restrictSmoothFun_apply]; have hy : extEuclFun f (y : EuclFin(m)) ≠ 0 := y.2.2
  rwa [extEuclFun_of_mem f y.2.1] at hy

private def projLo {n : ℕ} (h2 : 1 < n) : EuclFin(n) →L[ℝ] EuclFin(2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n))

private def projHi (n : ℕ) : EuclFin(n) →L[ℝ] EuclFin(n - 2) :=
  (EuclideanSpace.equiv (Fin (n - 2)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin (n - 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1 + 2, by omega⟩ : Fin n))

private def joinLoHi {n : ℕ} (h2 : 1 < n) : EuclFin(2) × EuclFin(n - 2) →L[ℝ] EuclFin(n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin n ↦
      if hk : k.1 < 2 then (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, hk⟩ : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (EuclFin(2)) (EuclFin(n - 2)))
      else (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 2, by omega⟩ : Fin (n - 2))).comp
        (ContinuousLinearMap.snd ℝ (EuclFin(2)) (EuclFin(n - 2))))

private theorem projLo_apply {n : ℕ} (h2 : 1 < n) (x : EuclFin(n)) (i : Fin 2) :
    projLo h2 x i = x ⟨i.1, by omega⟩ := (rfl)

private theorem projHi_apply {n : ℕ} (x : EuclFin(n)) (j : Fin (n - 2)) :
    projHi n x j = x ⟨j.1 + 2, by omega⟩ := (rfl)

private theorem joinLoHi_apply {n : ℕ} (h2 : 1 < n) (q : EuclFin(2)) (y : EuclFin(n - 2))
    (k : Fin n) :
    joinLoHi h2 (q, y) k = if hk : k.1 < 2 then q ⟨k.1, hk⟩ else y ⟨k.1 - 2, by omega⟩ := by
  change (if hk : k.1 < 2 then (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, hk⟩ : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclFin(2)) (EuclFin(n - 2)))
    else (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 2, by omega⟩ : Fin (n - 2))).comp
      (ContinuousLinearMap.snd ℝ (EuclFin(2)) (EuclFin(n - 2)))) (q, y) = _; split_ifs <;> rfl

private theorem projLo_joinLoHi {n : ℕ} (h2 : 1 < n) (q : EuclFin(2)) (y : EuclFin(n - 2)) :
    projLo h2 (joinLoHi h2 (q, y)) = q := by
  ext i; rw [projLo_apply, joinLoHi_apply, dite_eq_left i.2]

private theorem projHi_joinLoHi {n : ℕ} (h2 : 1 < n) (q : EuclFin(2)) (y : EuclFin(n - 2)) :
    projHi n (joinLoHi h2 (q, y)) = y := by
  ext j; rw [projHi_apply, joinLoHi_apply, dite_eq_right (by dsimp; omega)]
  exact congrArg (y ·) (Fin.ext (by dsimp; omega))

private theorem joinLoHi_proj {n : ℕ} (h2 : 1 < n) (x : EuclFin(n)) :
    joinLoHi h2 (projLo h2 x, projHi n x) = x := by
  ext k; rw [joinLoHi_apply]; split_ifs with hk
  · rw [projLo_apply]
  · rw [projHi_apply]; exact congrArg (x ·) (Fin.ext (by dsimp; omega))

private theorem joinLoHi_zero_basisFun {n : ℕ} (h2 : 1 < n) (j : Fin (n - 2)) :
    joinLoHi h2 (0, EuclideanSpace.basisFun (Fin (n - 2)) ℝ j) =
      EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1 + 2, by omega⟩ := by
  have hj_lt := j.2; ext k; have hk_lt := k.2; rw [joinLoHi_apply]
  simp only [EuclideanSpace.basisFun_apply, PiLp.zero_apply, PiLp.single_apply]
  by_cases hk : k.1 < 2
  · rw [dite_eq_left hk, ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at *; omega)]
  · rw [dite_eq_right hk]
    by_cases hkj : (⟨k.1 - 2, by omega⟩ : Fin (n - 2)) = j
    · rw [ite_eq_left hkj,
        ite_eq_left (Fin.ext (by have := congrArg Fin.val hkj; dsimp at *; omega))]
    · rw [ite_eq_right hkj, ite_eq_right
        (fun h ↦ hkj (Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega)))]

private def cylOpens {n : ℕ} (h2 : 1 < n) (W : Opens (EuclFin(2))) (y₀ : EuclFin(n - 2))
    (r : ℝ) : Opens (EuclFin(n)) where
  carrier := projLo h2 ⁻¹' (W : Set (EuclFin(2))) ∩ projHi n ⁻¹' Metric.ball y₀ r
  is_open' := (W.isOpen.preimage (projLo h2).continuous).inter
    (Metric.isOpen_ball.preimage (projHi n).continuous)

private theorem cylOpens_mono {n : ℕ} (h2 : 1 < n) {W' W : Opens (EuclFin(2))} (hW : W' ≤ W)
    {y₀ : EuclFin(n - 2)} {r' r : ℝ} (hr : r' ≤ r) : cylOpens h2 W' y₀ r' ≤ cylOpens h2 W y₀ r :=
  fun _ hx ↦ ⟨hW hx.1, Metric.ball_subset_ball hr hx.2⟩

private def pullLo {n : ℕ} (h2 : 1 < n) {W : Opens (EuclFin(2))} {y₀ : EuclFin(n - 2)} {r : ℝ}
    (g : C^∞⟮IEuclFin(2), W; ℝ⟯) : C^∞⟮IEuclFin(n), cylOpens h2 W y₀ r; ℝ⟯ :=
  ⟨fun x ↦ g ⟨projLo h2 (x : EuclFin(n)), x.2.1⟩,
    g.contMDiff.comp <| (TauCeti.ContMDiff.subtypeVal_comp_iff W _).1 <|
      (projLo h2).contMDiff.comp contMDiff_subtype_val⟩

private theorem pullLo_apply {n : ℕ} (h2 : 1 < n) {W : Opens (EuclFin(2))} {y₀ : EuclFin(n - 2)}
    {r : ℝ} (g : C^∞⟮IEuclFin(2), W; ℝ⟯) (x : cylOpens h2 W y₀ r) :
    pullLo (y₀ := y₀) (r := r) h2 g x = g ⟨projLo h2 (x : EuclFin(n)), x.2.1⟩ := (rfl)

private theorem restrictSmoothFun_pullLo {n : ℕ} (h2 : 1 < n) {W' W : Opens (EuclFin(2))}
    (hW : W' ≤ W) {y₀ : EuclFin(n - 2)} {r' r : ℝ} (hr : r' ≤ r)
    (g : C^∞⟮IEuclFin(2), W; ℝ⟯) :
    restrictSmoothFun (cylOpens_mono (y₀ := y₀) h2 hW hr) (pullLo (y₀ := y₀) (r := r) h2 g) =
      pullLo (y₀ := y₀) (r := r') h2 (restrictSmoothFun hW g) := by
  ext x; rw [restrictSmoothFun_apply, pullLo_apply, pullLo_apply, restrictSmoothFun_apply]

private theorem coordDeriv_pullLo {n : ℕ} (h2 : 1 < n) {W : Opens (EuclFin(2))}
    {y₀ : EuclFin(n - 2)} {r : ℝ} (g : C^∞⟮IEuclFin(2), W; ℝ⟯) (l : Fin n) :
    coordDeriv l (pullLo (y₀ := y₀) (r := r) h2 g) =
      if l.1 = 0 then pullLo (y₀ := y₀) (r := r) h2 (coordDeriv 0 g)
      else if l.1 = 1 then pullLo (y₀ := y₀) (r := r) h2 (coordDeriv 1 g) else 0 := by
  ext x
  let G : EuclFin(n) → ℝ := extEuclFun g ∘ projLo h2
  have hG_eq : G ∘ (Subtype.val : cylOpens h2 W y₀ r → EuclFin(n)) =
      pullLo (y₀ := y₀) (r := r) h2 g := funext fun z ↦ extEuclFun_of_mem g z.2.1
  let q : W := ⟨projLo h2 (x : EuclFin(n)), x.2.1⟩
  have hg_d : DifferentiableAt ℝ (extEuclFun g) (projLo h2 (x : EuclFin(n))) :=
    ((contDiffOn_extEuclFun g).contDiffAt (W.isOpen.mem_nhds x.2.1)).differentiableAt (by simp)
  have hG_fd : HasFDerivAt G ((fderiv ℝ (extEuclFun g) (q : EuclFin(2))).comp (projLo h2))
      (x : EuclFin(n)) := HasFDerivAt.comp (x : EuclFin(n)) hg_d.hasFDerivAt (projLo h2).hasFDerivAt
  rw [coordDeriv_apply_of_eventuallyEq l _ (EventuallyEq.of_eq hG_eq), hG_fd.fderiv,
    ContinuousLinearMap.comp_apply]
  split_ifs with hl0 hl1
  · have hb : projLo h2 (EuclideanSpace.basisFun (Fin n) ℝ l) =
        EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext i; fin_cases i <;>
        simp [projLo_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, hl0]
    rw [hb, pullLo_apply,
      ← coordDeriv_apply_of_eventuallyEq 0 g (EventuallyEq.of_eq (extEuclFun_comp_val g))]
  · have hb : projLo h2 (EuclideanSpace.basisFun (Fin n) ℝ l) =
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext i; fin_cases i <;>
        simp [projLo_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, hl1]
    rw [hb, pullLo_apply,
      ← coordDeriv_apply_of_eventuallyEq 1 g (EventuallyEq.of_eq (extEuclFun_comp_val g))]
  · have hb : projLo h2 (EuclideanSpace.basisFun (Fin n) ℝ l) = 0 := by
      ext i; fin_cases i <;>
        simp [projLo_apply, EuclideanSpace.basisFun_apply, Fin.ext_iff, hl0, hl1]
    rw [hb, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]

private def sliceLo {n : ℕ} (h2 : 1 < n) {W : Opens (EuclFin(2))} {y₀ : EuclFin(n - 2)} {r : ℝ}
    (hr : 0 < r) (f : C^∞⟮IEuclFin(n), cylOpens h2 W y₀ r; ℝ⟯) : C^∞⟮IEuclFin(2), W; ℝ⟯ :=
  ⟨fun q ↦ f ⟨joinLoHi h2 ((q : EuclFin(2)), y₀), ⟨by
      change projLo h2 (joinLoHi h2 ((q : EuclFin(2)), y₀)) ∈ W; rw [projLo_joinLoHi]; exact q.2,
      by
        change projHi n _ ∈ Metric.ball y₀ r
        rw [projHi_joinLoHi]; exact Metric.mem_ball_self hr⟩⟩,
    f.contMDiff.comp <| (TauCeti.ContMDiff.subtypeVal_comp_iff (cylOpens h2 W y₀ r) _).1 <|
      (joinLoHi h2).contMDiff.comp (contMDiff_subtype_val.prodMk_space contMDiff_const)⟩

private theorem eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero {n : ℕ} (h2 : 1 < n)
    {W : Opens (EuclFin(2))} {y₀ : EuclFin(n - 2)} {r : ℝ} (hr : 0 < r)
    (f : C^∞⟮IEuclFin(n), cylOpens h2 W y₀ r; ℝ⟯)
    (hhi : ∀ l : Fin n, 2 ≤ l.1 → coordDeriv l f = 0) :
    f = pullLo (y₀ := y₀) (r := r) h2 (sliceLo h2 hr f) := by
  ext x
  let q := projLo h2 (x : EuclFin(n)); let y := projHi n (x : EuclFin(n))
  let emb : EuclFin(n - 2) → EuclFin(n) := fun z ↦ joinLoHi h2 (q, z)
  have hemb_mem {z : EuclFin(n - 2)} (hz : z ∈ Metric.ball y₀ r) :
      emb z ∈ cylOpens h2 W y₀ r :=
    ⟨by change projLo h2 _ ∈ W; rw [projLo_joinLoHi]; exact x.2.1,
     by change projHi n _ ∈ Metric.ball y₀ r; rw [projHi_joinLoHi]; exact hz⟩
  let h : EuclFin(n - 2) → ℝ := fun z ↦ extEuclFun f (emb z)
  let L_emb := (joinLoHi h2).comp (ContinuousLinearMap.inr ℝ (EuclFin(2)) (EuclFin(n - 2)))
  have hh_fd {z : EuclFin(n - 2)} (hz : z ∈ Metric.ball y₀ r) :
      HasFDerivAt h ((fderiv ℝ (extEuclFun f) (emb z)).comp L_emb) z :=
    (((contDiffOn_extEuclFun f).contDiffAt ((cylOpens h2 W y₀ r).isOpen.mem_nhds
      (hemb_mem hz))).differentiableAt (by simp)).hasFDerivAt.comp z
      ((joinLoHi h2).hasFDerivAt.comp z ((hasFDerivAt_const q z).prodMk (hasFDerivAt_id z)))
  have hh_zero {z : EuclFin(n - 2)} (hz : z ∈ Metric.ball y₀ r) : fderiv ℝ h z = 0 := by
    rw [(hh_fd hz).fderiv]; ext v
    rw [← (EuclideanSpace.basisFun (Fin (n - 2)) ℝ).sum_repr v, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.comp_apply]
    have hL_j : L_emb (EuclideanSpace.basisFun (Fin (n - 2)) ℝ j) =
        EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1 + 2, by omega⟩ := joinLoHi_zero_basisFun h2 j
    rw [hL_j]
    let z_pt : cylOpens h2 W y₀ r := ⟨emb z, hemb_mem hz⟩
    have hd := coordDeriv_apply_of_eventuallyEq (⟨j.1 + 2, by omega⟩ : Fin n) f (x := z_pt)
      (EventuallyEq.of_eq (extEuclFun_comp_val f))
    change _ • fderiv ℝ (extEuclFun f) (z_pt : EuclFin(n)) _ = 0
    rw [← hd, hhi ⟨j.1 + 2, by omega⟩ (by dsimp; omega), ContMDiffMap.coe_zero, Pi.zero_apply,
      smul_zero]
  have hconst := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y₀ r).isPreconnected
    (fun _ hz ↦ (hh_fd hz).differentiableAt.differentiableWithinAt)
    (fun _ hz ↦ hh_zero hz) x.2.2 (Metric.mem_ball_self hr)
  have hy_eq : h y = f x := by
    dsimp [h, emb, q, y]; rw [joinLoHi_proj h2 (x : EuclFin(n)), extEuclFun_of_mem f x.2]
  have hy₀_eq : h y₀ = pullLo (y₀ := y₀) (r := r) h2 (sliceLo h2 hr f) x := by
    dsimp [h, emb, q]
    rw [extEuclFun_of_mem f (hemb_mem (Metric.mem_ball_self hr)), pullLo_apply]; rfl
  exact hy_eq.symm.trans (hconst.trans hy₀_eq)

private theorem exists_cylOpens_potential_of_symm {n : ℕ} (h2 : 1 < n)
    {W : Opens (EuclFin(2))} {q₀ : EuclFin(2)} (hq₀ : q₀ ∈ W) {y₀ : EuclFin(n - 2)}
    {r : ℝ} (hr : 0 < r) (F : Fin (n - 2) → C^∞⟮IEuclFin(n), cylOpens h2 W y₀ r; ℝ⟯)
    (hsymm : ∀ i j : Fin (n - 2),
      coordDeriv ⟨i.1 + 2, by omega⟩ (F j) = coordDeriv ⟨j.1 + 2, by omega⟩ (F i)) :
    ∃ (W' : Opens (EuclFin(2))) (hW' : W' ≤ W) (_ : q₀ ∈ W') (r' : ℝ) (_ : 0 < r')
      (hr' : r' ≤ r) (P : C^∞⟮IEuclFin(n), cylOpens h2 W' y₀ r'; ℝ⟯),
      ∀ j : Fin (n - 2),
        coordDeriv ⟨j.1 + 2, by omega⟩ P = restrictSmoothFun (cylOpens_mono h2 hW' hr') (F j) := by
  let V := cylOpens h2 W y₀ r
  let π_qy : EuclFin(n - 2) × (EuclFin(2) × ℝ) →L[ℝ] EuclFin(n) :=
    (joinLoHi h2).comp (((ContinuousLinearMap.fst ℝ (EuclFin(2)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclFin(n - 2)) (EuclFin(2) × ℝ))).prod
        (ContinuousLinearMap.fst ℝ (EuclFin(n - 2)) (EuclFin(2) × ℝ)))
  let L_j (j : Fin (n - 2)) : ℝ →L[ℝ] (EuclFin(n - 2) →L[ℝ] (EuclFin(2) × ℝ)) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) j) ((0 : EuclFin(2)), (1 : ℝ)))
  have hL_j (j : Fin (n - 2)) (r : ℝ) (v : EuclFin(n - 2)) :
      L_j j r v = (0, r * v j) := by
    dsimp [L_j]; simp [ContinuousLinearMap.smulRight_apply]
  let F_clm : EuclFin(n) → EuclFin(n - 2) →L[ℝ] (EuclFin(2) × ℝ) :=
    fun z ↦ ∑ j : Fin (n - 2), L_j j (extEuclFun (F j) z)
  let Ω : Set (EuclFin(n - 2) × (EuclFin(2) × ℝ)) := π_qy ⁻¹' (V : Set (EuclFin(n)))
  have hΩ_open : IsOpen Ω := V.isOpen.preimage π_qy.continuous
  have hp₀_Ω : (y₀, (q₀, (0 : ℝ))) ∈ Ω :=
    ⟨by change projLo h2 (joinLoHi h2 (q₀, y₀)) ∈ W; rw [projLo_joinLoHi]; exact hq₀,
     by
       change projHi n (joinLoHi h2 (q₀, y₀)) ∈ Metric.ball y₀ r
       rw [projHi_joinLoHi]; exact Metric.mem_ball_self hr⟩
  let f_frob := F_clm ∘ π_qy
  have hf_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) f_frob Ω := by
    rw [show (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ by simp]
    exact (ContDiffOn.sum fun j _ ↦
      (L_j j).contDiff.comp_contDiffOn (contDiffOn_extEuclFun (F j))).comp
      π_qy.contDiff.contDiffOn fun _ hp ↦ hp
  have hf_int : ∀ᶠ p in 𝓝 (y₀, (q₀, (0 : ℝ))), IsFrobeniusIntegrableAt f_frob p := by
    filter_upwards [hΩ_open.mem_nhds hp₀_Ω] with p hp
    rw [isFrobeniusIntegrableAt_iff]; intro u w
    let x_pt : V := ⟨π_qy p, hp⟩
    have hF_fd : HasFDerivAt F_clm
        (∑ j : Fin (n - 2), (L_j j).comp (fderiv ℝ (extEuclFun (F j)) (x_pt : EuclFin(n))))
        (x_pt : EuclFin(n)) := by
      have h := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
        (L_j j).hasFDerivAt.comp (x_pt : EuclFin(n))
          (((contDiffOn_extEuclFun (F j)).contDiffAt (V.isOpen.mem_nhds hp)).differentiableAt
            (by simp)).hasFDerivAt
      simpa [F_clm, Finset.sum_fn] using h
    have hff_fd : fderiv ℝ f_frob p =
        (∑ j : Fin (n - 2), (L_j j).comp
          (fderiv ℝ (extEuclFun (F j)) (x_pt : EuclFin(n)))).comp π_qy :=
      (hF_fd.comp p π_qy.hasFDerivAt).fderiv
    have hπ_step (a : EuclFin(n - 2)) : π_qy (a, f_frob p a) =
        ∑ i : Fin (n - 2), a i • EuclideanSpace.basisFun (Fin n) ℝ ⟨i.1 + 2, by omega⟩ := by
      have hfst0 : (f_frob p a).1 = 0 := by
        dsimp [f_frob, F_clm]; rw [FunLike.coe_sum, Finset.sum_apply, Prod.fst_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hL_j]
      change joinLoHi h2 ((f_frob p a).1, a) = _; rw [hfst0]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n - 2)) ℝ).sum_repr a]
      have hpair : ((0 : EuclFin(2)), ∑ i : Fin (n - 2), a i •
          EuclideanSpace.basisFun (Fin (n - 2)) ℝ i) =
        ∑ i : Fin (n - 2), a i • ((0 : EuclFin(2)), EuclideanSpace.basisFun (Fin (n - 2)) ℝ i) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      simp only [EuclideanSpace.basisFun_repr]; rw [hpair, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, joinLoHi_zero_basisFun]
    have heval (a b : EuclFin(n - 2)) : fderiv ℝ f_frob p (a, f_frob p a) b =
        (0, ∑ j : Fin (n - 2), ∑ i : Fin (n - 2),
          a i * b j * coordDeriv ⟨i.1 + 2, by omega⟩ (F j) x_pt) := by
      rw [hff_fd, ContinuousLinearMap.comp_apply, hπ_step a, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hL_j]
      · rw [Prod.snd_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousLinearMap.comp_apply, hL_j]; dsimp only
        rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul,
          ← coordDeriv_apply_of_eventuallyEq (⟨i.1 + 2, by omega⟩ : Fin n) (F j) (x := x_pt)
            (EventuallyEq.of_eq (extEuclFun_comp_val (F j)))]; ring
    rw [heval u w, heval w u, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]; ring
  obtain ⟨sol, U_sol, hU_sol, hbase_sol, hsol_cd, -, hsol_init, hsol_deriv⟩ :=
    exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := (⊤ : ℕ∞)) hf_cd
      (hΩ_open.mem_nhds hp₀_Ω) hf_int
  obtain ⟨δ, hδ, hball_sol⟩ := Metric.mem_nhds_iff.1 (hU_sol.mem_nhds hbase_sol)
  obtain ⟨δ_W, hδ_W, hball_W⟩ := Metric.mem_nhds_iff.1 (W.isOpen.mem_nhds hq₀)
  let r' := min r (δ / 2); have hr'_pos : 0 < r' := lt_min hr (half_pos hδ)
  have hr'_le : r' ≤ r := min_le_left _ _
  let W' : Opens (EuclFin(2)) := ⟨Metric.ball q₀ (min δ_W (δ / 2)), Metric.isOpen_ball⟩
  have hW'_le : W' ≤ W := fun _ hq ↦ hball_W (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hq₀_W' : q₀ ∈ W' := Metric.mem_ball_self (lt_min hδ_W (half_pos hδ))
  have hmem_sol {y : EuclFin(n - 2)} {q : EuclFin(2)}
      (hy : y ∈ Metric.ball y₀ r') (hq : q ∈ W') : (y, (q, (0 : ℝ))) ∈ U_sol := by
    apply hball_sol; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_lt_of_le hy ((min_le_right _ _).trans (half_lt_self hδ).le), ?_⟩
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨lt_of_lt_of_le hq ((min_le_right _ _).trans (half_lt_self hδ).le), hδ⟩
  have hsol_fst {y : EuclFin(n - 2)} {q : EuclFin(2)}
      (hy : y ∈ Metric.ball y₀ r') (hq : q ∈ W') : (sol (y, (q, 0))).1 = q := by
    have hd {z : EuclFin(n - 2)} (hz : z ∈ Metric.ball y₀ r') :
        HasFDerivAt (fun w ↦ (sol (w, (q, 0))).1) (0 : EuclFin(n - 2) →L[ℝ] EuclFin(2)) z := by
      refine (hsol_deriv (z, (q, 0)) (hmem_sol hz hq)).fst.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (F_clm (π_qy (z, sol (z, (q, 0)))) v).1 = 0
      dsimp only [F_clm]; rw [FunLike.coe_sum, Finset.sum_apply, Prod.fst_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hL_j]
    rw [Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y₀ r').isPreconnected
      (fun _ hz ↦ (hd hz).differentiableAt.differentiableWithinAt) (fun _ hz ↦ (hd hz).fderiv)
      hy (Metric.mem_ball_self hr'_pos),
      hsol_init (q, 0) (hmem_sol (Metric.mem_ball_self hr'_pos) hq)]
  let V' := cylOpens h2 W' y₀ r'
  let P_eucl : EuclFin(n) → ℝ := fun z ↦ (sol (projHi n z, (projLo h2 z, 0))).2
  have hP_cd : ContDiffOn ℝ ∞ P_eucl (V' : Set (EuclFin(n))) :=
    contDiff_snd.comp_contDiffOn ((by simpa using hsol_cd : ContDiffOn ℝ ∞ sol U_sol).comp
      ((projHi n).contDiff.prodMk ((projLo h2).contDiff.prodMk contDiff_const)).contDiffOn
      fun _ hz ↦ hmem_sol hz.2 hz.1)
  let P : C^∞⟮IEuclFin(n), V'; ℝ⟯ :=
    ⟨fun x ↦ P_eucl (x : EuclFin(n)), fun x ↦ contMDiffAt_subtype_iff.2 <|
      contMDiffAt_iff_contDiffAt.2 <| hP_cd.contDiffAt (V'.isOpen.mem_nhds x.2)⟩
  refine ⟨W', hW'_le, hq₀_W', r', hr'_pos, hr'_le, P, fun j ↦ ?_⟩
  ext x
  let q := projLo h2 (x : EuclFin(n)); let y := projHi n (x : EuclFin(n))
  have hcomp_eq : (fun w : EuclFin(n - 2) ↦ P_eucl (joinLoHi h2 (q, w))) =
      fun w ↦ (sol (w, (q, 0))).2 := by
    funext w; dsimp [P_eucl]; rw [projHi_joinLoHi, projLo_joinLoHi]
  have hP_pt : HasFDerivAt P_eucl (fderiv ℝ P_eucl (x : EuclFin(n))) (joinLoHi h2 (q, y)) := by
    rw [show joinLoHi h2 (q, y) = (x : EuclFin(n)) from joinLoHi_proj h2 _]
    exact ((hP_cd.contDiffAt (V'.isOpen.mem_nhds x.2)).differentiableAt (by simp)).hasFDerivAt
  have hd1 := hP_pt.comp y ((joinLoHi h2).hasFDerivAt.comp y
    ((hasFDerivAt_const q y).prodMk (hasFDerivAt_id y)))
  have hd1' : HasFDerivAt (fun w : EuclFin(n - 2) ↦ (sol (w, (q, 0))).2)
      (((fderiv ℝ P_eucl (x : EuclFin(n))).comp (joinLoHi h2)).comp
        ((0 : EuclFin(n - 2) →L[ℝ] EuclFin(2)).prod (ContinuousLinearMap.id ℝ (EuclFin(n - 2)))))
      y := by rw [← hcomp_eq]; exact hd1
  have hd_eq := hd1'.unique (hsol_deriv (y, (q, 0)) (hmem_sol x.2.2 x.2.1)).snd
  have hej := DFunLike.congr_fun hd_eq (EuclideanSpace.basisFun (Fin (n - 2)) ℝ j)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hej
  have hprod_b :
      ((0 : EuclFin(n - 2) →L[ℝ] EuclFin(2)).prod (ContinuousLinearMap.id ℝ (EuclFin(n - 2))))
        (EuclideanSpace.basisFun (Fin (n - 2)) ℝ j) =
        (0, EuclideanSpace.basisFun (Fin (n - 2)) ℝ j) := rfl
  rw [hprod_b, joinLoHi_zero_basisFun h2 j] at hej
  have hP_eq : P_eucl ∘ (Subtype.val : V' → EuclFin(n)) = P := rfl
  rw [coordDeriv_apply_of_eventuallyEq _ P (EventuallyEq.of_eq hP_eq), restrictSmoothFun_apply, hej]
  have hπ_eq : π_qy (y, sol (y, (q, 0))) = (x : EuclFin(n)) := by
    change joinLoHi h2 ((sol (y, (q, 0))).1, y) = _; rw [hsol_fst x.2.2 x.2.1, joinLoHi_proj]
  change (F_clm (π_qy (y, sol (y, (q, 0)))) (EuclideanSpace.basisFun (Fin (n - 2)) ℝ j)).2 = _
  rw [hπ_eq]; dsimp only [F_clm]
  rw [FunLike.coe_sum, Finset.sum_apply, Prod.snd_sum, Finset.sum_eq_single j]
  · rw [hL_j]; dsimp only
    rw [EuclideanSpace.basisFun_apply, PiLp.single_eq_same, mul_one,
      extEuclFun_of_mem (F j) (cylOpens_mono h2 hW'_le hr'_le x.2)]
  · intro a _ ha
    rw [hL_j]; dsimp only
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_eq_right ha, mul_zero]
  · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem

private theorem singleBlockAtlasRHS_partial_second {n : ℕ} (hn : 0 < n) (h2 : 1 < n)
    {U : Opens (EuclFin(n))} {k : ℕ} (hk1 : k + 1 < n) {v : VF(n, U)}
    (hv0 : compFun v ⟨0, hn⟩ = 0)
    (hAt : ∀ m l : Fin n, m.1 ≤ k → coordDeriv l (compFun v m) = singleBlockAtlasRHS v m l)
    (a b : Fin (n - 2)) :
    coordDeriv ⟨a.1 + 2, by omega⟩ (singleBlockAtlasRHS v ⟨k + 1, hk1⟩ ⟨b.1 + 2, by omega⟩) =
      if hgt : k < a.1 + b.1 + 2 then 0
      else if _ : a.1 + b.1 + 2 = k then
        ((a.1 + 2 : ℝ) * (b.1 + 2 : ℝ)) •
          coordDeriv ⟨1, h2⟩ (coordDeriv ⟨1, h2⟩ (compFun v ⟨1, h2⟩))
      else
        ((a.1 + 2 : ℝ) * (b.1 + 2 : ℝ)) •
            coordDeriv ⟨1, h2⟩ (coordDeriv ⟨1, h2⟩ (compFun v ⟨k - 1 - (a.1 + b.1), by omega⟩)) -
          ((b.1 + 2 : ℝ) * ((a.1 + 2 : ℝ) - 1) + ((b.1 + 2 : ℝ) - 1) * (a.1 + 2 : ℝ)) •
            coordDeriv ⟨1, h2⟩ (coordDeriv ⟨0, hn⟩ (compFun v ⟨k - 2 - (a.1 + b.1), by omega⟩)) +
          (((b.1 + 2 : ℝ) - 1) * ((a.1 + 2 : ℝ) - 1)) •
            coordDeriv ⟨0, hn⟩
              (coordDeriv ⟨0, hn⟩ (compFun v ⟨k - 3 - (a.1 + b.1), by omega⟩)) := by
  have h0_fin : ∀ h, (⟨0, h⟩ : Fin n) = ⟨0, hn⟩ := fun _ ↦ Fin.ext rfl
  have h1_fin : ∀ h, (⟨1, h⟩ : Fin n) = ⟨1, h2⟩ := fun _ ↦ Fin.ext rfl
  by_cases hbk : k + 1 < b.1 + 2
  · rw [singleBlockAtlasRHS_of_gt v (by dsimp; omega), map_zero, dite_eq_left (by omega)]
  · have hble : b.1 + 2 ≤ k + 1 := Nat.not_lt.1 hbk
    rw [singleBlockAtlasRHS_of_le_of_pos v (by dsimp; omega) hble, h0_fin _, h1_fin _,
      map_sub, (coordDeriv (U := U) ⟨a.1 + 2, by omega⟩).map_smul,
      (coordDeriv (U := U) ⟨a.1 + 2, by omega⟩).map_smul,
      coordDeriv_comm (⟨a.1 + 2, by omega⟩ : Fin n) ⟨1, h2⟩,
      coordDeriv_comm (⟨a.1 + 2, by omega⟩ : Fin n) ⟨0, hn⟩]
    have hm1_le : k + 1 - (b.1 + 2) + 1 ≤ k := by omega
    have hm2_le : k + 1 - (b.1 + 2) ≤ k := by omega
    split_ifs with hgt heq
    · rw [hAt ⟨k + 1 - (b.1 + 2) + 1, by omega⟩ ⟨a.1 + 2, by omega⟩ hm1_le,
        singleBlockAtlasRHS_of_gt v (by dsimp; omega),
        hAt ⟨k + 1 - (b.1 + 2), by omega⟩ ⟨a.1 + 2, by omega⟩ hm2_le,
        singleBlockAtlasRHS_of_gt v (by dsimp; omega),
        map_zero, map_zero, smul_zero, smul_zero, sub_zero]
    · have hd1 : coordDeriv ⟨a.1 + 2, by omega⟩
          (compFun v ⟨k + 1 - (b.1 + 2) + 1, by omega⟩) =
          ((a.1 + 2 : ℕ) : ℝ) • coordDeriv ⟨1, h2⟩ (compFun v ⟨1, h2⟩) := by
        rw [hAt ⟨k + 1 - (b.1 + 2) + 1, by omega⟩ ⟨a.1 + 2, by omega⟩ hm1_le,
          singleBlockAtlasRHS_of_le_of_pos v (by dsimp; omega) (by dsimp; omega)]
        have hf1 : (⟨k + 1 - (b.1 + 2) + 1 - (a.1 + 2) + 1, by omega⟩ : Fin n) = ⟨1, h2⟩ :=
          Fin.ext (by dsimp; omega)
        have hf0 : (⟨k + 1 - (b.1 + 2) + 1 - (a.1 + 2), by omega⟩ : Fin n) = ⟨0, hn⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hf1, hf0, hv0, map_zero, smul_zero, sub_zero, h1_fin]
      rw [hd1, hAt ⟨k + 1 - (b.1 + 2), by omega⟩ ⟨a.1 + 2, by omega⟩ hm2_le,
        singleBlockAtlasRHS_of_gt v (by dsimp; omega),
        (coordDeriv (U := U) ⟨1, h2⟩).map_smul, map_zero, smul_zero, sub_zero, smul_smul]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [mul_comm ((b.1 : ℝ) + 2) ((a.1 : ℝ) + 2)]
    · have hal1 : a.1 + 2 ≤ k + 1 - (b.1 + 2) + 1 := by omega
      have hal2 : a.1 + 2 ≤ k + 1 - (b.1 + 2) := by omega
      have hd1 := hAt ⟨k + 1 - (b.1 + 2) + 1, by omega⟩ ⟨a.1 + 2, by omega⟩ hm1_le
      have hd2 := hAt ⟨k + 1 - (b.1 + 2), by omega⟩ ⟨a.1 + 2, by omega⟩ hm2_le
      rw [hd1, hd2, singleBlockAtlasRHS_of_le_of_pos v (by dsimp; omega) hal1,
        singleBlockAtlasRHS_of_le_of_pos v (by dsimp; omega) hal2,
        h0_fin _, h0_fin _, h1_fin _, h1_fin _]
      have hf11 : (⟨k + 1 - (b.1 + 2) + 1 - (a.1 + 2) + 1, by omega⟩ : Fin n) =
          ⟨k - 1 - (a.1 + b.1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hf10 : (⟨k + 1 - (b.1 + 2) + 1 - (a.1 + 2), by omega⟩ : Fin n) =
          ⟨k - 2 - (a.1 + b.1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hf01 : (⟨k + 1 - (b.1 + 2) - (a.1 + 2) + 1, by omega⟩ : Fin n) =
          ⟨k - 2 - (a.1 + b.1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hf00 : (⟨k + 1 - (b.1 + 2) - (a.1 + 2), by omega⟩ : Fin n) =
          ⟨k - 3 - (a.1 + b.1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hf11, hf10, hf01, hf00]
      change ((b.1 + 2 : ℕ) : ℝ) • coordDeriv (⟨1, h2⟩ : Fin n)
          (((a.1 + 2 : ℕ) : ℝ) • coordDeriv (⟨1, h2⟩ : Fin n) _ -
            (((a.1 + 2 : ℕ) : ℝ) - 1) • coordDeriv (⟨0, hn⟩ : Fin n) _) -
        (((b.1 + 2 : ℕ) : ℝ) - 1) • coordDeriv (⟨0, hn⟩ : Fin n)
          (((a.1 + 2 : ℕ) : ℝ) • coordDeriv (⟨1, h2⟩ : Fin n) _ -
            (((a.1 + 2 : ℕ) : ℝ) - 1) • coordDeriv (⟨0, hn⟩ : Fin n) _) = _
      rw [map_sub, map_sub, (coordDeriv (U := U) ⟨1, h2⟩).map_smul,
        (coordDeriv (U := U) ⟨1, h2⟩).map_smul, (coordDeriv (U := U) ⟨0, hn⟩).map_smul,
        (coordDeriv (U := U) ⟨0, hn⟩).map_smul, coordDeriv_comm (⟨0, hn⟩ : Fin n) ⟨1, h2⟩]
      ext x
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
      ring

private theorem singleBlockAtlasRHS_partial_symm {n : ℕ} (hn : 0 < n) (h2 : 1 < n)
    {U : Opens (EuclFin(n))} {k : ℕ} (hk1 : k + 1 < n) {v : VF(n, U)}
    (hv0 : compFun v ⟨0, hn⟩ = 0)
    (hAt : ∀ m l : Fin n, m.1 ≤ k → coordDeriv l (compFun v m) = singleBlockAtlasRHS v m l)
    (i j : Fin (n - 2)) :
    coordDeriv ⟨i.1 + 2, by omega⟩ (singleBlockAtlasRHS v ⟨k + 1, hk1⟩ ⟨j.1 + 2, by omega⟩) =
      coordDeriv ⟨j.1 + 2, by omega⟩ (singleBlockAtlasRHS v ⟨k + 1, hk1⟩ ⟨i.1 + 2, by omega⟩) := by
  rw [singleBlockAtlasRHS_partial_second hn h2 hk1 hv0 hAt i j,
    singleBlockAtlasRHS_partial_second hn h2 hk1 hv0 hAt j i]
  simp_rw [Nat.add_comm j.1 i.1, mul_comm ((j.1 : ℝ) + 2) ((i.1 : ℝ) + 2)]
  split_ifs with hgt heq
  · rfl
  · rfl
  · congr 1
    · congr 1; congr 1; ring
    · congr 1; ring

private theorem coordDeriv_hi_bracket_cand_eq_zero {n : ℕ} {U : Opens (EuclFin(n))} {k : ℕ}
    (hk1 : k + 1 < n) {E_sec w : VF(n, U)} (hE_at : IsSingleBlockAtlas E_sec)
    (hw_hi : ∀ m : Fin n, k + 1 < m.1 → compFun w m = 0)
    (hw_at : ∀ m l : Fin n, m.1 ≤ k + 1 → coordDeriv l (compFun w m) = singleBlockAtlasRHS w m l)
    (hbr_lo : ∀ m : Fin n, m.1 ≤ k → compFun (sbBr(n, U) E_sec w) m = 0)
    (l : Fin n) (hl : 2 ≤ l.1) :
    coordDeriv l (compFun (sbBr(n, U) E_sec w) ⟨k + 1, hk1⟩) = 0 := by
  have hbr_le (r : Fin n) (hr : r.1 ≤ k + 1) : compFun (sbBr(n, U) E_sec w) r =
      ∑ t : Fin (k + 2),
        (compFun E_sec ⟨t.1, by omega⟩ * coordDeriv ⟨t.1, by omega⟩ (compFun w r) -
          compFun w ⟨t.1, by omega⟩ * coordDeriv ⟨t.1, by omega⟩ (compFun E_sec r)) := by
    rw [compFun_bracket]
    let emb := Fin.castLEEmb (by omega : k + 2 ≤ n)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · rfl
    · intro t _ ht_not
      have ht_ge : k + 2 ≤ t.1 := by
        by_contra hlt; exact ht_not (Finset.mem_map.2 ⟨⟨t.1, Nat.lt_of_not_le hlt⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hw_at r t hr, singleBlockAtlasRHS_of_gt w (by omega), hw_hi t (by omega),
        mul_zero, zero_mul, sub_self]
  by_cases hlk : k + 1 < l.1
  · rw [hbr_le ⟨k + 1, hk1⟩ le_rfl, map_sum]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hd1 : coordDeriv l (compFun E_sec ⟨t.1, by omega⟩) = 0 :=
      hE_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
    have hd2 : coordDeriv l (compFun w ⟨k + 1, hk1⟩) = 0 :=
      (hw_at ⟨k + 1, hk1⟩ l le_rfl).trans (singleBlockAtlasRHS_of_gt w hlk)
    have hd3 : coordDeriv l (compFun w ⟨t.1, by omega⟩) = 0 :=
      (hw_at ⟨t.1, by omega⟩ l (by dsimp; omega)).trans
        (singleBlockAtlasRHS_of_gt w (by dsimp; omega))
    have hd4 : coordDeriv l (compFun E_sec ⟨k + 1, hk1⟩) = 0 :=
      hE_at.coordDeriv_eq_zero_of_lt hlk
    rw [map_sub, (coordDeriv (U := U) l).leibniz, (coordDeriv (U := U) l).leibniz,
      coordDeriv_comm l (⟨t.1, by omega⟩ : Fin n), coordDeriv_comm l (⟨t.1, by omega⟩ : Fin n),
      hd1, hd2, hd3, hd4]
    simp only [map_zero, smul_zero, add_zero, sub_self]
  · have hle : l.1 ≤ k + 1 := Nat.not_lt.1 hlk
    ext x₀
    let L_tr : EuclFin(k + 2) →L[ℝ] EuclFin(n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦
          if hi : i.1 < k + 2 then EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, hi⟩ : Fin (k + 2)) else 0)
    let c₀ : EuclFin(n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
      if i.1 < k + 2 then 0 else (x₀ : EuclFin(n)) i
    let ι_tr : EuclFin(k + 2) → EuclFin(n) := fun u ↦ c₀ + L_tr u
    have hι_cd : ContDiff ℝ ∞ ι_tr := contDiff_const.add L_tr.contDiff
    let u₀ : EuclFin(k + 2) :=
      (WithLp.equiv 2 (Fin (k + 2) → ℝ)).symm fun i ↦ (x₀ : EuclFin(n)) ⟨i.1, by omega⟩
    have hι_u₀ : ι_tr u₀ = (x₀ : EuclFin(n)) := by
      refine PiLp.ext fun i ↦ ?_; change c₀ i + L_tr u₀ i = (x₀ : EuclFin(n)) i
      simp [c₀, L_tr, u₀]; split_ifs <;> simp
    let U_tr : Opens (EuclFin(k + 2)) :=
      ⟨ι_tr ⁻¹' (U : Set (EuclFin(n))), U.isOpen.preimage hι_cd.continuous⟩
    have hu₀_mem : u₀ ∈ U_tr := by change ι_tr u₀ ∈ U; rw [hι_u₀]; exact x₀.2
    let pull_tr (f : C^∞⟮IEuclFin(n), U; ℝ⟯) : C^∞⟮IEuclFin(k + 2), U_tr; ℝ⟯ :=
      ⟨fun z ↦ f ⟨ι_tr (z : EuclFin(k + 2)), z.2⟩,
        f.contMDiff.comp <| (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 <|
          hι_cd.contMDiff.comp contMDiff_subtype_val⟩
    have hpull_deriv (f : C^∞⟮IEuclFin(n), U; ℝ⟯) (j : Fin (k + 2)) :
        coordDeriv j (pull_tr f) = pull_tr (coordDeriv ⟨j.1, by omega⟩ f) := by
      ext z
      let G : EuclFin(k + 2) → ℝ := extEuclFun f ∘ ι_tr
      have hG_eq : G ∘ (Subtype.val : U_tr → EuclFin(k + 2)) = pull_tr f :=
        funext fun z' ↦ extEuclFun_of_mem f z'.2
      have hf_d : DifferentiableAt ℝ (extEuclFun f) (ι_tr (z : EuclFin(k + 2))) :=
        ((contDiffOn_extEuclFun f).contDiffAt (U.isOpen.mem_nhds z.2)).differentiableAt (by simp)
      have hι_fd : HasFDerivAt ι_tr L_tr (z : EuclFin(k + 2)) :=
        (L_tr.hasFDerivAt (x := (z : EuclFin(k + 2)))).const_add c₀
      have hG_fd : HasFDerivAt G
          ((fderiv ℝ (extEuclFun f) (ι_tr (z : EuclFin(k + 2)))).comp L_tr)
          (z : EuclFin(k + 2)) := HasFDerivAt.comp (z : EuclFin(k + 2)) hf_d.hasFDerivAt hι_fd
      have hL_b : L_tr (EuclideanSpace.basisFun (Fin (k + 2)) ℝ j) =
          EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1, by omega⟩ := by
        have hj_lt := j.2; refine PiLp.ext fun i ↦ ?_; have hi_lt := i.2
        have hLi : (L_tr (EuclideanSpace.basisFun (Fin (k + 2)) ℝ j)) i =
            if hi : i.1 < k + 2 then
              (EuclideanSpace.basisFun (Fin (k + 2)) ℝ j) ⟨i.1, hi⟩
            else 0 := by
          change (if hi : i.1 < k + 2 then EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, hi⟩ : Fin (k + 2))
            else 0) (EuclideanSpace.basisFun (Fin (k + 2)) ℝ j) = _; split_ifs <;> rfl
        rw [hLi]; simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
        by_cases hi : i.1 < k + 2
        · rw [dite_eq_left hi]
          by_cases hij : (⟨i.1, hi⟩ : Fin (k + 2)) = j
          · rw [ite_eq_left hij,
              ite_eq_left (Fin.ext (by have := congrArg Fin.val hij; dsimp at *; omega))]
          · rw [ite_eq_right hij, ite_eq_right
              (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega)))]
        · rw [dite_eq_right hi, ite_eq_right
            (fun h ↦ hi (by have := congrArg Fin.val h; dsimp at *; omega))]
      rw [coordDeriv_apply_of_eventuallyEq j (pull_tr f) (EventuallyEq.of_eq hG_eq),
        hG_fd.fderiv, ContinuousLinearMap.comp_apply, hL_b]
      exact (coordDeriv_apply_of_eventuallyEq (⟨j.1, by omega⟩ : Fin n) f
        (x := ⟨ι_tr (z : EuclFin(k + 2)), z.2⟩) (EventuallyEq.of_eq (extEuclFun_comp_val f))).symm
    let mk_tr (X : VF(n, U)) : VF(k + 2, U_tr) :=
      ∑ i : Fin (k + 2), pull_tr (compFun X ⟨i.1, by omega⟩) • coordField U_tr i
    have hcomp_tr (X : VF(n, U)) (i : Fin (k + 2)) :
        compFun (mk_tr X) i = pull_tr (compFun X ⟨i.1, by omega⟩) := by
      dsimp [mk_tr]; rw [compFun_sum, Finset.sum_eq_single i]
      · rw [compFun_smul, compFun_coordField_self, mul_one]
      · intro a _ ha; rw [compFun_smul, compFun_coordField_of_ne U_tr ha.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hat_tr (X : VF(n, U))
        (hX : ∀ m a : Fin n, m.1 ≤ k + 1 →
          coordDeriv a (compFun X m) = singleBlockAtlasRHS X m a) :
        IsSingleBlockWeakEventualIdentity (mk_tr X) := by
      refine (isSingleBlockWeakEventualIdentity_iff _).2
        ((singleBlock_isPseudoeventualIdentity_iff_atlas U_tr _).2
          ((isSingleBlockAtlas_iff _).2 fun m a ↦ ?_))
      rw [hcomp_tr, hpull_deriv, hX ⟨m.1, by omega⟩ ⟨a.1, by omega⟩ (by dsimp; omega)]
      by_cases ham : a.1 ≤ m.1
      · rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
        · rw [singleBlockAtlasRHS_of_eq_zero _ ha0, singleBlockAtlasRHS_of_eq_zero X ha0,
            hcomp_tr, hpull_deriv]
        · rw [singleBlockAtlasRHS_of_le_of_pos _ hapos ham,
            singleBlockAtlasRHS_of_le_of_pos X (by dsimp; exact hapos) (by dsimp; exact ham),
            hcomp_tr, hcomp_tr, hpull_deriv, hpull_deriv]
          ext z; simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, pull_tr]; rfl
      · rw [singleBlockAtlasRHS_of_gt _ (Nat.lt_of_not_le ham),
          singleBlockAtlasRHS_of_gt X (Nat.lt_of_not_le ham)]; ext; simp [pull_tr]
    have hB_at : IsSingleBlockAtlas (sbBr(k + 2, U_tr) (mk_tr E_sec) (mk_tr w)) :=
      (singleBlock_isPseudoeventualIdentity_iff_atlas U_tr _).1
        ((isSingleBlockWeakEventualIdentity_iff _).1
          ((hat_tr E_sec fun m a _ ↦ (isSingleBlockAtlas_iff E_sec).1 hE_at m a).bracket
            (hat_tr w hw_at)))
    have hB_comp (r : Fin (k + 2)) : compFun (sbBr(k + 2, U_tr) (mk_tr E_sec) (mk_tr w)) r =
        pull_tr (compFun (sbBr(n, U) E_sec w) ⟨r.1, by omega⟩) := by
      rw [compFun_bracket, hbr_le ⟨r.1, by omega⟩ (by dsimp; omega)]; ext z
      simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
        Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, pull_tr]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [hcomp_tr, hcomp_tr, hcomp_tr, hcomp_tr, hpull_deriv, hpull_deriv]; rfl
    have hB0 : coordDeriv ⟨l.1, by omega⟩
        (compFun (sbBr(k + 2, U_tr) (mk_tr E_sec) (mk_tr w)) ⟨k + 1, by omega⟩) = 0 := by
      rw [hB_at.coordDeriv_eq_of_le (by dsimp; omega) (by dsimp; exact hle), hB_comp, hB_comp,
        hbr_lo ⟨k + 1 - l.1 + 1, by omega⟩ (by dsimp; omega),
        hbr_lo ⟨k + 1 - l.1, by omega⟩ (by dsimp; omega)]
      have h0 : pull_tr (0 : C^∞⟮IEuclFin(n), U; ℝ⟯) = 0 := by ext; rfl
      rw [h0, map_zero, map_zero, smul_zero, smul_zero, sub_zero]
    rw [hB_comp ⟨k + 1, by omega⟩, hpull_deriv] at hB0
    have heval := congrArg (· ⟨u₀, hu₀_mem⟩) hB0
    have hx₀_eq : (⟨ι_tr u₀, hu₀_mem⟩ : U) = x₀ := Subtype.ext hι_u₀
    dsimp only [pull_tr] at heval; rw [ContMDiffMap.coeFn_mk] at heval
    simpa only [show (⟨l.1, by omega⟩ : Fin n) = l from Fin.ext rfl,
      show (⟨k + 1, by omega⟩ : Fin n) = ⟨k + 1, hk1⟩ from Fin.ext rfl, hx₀_eq,
      ContMDiffMap.coe_zero, Pi.zero_apply] using heval

private theorem singleBlockAtlasRHS_eq_of_compFun_eq_le {n : ℕ} {V U : Opens (EuclFin(n))}
    (hVU : V ≤ U) {X : VF(n, V)} {Y : VF(n, U)} {k : ℕ}
    (hXY : ∀ a : Fin n, a.1 ≤ k → compFun X a = restrictSmoothFun hVU (compFun Y a))
    (m l : Fin n) (hm : m.1 ≤ k + 1) (hl_cases : m.1 ≤ k ∨ 2 ≤ l.1) :
    singleBlockAtlasRHS X m l = restrictSmoothFun hVU (singleBlockAtlasRHS Y m l) := by
  by_cases hlm : l.1 ≤ m.1
  · rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
    · rcases hl_cases with hmk | hl2
      · rw [singleBlockAtlasRHS_of_eq_zero X hl0, singleBlockAtlasRHS_of_eq_zero Y hl0,
          hXY m hmk, restrictSmoothFun_coordDeriv]
      · omega
    · rw [singleBlockAtlasRHS_of_le_of_pos X hlpos hlm,
        singleBlockAtlasRHS_of_le_of_pos Y hlpos hlm,
        hXY ⟨m.1 - l.1 + 1, by omega⟩ (by dsimp; rcases hl_cases with _ | _ <;> omega),
        hXY ⟨m.1 - l.1, by omega⟩ (by dsimp; omega),
        ← restrictSmoothFun_coordDeriv, ← restrictSmoothFun_coordDeriv, map_sub]
      ext z; simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, restrictSmoothFun_apply]
  · rw [singleBlockAtlasRHS_of_gt X (Nat.lt_of_not_le hlm),
      singleBlockAtlasRHS_of_gt Y (Nat.lt_of_not_le hlm), map_zero]

private theorem compFun_bracket_coordField_lt {n : ℕ} {V : Opens (EuclFin(n))} {E : VF(n, V)}
    (hE_at : IsSingleBlockAtlas E) (f : C^∞⟮IEuclFin(n), V; ℝ⟯) {r m : Fin n} (hmr : m.1 < r.1) :
    compFun (sbBr(n, V) E (f • coordField V r)) m = 0 := by
  rw [compFun_bracket]; refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [compFun_smul, compFun_coordField_of_ne V (by intro h; subst h; omega), mul_zero, map_zero,
    mul_zero, zero_sub, neg_eq_zero]
  by_cases htr : t = r
  · subst htr; rw [hE_at.coordDeriv_eq_zero_of_lt hmr, mul_zero]
  · rw [compFun_smul, compFun_coordField_of_ne V htr, mul_zero, zero_mul]

private theorem compFun_bracket_pullLo_self {n : ℕ} (hn : 0 < n) (h2 : 1 < n)
    {W : Opens (EuclFin(2))} {y₀ : EuclFin(n - 2)} {r₀ : ℝ}
    {E : VF(n, cylOpens h2 W y₀ r₀)} (g : C^∞⟮IEuclFin(2), W; ℝ⟯) (r : Fin n) :
    compFun (sbBr(n, cylOpens h2 W y₀ r₀) E
      (pullLo (y₀ := y₀) (r := r₀) h2 g • coordField (cylOpens h2 W y₀ r₀) r)) r =
      compFun E ⟨0, hn⟩ * pullLo (y₀ := y₀) (r := r₀) h2 (coordDeriv 0 g) +
        compFun E ⟨1, h2⟩ * pullLo (y₀ := y₀) (r := r₀) h2 (coordDeriv 1 g) -
        pullLo (y₀ := y₀) (r := r₀) h2 g * coordDeriv r (compFun E r) := by
  let V := cylOpens h2 W y₀ r₀
  rw [compFun_bracket, Finset.sum_sub_distrib]; congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2
        ⟨by intro h; exact absurd (congrArg Fin.val h) (by dsimp; omega),
          Finset.mem_univ (⟨1, h2⟩ : Fin n)⟩),
      Finset.sum_eq_zero (fun t ht ↦ by
        have ht1 : t ≠ ⟨1, h2⟩ := (Finset.mem_erase.1 ht).1
        have ht0 : t ≠ ⟨0, hn⟩ := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
        rw [compFun_smul, compFun_coordField_self, mul_one, coordDeriv_pullLo h2 g t,
          ite_eq_right (fun h ↦ ht0 (Fin.ext h)), ite_eq_right (fun h ↦ ht1 (Fin.ext h)),
          mul_zero]),
      add_zero, compFun_smul, compFun_coordField_self, mul_one, coordDeriv_pullLo h2 g ⟨0, hn⟩,
      coordDeriv_pullLo h2 g ⟨1, h2⟩]; simp
  · rw [Finset.sum_eq_single r]
    · rw [compFun_smul, compFun_coordField_self, mul_one]
    · intro t _ htr; rw [compFun_smul, compFun_coordField_of_ne V htr, mul_zero, zero_mul]
    · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem

private theorem exists_v2_base_stage {n : ℕ} (hn : 0 < n) (h2 : 1 < n)
    {U U₀ : Opens (EuclFin(n))} (hU₀U : U₀ ≤ U) (p : U) {E_sec : VF(n, U)}
    (hE_at : IsSingleBlockAtlas E_sec) (hEp : compFun E_sec ⟨0, hn⟩ p ≠ 0)
    {q₀ : EuclFin(2)} {y₀ : EuclFin(n - 2)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hV₀_U₀ : cylOpens h2 ⟨Metric.ball q₀ δ₀, Metric.isOpen_ball⟩ y₀ δ₀ ≤ U₀)
    (hp_join : joinLoHi h2 (q₀, y₀) = (p : EuclFin(n))) :
    ∃ (W₁ : Opens (EuclFin(2))) (_ : q₀ ∈ W₁) (hV₁_U₀ : cylOpens h2 W₁ y₀ δ₀ ≤ U₀)
      (v₁ : VF(n, cylOpens h2 W₁ y₀ δ₀)),
      compFun v₁ ⟨0, hn⟩ = 0 ∧ (∀ x, compFun v₁ ⟨1, h2⟩ x ≠ 0) ∧
        (∀ m : Fin n, 1 < m.1 → compFun v₁ m = 0) ∧
        (∀ m l : Fin n, m.1 ≤ 1 → coordDeriv l (compFun v₁ m) = singleBlockAtlasRHS v₁ m l) ∧
        ∀ m : Fin n, m.1 ≤ 1 → compFun (sbBr(n, cylOpens h2 W₁ y₀ δ₀)
          (restrictVectorField (hV₁_U₀.trans hU₀U) E_sec) v₁) m = 0 := by
  let W₀ : Opens (EuclFin(2)) := ⟨Metric.ball q₀ δ₀, Metric.isOpen_ball⟩
  let V₀ := cylOpens h2 W₀ y₀ δ₀
  let E_V₀ := restrictVectorField (hV₀_U₀.trans hU₀U) E_sec
  have hE_V₀_at := hE_at.restrict (hV₀_U₀.trans hU₀U)
  let E₀_lo := sliceLo h2 hδ₀ (compFun E_V₀ ⟨0, hn⟩)
  let E₁_lo := sliceLo h2 hδ₀ (compFun E_V₀ ⟨1, h2⟩)
  have hE₀_pull : compFun E_V₀ ⟨0, hn⟩ = pullLo h2 E₀_lo :=
    eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hδ₀ _ fun _ _ ↦
      hE_V₀_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
  have hE₁_pull : compFun E_V₀ ⟨1, h2⟩ = pullLo h2 E₁_lo :=
    eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hδ₀ _ fun _ _ ↦
      hE_V₀_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
  have hq₀_W₀ : q₀ ∈ W₀ := Metric.mem_ball_self hδ₀
  have hE₀_ne : E₀_lo ⟨q₀, hq₀_W₀⟩ ≠ 0 := by
    have hp_mem : (p : EuclFin(n)) ∈ V₀ := by
      rw [← hp_join]; exact ⟨by change projLo h2 _ ∈ W₀; rw [projLo_joinLoHi]; exact hq₀_W₀,
        by
          change projHi n (joinLoHi h2 (q₀, y₀)) ∈ Metric.ball y₀ δ₀
          rw [projHi_joinLoHi]; exact Metric.mem_ball_self hδ₀⟩
    have hp_eq := congrArg (· ⟨(p : EuclFin(n)), hp_mem⟩) hE₀_pull
    have hproj_p : projLo h2 (p : EuclFin(n)) = q₀ := by rw [← hp_join, projLo_joinLoHi]
    have hEp' : compFun E_V₀ ⟨0, hn⟩ ⟨(p : EuclFin(n)), hp_mem⟩ ≠ 0 := by
      rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hEp
    rw [hp_eq, pullLo_apply] at hEp'
    have hpt : (⟨projLo h2 (p : EuclFin(n)), hp_mem.1⟩ : W₀) = ⟨q₀, hq₀_W₀⟩ := Subtype.ext hproj_p
    rwa [hpt] at hEp'
  obtain ⟨W₁, hW₁, hq₀_W₁, a₂, -, ha₂_ne, ha₂_pde⟩ :=
    exists_planarCommutingLead ⟨q₀, hq₀_W₀⟩ E₀_lo E₁_lo hE₀_ne
  let V₁ := cylOpens h2 W₁ y₀ δ₀
  have hV₁_V₀ : V₁ ≤ V₀ := cylOpens_mono h2 hW₁ le_rfl
  have hV₁_U₀ : V₁ ≤ U₀ := hV₁_V₀.trans hV₀_U₀
  let v₁ : VF(n, V₁) := pullLo (y₀ := y₀) (r := δ₀) h2 a₂ • coordField V₁ ⟨1, h2⟩
  have hv₁_ne1 {m : Fin n} (hm : m ≠ ⟨1, h2⟩) : compFun v₁ m = 0 := by
    rw [compFun_smul, compFun_coordField_of_ne V₁ hm, mul_zero]
  refine ⟨W₁, hq₀_W₁, hV₁_U₀, v₁,
    hv₁_ne1 (by intro h; exact absurd (congrArg Fin.val h) (by dsimp; omega)),
    fun x ↦ by rw [compFun_smul, compFun_coordField_self, mul_one]; exact ha₂_ne _,
    fun m hm ↦ hv₁_ne1 (by intro h; exact absurd (congrArg Fin.val h) (by dsimp; omega)),
    fun m l hm ↦ ?_, fun m hm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
    · rw [show m = ⟨0, hn⟩ from Fin.ext hm0]
      rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
      · exact (singleBlockAtlasRHS_of_eq_zero v₁ hl0).symm
      · rw [hv₁_ne1 (by intro h; exact absurd (congrArg Fin.val h) (by dsimp; omega)),
          map_zero, singleBlockAtlasRHS_of_gt v₁ hlpos]
    · rw [show m = ⟨1, h2⟩ from Fin.ext (by dsimp; omega)]
      by_cases hl0 : l.1 = 0
      · exact (singleBlockAtlasRHS_of_eq_zero v₁ hl0).symm
      · by_cases hl1 : l.1 = 1
        · exact (singleBlockAtlasRHS_of_eq_one v₁ hl1 le_rfl).symm
        · rw [singleBlockAtlasRHS_of_gt v₁ (by dsimp; omega), compFun_smul,
            compFun_coordField_self, mul_one, coordDeriv_pullLo h2 a₂ l,
            ite_eq_right hl0, ite_eq_right hl1]
  · let E_V₁ := restrictVectorField (hV₁_U₀.trans hU₀U) E_sec
    have hE_V₁_eq : E_V₁ = restrictVectorField hV₁_V₀ E_V₀ :=
      coordSection_ext_iff.2 fun i ↦ by
        ext x; rw [compFun_restrictVectorField, restrictSmoothFun_apply,
          compFun_restrictVectorField, compFun_restrictVectorField,
          restrictSmoothFun_apply, restrictSmoothFun_apply]
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
    · rw [show m = ⟨0, hn⟩ from Fin.ext hm0]
      exact compFun_bracket_coordField_lt (r := ⟨1, h2⟩) (m := ⟨0, hn⟩)
        (hE_at.restrict (hV₁_U₀.trans hU₀U)) _ (by dsimp; omega)
    · rw [show m = ⟨1, h2⟩ from Fin.ext (by dsimp; omega), compFun_bracket_pullLo_self hn h2 a₂]
      have hE₀' : compFun E_V₁ ⟨0, hn⟩ = pullLo h2 (restrictSmoothFun hW₁ E₀_lo) := by
        have h := congrArg (restrictSmoothFun hV₁_V₀) hE₀_pull
        rwa [restrictSmoothFun_pullLo h2 hW₁ le_rfl, ← compFun_restrictVectorField,
          ← hE_V₁_eq] at h
      have hE₁' : compFun E_V₁ ⟨1, h2⟩ = pullLo h2 (restrictSmoothFun hW₁ E₁_lo) := by
        have h := congrArg (restrictSmoothFun hV₁_V₀) hE₁_pull
        rwa [restrictSmoothFun_pullLo h2 hW₁ le_rfl, ← compFun_restrictVectorField,
          ← hE_V₁_eq] at h
      rw [hE₀', hE₁', coordDeriv_pullLo h2 (restrictSmoothFun hW₁ E₁_lo) ⟨1, h2⟩]
      simp only [Nat.one_ne_zero, ↓reduceIte]; ext x
      simpa [pullLo_apply] using congrArg (· ⟨projLo h2 (x : EuclFin(n)), x.2.1⟩) ha₂_pde

private theorem exists_v2_succ_stage {n : ℕ} (hn : 0 < n) (h2 : 1 < n)
    {U U₀ : Opens (EuclFin(n))} (hU₀U : U₀ ≤ U) (p : U) {E_sec : VF(n, U)}
    (hE_at : IsSingleBlockAtlas E_sec) (hEp : compFun E_sec ⟨0, hn⟩ p ≠ 0)
    {q₀ : EuclFin(2)} {y₀ : EuclFin(n - 2)} (hp_join : joinLoHi h2 (q₀, y₀) = (p : EuclFin(n)))
    {k : ℕ} (hk_ge : 1 ≤ k) (hk1 : k + 1 < n)
    {W : Opens (EuclFin(2))} (hq₀_W : q₀ ∈ W) {r : ℝ} (hr : 0 < r)
    (hVU : cylOpens h2 W y₀ r ≤ U₀) (v : VF(n, cylOpens h2 W y₀ r))
    (hv0 : compFun v ⟨0, hn⟩ = 0) (hv1_ne : ∀ x, compFun v ⟨1, h2⟩ x ≠ 0)
    (hv_hi : ∀ m : Fin n, k < m.1 → compFun v m = 0)
    (hv_at : ∀ m l : Fin n, m.1 ≤ k → coordDeriv l (compFun v m) = singleBlockAtlasRHS v m l)
    (hv_br : ∀ m : Fin n, m.1 ≤ k →
      compFun (sbBr(n, cylOpens h2 W y₀ r) (restrictVectorField (hVU.trans hU₀U) E_sec) v) m = 0) :
    ∃ (W'' : Opens (EuclFin(2))) (_ : q₀ ∈ W'') (r' : ℝ) (_ : 0 < r')
      (hV''_U₀ : cylOpens h2 W'' y₀ r' ≤ U₀) (v_next : VF(n, cylOpens h2 W'' y₀ r')),
      compFun v_next ⟨0, hn⟩ = 0 ∧ (∀ x, compFun v_next ⟨1, h2⟩ x ≠ 0) ∧
        (∀ m : Fin n, k + 1 < m.1 → compFun v_next m = 0) ∧
        (∀ m l : Fin n, m.1 ≤ k + 1 →
          coordDeriv l (compFun v_next m) = singleBlockAtlasRHS v_next m l) ∧
        ∀ m : Fin n, m.1 ≤ k + 1 → compFun (sbBr(n, cylOpens h2 W'' y₀ r')
          (restrictVectorField (hV''_U₀.trans hU₀U) E_sec) v_next) m = 0 := by
  obtain ⟨W', hW', hq₀_W', r', hr', hr'_le, P, hP_deriv⟩ :=
    exists_cylOpens_potential_of_symm h2 hq₀_W hr
      (fun j ↦ singleBlockAtlasRHS v ⟨k + 1, hk1⟩ ⟨j.1 + 2, by omega⟩)
      (singleBlockAtlasRHS_partial_symm hn h2 hk1 hv0 hv_at)
  let V' := cylOpens h2 W' y₀ r'
  have hV'V : V' ≤ cylOpens h2 W y₀ r := cylOpens_mono h2 hW' hr'_le
  have hV'_U₀ : V' ≤ U₀ := hV'V.trans hVU
  let E' := restrictVectorField (hV'_U₀.trans hU₀U) E_sec
  have hE'_at := hE_at.restrict (hV'_U₀.trans hU₀U)
  let w : VF(n, V') := restrictVectorField hV'V v + P • coordField V' ⟨k + 1, hk1⟩
  have hw_le (m : Fin n) (hm : m.1 ≤ k) : compFun w m = restrictSmoothFun hV'V (compFun v m) := by
    dsimp [w]; rw [compFun_add, compFun_restrictVectorField, compFun_smul,
      compFun_coordField_of_ne V' (by intro h; have := congrArg Fin.val h; dsimp at *; omega),
      mul_zero, add_zero]
  have hw_eq : compFun w ⟨k + 1, hk1⟩ = P := by
    dsimp [w]; rw [compFun_add, compFun_restrictVectorField,
      hv_hi ⟨k + 1, hk1⟩ (by dsimp; omega), map_zero, zero_add, compFun_smul,
      compFun_coordField_self, mul_one]
  have hw_hi (m : Fin n) (hm : k + 1 < m.1) : compFun w m = 0 := by
    dsimp [w]; rw [compFun_add, compFun_restrictVectorField, hv_hi m (by omega), map_zero,
      zero_add, compFun_smul, compFun_coordField_of_ne V'
        (by intro h; have := congrArg Fin.val h; dsimp at *; omega), mul_zero]
  have hw_at (m l : Fin n) (hm : m.1 ≤ k + 1) :
      coordDeriv l (compFun w m) = singleBlockAtlasRHS w m l := by
    by_cases hmk : m.1 ≤ k
    · rw [hw_le m hmk, ← restrictSmoothFun_coordDeriv, hv_at m l hmk,
        singleBlockAtlasRHS_eq_of_compFun_eq_le hV'V hw_le m l hm (Or.inl hmk)]
    · rw [show m = ⟨k + 1, hk1⟩ from Fin.ext (by dsimp; omega)]
      by_cases hl0 : l.1 = 0
      · exact (singleBlockAtlasRHS_of_eq_zero w hl0).symm
      · by_cases hl1 : l.1 = 1
        · exact (singleBlockAtlasRHS_of_eq_one w hl1 (by dsimp; omega)).symm
        · have hl2 : 2 ≤ l.1 := by omega
          have hli : l = ⟨(⟨l.1 - 2, by omega⟩ : Fin (n - 2)).1 + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hw_eq, hli, hP_deriv ⟨l.1 - 2, by omega⟩, ← hli,
            singleBlockAtlasRHS_eq_of_compFun_eq_le hV'V hw_le ⟨k + 1, hk1⟩ l le_rfl (Or.inr hl2)]
  have hw_br_lo (m : Fin n) (hm : m.1 ≤ k) : compFun (sbBr(n, V') E' w) m = 0 := by
    have hv'_br := congrArg (restrictSmoothFun hV'V) (hv_br m hm)
    rw [map_zero, ← compFun_restrictVectorField, restrictVectorField_bracket] at hv'_br
    have hE'_eq : E' = restrictVectorField hV'V (restrictVectorField (hVU.trans hU₀U) E_sec) :=
      coordSection_ext_iff.2 fun i ↦ by
        ext x; rw [compFun_restrictVectorField, restrictSmoothFun_apply,
          compFun_restrictVectorField, compFun_restrictVectorField,
          restrictSmoothFun_apply, restrictSmoothFun_apply]
    rw [map_add, compFun_add, compFun_bracket_coordField_lt (r := ⟨k + 1, hk1⟩) (m := m) hE'_at P
      (by dsimp; omega), add_zero, hE'_eq, hv'_br]
  let Φ := compFun (sbBr(n, V') E' w) ⟨k + 1, hk1⟩
  let E₀_lo := sliceLo h2 hr' (compFun E' ⟨0, hn⟩)
  let E₁_lo := sliceLo h2 hr' (compFun E' ⟨1, h2⟩)
  let c_lo := sliceLo h2 hr' (coordDeriv ⟨k + 1, hk1⟩ (compFun E' ⟨k + 1, hk1⟩))
  let Φ_lo := sliceLo h2 hr' Φ
  have hE₀_pull : compFun E' ⟨0, hn⟩ = pullLo h2 E₀_lo :=
    eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hr' _ fun _ _ ↦
      hE'_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
  have hE₁_pull : compFun E' ⟨1, h2⟩ = pullLo h2 E₁_lo :=
    eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hr' _ fun _ _ ↦
      hE'_at.coordDeriv_eq_zero_of_lt (by dsimp; omega)
  have hc_pull : coordDeriv ⟨k + 1, hk1⟩ (compFun E' ⟨k + 1, hk1⟩) = pullLo h2 c_lo := by
    refine eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hr' _ fun l hl ↦ ?_
    rw [hE'_at.coordDeriv_eq_of_le (by dsimp; omega) le_rfl, map_sub,
      (coordDeriv (U := V') l).map_smul, (coordDeriv (U := V') l).map_smul,
      coordDeriv_comm l (⟨1, by omega⟩ : Fin n), coordDeriv_comm l (⟨0, by omega⟩ : Fin n),
      hE'_at.coordDeriv_eq_zero_of_lt (by dsimp; omega),
      hE'_at.coordDeriv_eq_zero_of_lt (by dsimp; omega),
      map_zero, map_zero, smul_zero, smul_zero, sub_zero]
  have hΦ_pull : Φ = pullLo h2 Φ_lo :=
    eq_pullLo_sliceLo_of_coordDeriv_hi_eq_zero h2 hr' Φ
      (coordDeriv_hi_bracket_cand_eq_zero hk1 hE'_at hw_hi hw_at hw_br_lo)
  have hE₀_ne : E₀_lo ⟨q₀, hq₀_W'⟩ ≠ 0 := by
    have hp_mem : (p : EuclFin(n)) ∈ V' := by
      rw [← hp_join]; exact ⟨by change projLo h2 _ ∈ W'; rw [projLo_joinLoHi]; exact hq₀_W',
        by
          change projHi n (joinLoHi h2 (q₀, y₀)) ∈ Metric.ball y₀ r'
          rw [projHi_joinLoHi]; exact Metric.mem_ball_self hr'⟩
    have hp_eq := congrArg (· ⟨(p : EuclFin(n)), hp_mem⟩) hE₀_pull
    have hproj_p : projLo h2 (p : EuclFin(n)) = q₀ := by rw [← hp_join, projLo_joinLoHi]
    have hEp' : compFun E' ⟨0, hn⟩ ⟨(p : EuclFin(n)), hp_mem⟩ ≠ 0 := by
      rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hEp
    rw [hp_eq, pullLo_apply] at hEp'
    have hpt : (⟨projLo h2 (p : EuclFin(n)), hp_mem.1⟩ : W') = ⟨q₀, hq₀_W'⟩ := Subtype.ext hproj_p
    rwa [hpt] at hEp'
  obtain ⟨W'', hW'', hq₀_W'', g, -, hg_pde⟩ :=
    exists_planarTransport_solution ⟨q₀, hq₀_W'⟩ E₀_lo E₁_lo c_lo (-Φ_lo) hE₀_ne 0
  let V'' := cylOpens h2 W'' y₀ r'
  have hV''V' : V'' ≤ V' := cylOpens_mono h2 hW'' le_rfl
  have hV''_U₀ : V'' ≤ U₀ := hV''V'.trans hV'_U₀
  let v_next : VF(n, V'') :=
    restrictVectorField hV''V' w +
      pullLo (y₀ := y₀) (r := r') h2 g • coordField V'' ⟨k + 1, hk1⟩
  have hv_le (m : Fin n) (hm : m.1 ≤ k) :
      compFun v_next m = restrictSmoothFun hV''V' (compFun w m) := by
    dsimp [v_next]; rw [compFun_add, compFun_restrictVectorField, compFun_smul,
      compFun_coordField_of_ne V'' (by intro h; have := congrArg Fin.val h; dsimp at *; omega),
      mul_zero, add_zero]
  refine ⟨W'', hq₀_W'', r', hr', hV''_U₀, v_next, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv_le ⟨0, hn⟩ (Nat.zero_le _), hw_le ⟨0, hn⟩ (Nat.zero_le _), hv0, map_zero, map_zero]
  · intro x; rw [hv_le ⟨1, h2⟩ hk_ge, hw_le ⟨1, h2⟩ hk_ge, restrictSmoothFun_apply,
      restrictSmoothFun_apply]; exact hv1_ne _
  · intro m hm; dsimp [v_next]; rw [compFun_add, compFun_restrictVectorField, hw_hi m hm,
      map_zero, zero_add, compFun_smul, compFun_coordField_of_ne V''
        (by intro h; have := congrArg Fin.val h; dsimp at *; omega), mul_zero]
  · intro m l hm
    by_cases hmk : m.1 ≤ k
    · rw [hv_le m hmk, ← restrictSmoothFun_coordDeriv, hw_at m l hm,
        singleBlockAtlasRHS_eq_of_compFun_eq_le hV''V' hv_le m l hm (Or.inl hmk)]
    · rw [show m = ⟨k + 1, hk1⟩ from Fin.ext (by dsimp; omega)]
      by_cases hl0 : l.1 = 0
      · exact (singleBlockAtlasRHS_of_eq_zero v_next hl0).symm
      · by_cases hl1 : l.1 = 1
        · exact (singleBlockAtlasRHS_of_eq_one v_next hl1 (by dsimp; omega)).symm
        · dsimp [v_next]
          rw [compFun_add, compFun_restrictVectorField, compFun_smul, compFun_coordField_self,
            mul_one, map_add, ← restrictSmoothFun_coordDeriv, hw_at ⟨k + 1, hk1⟩ l le_rfl,
            coordDeriv_pullLo h2 g l, ite_eq_right hl0, ite_eq_right hl1, add_zero,
            singleBlockAtlasRHS_eq_of_compFun_eq_le hV''V' hv_le ⟨k + 1, hk1⟩ l le_rfl
              (Or.inr (by omega))]
  · intro m hm
    let E'' := restrictVectorField (hV''_U₀.trans hU₀U) E_sec
    change compFun (sbBr(n, V'') E'' v_next) m = 0
    have hE''_eq : E'' = restrictVectorField hV''V' E' :=
      coordSection_ext_iff.2 fun i ↦ by
        ext x; rw [compFun_restrictVectorField, restrictSmoothFun_apply,
          compFun_restrictVectorField, compFun_restrictVectorField,
          restrictSmoothFun_apply, restrictSmoothFun_apply]
    dsimp [v_next]; rw [map_add, compFun_add]
    by_cases hmk : m.1 ≤ k
    · have hbr1 := congrArg (restrictSmoothFun hV''V') (hw_br_lo m hmk)
      rw [map_zero, ← compFun_restrictVectorField, restrictVectorField_bracket] at hbr1
      rw [compFun_bracket_coordField_lt (r := ⟨k + 1, hk1⟩) (m := m)
        (hE_at.restrict _) _ (by dsimp; omega), add_zero, hE''_eq, hbr1]
    · rw [show m = ⟨k + 1, hk1⟩ from Fin.ext (by dsimp; omega),
        compFun_bracket_pullLo_self hn h2 g ⟨k + 1, hk1⟩]
      have hbr1 : compFun (sbBr(n, V'') E'' (restrictVectorField hV''V' w)) ⟨k + 1, hk1⟩ =
          pullLo h2 (restrictSmoothFun hW'' Φ_lo) := by
        have h := congrArg (restrictSmoothFun hV''V') hΦ_pull
        rwa [restrictSmoothFun_pullLo h2 hW'' le_rfl, ← compFun_restrictVectorField,
          restrictVectorField_bracket, ← hE''_eq] at h
      have hE₀'' : compFun E'' ⟨0, hn⟩ = pullLo h2 (restrictSmoothFun hW'' E₀_lo) := by
        have h := congrArg (restrictSmoothFun hV''V') hE₀_pull
        rwa [restrictSmoothFun_pullLo h2 hW'' le_rfl, ← compFun_restrictVectorField,
          ← hE''_eq] at h
      have hE₁'' : compFun E'' ⟨1, h2⟩ = pullLo h2 (restrictSmoothFun hW'' E₁_lo) := by
        have h := congrArg (restrictSmoothFun hV''V') hE₁_pull
        rwa [restrictSmoothFun_pullLo h2 hW'' le_rfl, ← compFun_restrictVectorField,
          ← hE''_eq] at h
      have hc'' : coordDeriv ⟨k + 1, hk1⟩ (compFun E'' ⟨k + 1, hk1⟩) =
          pullLo h2 (restrictSmoothFun hW'' c_lo) := by
        have h := congrArg (restrictSmoothFun hV''V') hc_pull
        rwa [restrictSmoothFun_pullLo h2 hW'' le_rfl, restrictSmoothFun_coordDeriv,
          ← compFun_restrictVectorField, ← hE''_eq] at h
      rw [hbr1, hE₀'', hE₁'', hc'']; ext x
      let hq_pt : W'' := ⟨projLo h2 (x : EuclFin(n)), x.2.1⟩
      have hpde_x := congrArg (· hq_pt) hg_pde
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, map_neg, Pi.sub_apply, Pi.add_apply,
        Pi.mul_apply, Pi.neg_apply, Pi.zero_apply] at hpde_x ⊢
      rw [pullLo_apply, pullLo_apply, pullLo_apply, pullLo_apply, pullLo_apply, pullLo_apply,
        pullLo_apply]
      change restrictSmoothFun hW'' Φ_lo hq_pt +
          (restrictSmoothFun hW'' E₀_lo hq_pt * coordDeriv 0 g hq_pt +
            restrictSmoothFun hW'' E₁_lo hq_pt * coordDeriv 1 g hq_pt -
            g hq_pt * restrictSmoothFun hW'' c_lo hq_pt) = 0
      linarith

private theorem exists_cylOpens_subset {n : ℕ} (h2 : 1 < n) {U₀ : Opens (EuclFin(n))}
    {p₀ : EuclFin(n)} (hp₀ : p₀ ∈ U₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      cylOpens h2 ⟨Metric.ball (projLo h2 p₀) δ₀, Metric.isOpen_ball⟩ (projHi n p₀) δ₀ ≤ U₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (U₀.isOpen.mem_nhds hp₀)
  let C := ‖joinLoHi h2‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun z ⟨hz1, hz2⟩ ↦ hball ?_⟩
  change projLo h2 z ∈ Metric.ball (projLo h2 p₀) (ε / C) at hz1
  change projHi n z ∈ Metric.ball (projHi n p₀) (ε / C) at hz2
  have hdiff : z - p₀ = joinLoHi h2 (projLo h2 z - projLo h2 p₀, projHi n z - projHi n p₀) := by
    rw [← Prod.mk_sub_mk, (joinLoHi h2).map_sub, joinLoHi_proj, joinLoHi_proj]
  rw [Metric.mem_ball, dist_eq_norm, hdiff]
  calc ‖joinLoHi h2 (projLo h2 z - projLo h2 p₀, projHi n z - projHi n p₀)‖
    _ ≤ ‖joinLoHi h2‖ * ‖(projLo h2 z - projLo h2 p₀, projHi n z - projHi n p₀)‖ :=
        (joinLoHi h2).le_opNorm _
    _ ≤ ‖joinLoHi h2‖ * (ε / C) := by
        gcongr; rw [Prod.norm_def, max_le_iff]
        exact ⟨(dist_eq_norm _ _).symm.trans_le (Metric.mem_ball.1 hz1).le,
          (dist_eq_norm _ _).symm.trans_le (Metric.mem_ball.1 hz2).le⟩
    _ < C * (ε / C) := by gcongr; exact lt_add_one _
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Constructive local smooth existence of a commuting weak-eventual identity `v₂` with
`compFun v₂ 0 = 0` and nowhere-vanishing subdiagonal component `compFun v₂ 1` around any point
`p : U` where `compFun E_sec 0 p ≠ 0`. -/
theorem exists_local_commuting_weakEventual_v2 {n : ℕ} (hn : 0 < n) {U : Opens (EuclFin(n))}
    (p : U) {E_sec : VF(n, U)} (hEw : IsSingleBlockWeakEventualIdentity E_sec)
    (hEp : compFun E_sec ⟨0, hn⟩ p ≠ 0) :
    ∃ (V : Opens (EuclFin(n))) (hVU : V ≤ U) (_ : (p : EuclFin(n)) ∈ V) (v₂ : VF(n, V)),
      (∀ x : V, compFun (restrictVectorField hVU E_sec) ⟨0, hn⟩ x ≠ 0) ∧
        IsSingleBlockWeakEventualIdentity v₂ ∧
        compFun v₂ ⟨0, hn⟩ = 0 ∧
        (∀ h2 : 1 < n, ∀ x : V, compFun v₂ ⟨1, h2⟩ x ≠ 0) ∧
        sbBr(n, V) (restrictVectorField hVU E_sec) v₂ = 0 := by
  let U₀ := nonZeroFunOpens U (compFun E_sec ⟨0, hn⟩)
  have hU₀U : U₀ ≤ U := nonZeroFunOpens_le U _
  have hpU₀ : (p : EuclFin(n)) ∈ U₀ := mem_nonZeroFunOpens hEp
  have hEU₀ (x : U₀) : compFun (restrictVectorField hU₀U E_sec) ⟨0, hn⟩ x ≠ 0 := by
    rw [compFun_restrictVectorField]; exact nonZeroFunOpens_apply_ne x
  have hE_at : IsSingleBlockAtlas E_sec :=
    (singleBlock_isPseudoeventualIdentity_iff_atlas U E_sec).1
      ((isSingleBlockWeakEventualIdentity_iff E_sec).1 hEw)
  by_cases h2 : 1 < n
  · obtain ⟨δ₀, hδ₀, hV₀_U₀⟩ := exists_cylOpens_subset h2 hpU₀
    set q₀ := projLo h2 (p : EuclFin(n)); set y₀ := projHi n (p : EuclFin(n))
    have hp_join : joinLoHi h2 (q₀, y₀) = (p : EuclFin(n)) := joinLoHi_proj h2 _
    have hstage : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < n),
        ∃ (W : Opens (EuclFin(2))) (_ : q₀ ∈ W) (r : ℝ) (_ : 0 < r)
          (hVU : cylOpens h2 W y₀ r ≤ U₀) (v : VF(n, cylOpens h2 W y₀ r)),
          compFun v ⟨0, hn⟩ = 0 ∧ (∀ x, compFun v ⟨1, h2⟩ x ≠ 0) ∧
            (∀ m : Fin n, k < m.1 → compFun v m = 0) ∧
            (∀ m l : Fin n, m.1 ≤ k → coordDeriv l (compFun v m) = singleBlockAtlasRHS v m l) ∧
            ∀ m : Fin n, m.1 ≤ k → compFun (sbBr(n, cylOpens h2 W y₀ r)
              (restrictVectorField (hVU.trans hU₀U) E_sec) v) m = 0 := by
      intro k hk_ge; induction k, hk_ge using Nat.le_induction with
      | base =>
        intro _
        obtain ⟨W₁, hq₀_W₁, hV₁_U₀, v₁, hv₁0, hv₁1, hv₁_hi, hv₁_at, hv₁_br⟩ :=
          exists_v2_base_stage hn h2 hU₀U p hE_at hEp hδ₀ hV₀_U₀ hp_join
        exact ⟨W₁, hq₀_W₁, δ₀, hδ₀, hV₁_U₀, v₁, hv₁0, hv₁1, hv₁_hi, hv₁_at, hv₁_br⟩
      | succ k hk_ge ih =>
        intro hk1
        obtain ⟨W, hq₀_W, r, hr, hVU, v, hv0, hv1_ne, hv_hi, hv_at, hv_br⟩ :=
          ih (Nat.lt_of_succ_lt hk1)
        exact exists_v2_succ_stage hn h2 hU₀U p hE_at hEp hp_join hk_ge hk1 hq₀_W hr hVU v
          hv0 hv1_ne hv_hi hv_at hv_br
    obtain ⟨W, hq₀_W, r, hr, hVU₀, v₂, hv₂0, hv₂1, -, hv₂_at, hv₂_br⟩ :=
      hstage (n - 1) (by omega) (by omega)
    let V := cylOpens h2 W y₀ r
    refine ⟨V, hVU₀.trans hU₀U, ⟨hq₀_W, Metric.mem_ball_self hr⟩, v₂,
      fun x ↦ by
        have h := hEU₀ (Opens.inclusion hVU₀ x)
        rw [compFun_restrictVectorField, restrictSmoothFun_apply] at h ⊢
        have hpt : Opens.inclusion hU₀U (Opens.inclusion hVU₀ x) =
            Opens.inclusion (hVU₀.trans hU₀U) x := Subtype.ext rfl
        rwa [← hpt],
      (isSingleBlockWeakEventualIdentity_iff v₂).2
        ((singleBlock_isPseudoeventualIdentity_iff_atlas V v₂).2
          ((isSingleBlockAtlas_iff v₂).2 fun m l ↦ hv₂_at m l (by omega))),
      hv₂0, fun _ x ↦ hv₂1 x, ?_⟩
    rw [coordSection_ext_iff]; intro m; rw [compFun_zero]; exact hv₂_br m (by omega)
  · refine ⟨U₀, hU₀U, hpU₀, 0, hEU₀, ?_, compFun_zero U₀ ⟨0, hn⟩,
      fun h2' ↦ absurd h2' h2, map_zero _⟩
    rw [show (0 : VF(n, U₀)) = (0 : ℝ) • singleBlockUnit n U₀ by rw [zero_smul]]
    exact (isSingleBlockWeakEventualIdentity_unit n U₀).const_smul 0

end CommutingSolver

end Papers.arxiv_2407_06368
