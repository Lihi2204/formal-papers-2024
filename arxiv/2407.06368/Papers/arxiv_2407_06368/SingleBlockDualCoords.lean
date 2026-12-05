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


public import PaperLib.Geometry.Manifold.CommutingFrame
public import Papers.arxiv_2407_06368.SingleBlockCommutingSolver
public import Papers.arxiv_2407_06368.SingleBlockDualRecurrence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Dual Flat-Shift Coordinates on a Single Jordan Block (Theorem 2.12)

Simultaneous straightening of the commuting dual Krylov frame `v_i = E_sec ∘ (E_sec⁻¹ ∘ v₂)^i` to
coordinate vector fields `v_i = ∂/∂w^i`, regularity and Euler-field structure of the dual
`F`-manifold `(V, *, E_sec)` (Theorem 2.12), and a `3`-dimensional non-Euler regular non-vacuity
witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.singleBlock_dual_coordinates_theorem`: Theorem 2.12 — given an
  eventual identity `E_sec` on `singleBlockFManifold n U` (`0 < n`) and any `p : U`, constructs an
  open neighborhood `V ≤ U` of `p`, a commuting weak-eventual identity `v₂`, a smooth chart
  `e ∈ IsManifold.maximalAtlas` (`e.source = Set.univ`) with coordinates `w^i` straightening
  `v_i = ∂/∂w^i`, and proves that the dual `F`-manifold `(FM_dual, E_dual)` is everywhere regular
  with multiplication `v_i * v_j = v_{i+j}`.
* `Papers.arxiv_2407_06368.singleBlock_theorem2_12_nonvacuous`: non-Euler regular `3`-dimensional
  intended-domain non-vacuity witness for Theorem 2.12.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 2.3 (lines 864–876):
  Theorem 2.12.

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


/-! ### 3. Dual Flat-Shift Coordinates and Intended-Domain Non-Vacuity (Theorem 2.12) -/

section DualCoordinatesTheorem

private theorem isWeak_restrict {n : ℕ} {V U : Opens (EuclFin(n))} (hVU : V ≤ U) {X : VF(n, U)}
    (hX : IsSingleBlockWeakEventualIdentity X) :
    IsSingleBlockWeakEventualIdentity (restrictVectorField hVU X) :=
  (isSingleBlockWeakEventualIdentity_iff _).2
    ((singleBlock_isPseudoeventualIdentity_iff_atlas V _).2
      (((singleBlock_isPseudoeventualIdentity_iff_atlas U X).1
        ((isSingleBlockWeakEventualIdentity_iff X).1 hX)).restrict hVU))

private theorem chart_shift_unit_open {n : ℕ} {V₀ : Opens (EuclFin(n))} {x₀ : V₀}
    {v₀ : Fin n → VF(n, V₀)} {e₀ : OpenPartialHomeomorph V₀ (EuclFin(n))}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (IEuclFin(n)) ∞ V₀) (hx₀ : x₀ ∈ e₀.source)
    (he₀0 : e₀ x₀ = 0)
    (hmfd₀ : ∀ y ∈ e₀.source, ∀ i : Fin n,
      mfderiv (IEuclFin(n)) (IEuclFin(n)) e₀ y (v₀ i y) = EuclideanSpace.basisFun (Fin n) ℝ i) :
    ∃ (V : Opens (EuclFin(n))) (hVV₀ : V ≤ V₀) (_ : (x₀ : EuclFin(n)) ∈ V)
      (e : OpenPartialHomeomorph V (EuclFin(n))) (w : Fin n → C^∞⟮IEuclFin(n), V; ℝ⟯),
      (∀ x : V, ∀ h2 : 1 < n, e x ⟨1, h2⟩ ≠ 0) ∧
        e ∈ IsManifold.maximalAtlas (IEuclFin(n)) ∞ V ∧ e.source = Set.univ ∧
        (∀ x : V, ∀ i : Fin n, w i x = e x i) ∧
        (∀ x : V, ∀ i : Fin n,
          mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (restrictVectorField hVV₀ (v₀ i) x) =
            EuclideanSpace.basisFun (Fin n) ℝ i) ∧
        (∀ i j : Fin n,
          (LieAlgebroid.tangent (IEuclFin(n)) V).anchorDeriv
            (restrictVectorField hVV₀ (v₀ i)) (w j) = if i = j then 1 else 0) := by
  let c₁ : EuclFin(n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ (1 : ℝ)
  let e₁ := e₀.transHomeomorph (Homeomorph.addRight c₁)
  have he₁_cd : ContMDiffOn (IEuclFin(n)) (IEuclFin(n)) ∞ e₁ e₁.source :=
    ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (n := ∞) he₀)
  have he₁_symm_cd : ContMDiffOn (IEuclFin(n)) (IEuclFin(n)) ∞ e₁.symm e₁.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) he₀).comp
      ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).contMDiffOn fun _ hz ↦ hz
  let S₀ : Set V₀ := {y ∈ e₁.source | ∀ h2 : 1 < n, e₁ y ⟨1, h2⟩ ≠ 0}
  have hS₀_open : IsOpen S₀ := by
    by_cases h2 : 1 < n
    · have hS₀_eq : S₀ = e₁.source ∩ (fun y : V₀ ↦ e₁ y ⟨1, h2⟩) ⁻¹' ({0} : Set ℝ)ᶜ := by
        ext y; simp [S₀, h2]
      rw [hS₀_eq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) ⟨1, h2⟩).continuous.comp_continuousOn
        e₁.continuousOn).isOpen_inter_preimage e₁.open_source isOpen_compl_singleton
    · rw [show S₀ = e₁.source by ext y; simp [S₀, h2]]; exact e₁.open_source
  have hx₀_S₀ : x₀ ∈ S₀ := by
    refine ⟨hx₀, fun h2 ↦ ?_⟩
    change (e₀ x₀ + c₁) ⟨1, h2⟩ ≠ 0; rw [he₀0, zero_add]; exact one_ne_zero
  let V : Opens (EuclFin(n)) :=
    ⟨(Subtype.val : V₀ → EuclFin(n)) '' S₀, V₀.isOpen.isOpenMap_subtype_val S₀ hS₀_open⟩
  have hVV₀ : V ≤ V₀ := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hx₀V : (x₀ : EuclFin(n)) ∈ V := ⟨x₀, hx₀_S₀, rfl⟩
  let ι := Opens.inclusion hVV₀
  have hι_S₀ (x : V) : ι x ∈ S₀ := by
    obtain ⟨y, hyS, hy_eq⟩ := x.2; rwa [show ι x = y from Subtype.ext hy_eq.symm]
  let T : Set (EuclFin(n)) := e₁.target ∩ e₁.symm ⁻¹' S₀
  have hT_open : IsOpen T := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hS₀_open
  let e_inv : EuclFin(n) → V := fun z ↦
    by classical exact if hz : z ∈ T then ⟨(e₁.symm z : EuclFin(n)), ⟨e₁.symm z, hz.2, rfl⟩⟩
      else ⟨(x₀ : EuclFin(n)), hx₀V⟩
  have he_cd : ContMDiffOn (IEuclFin(n)) (IEuclFin(n)) ∞ (fun x : V ↦ e₁ (ι x)) Set.univ :=
    he₁_cd.comp (contMDiff_inclusion (n := ∞) hVV₀).contMDiffOn fun x _ ↦ (hι_S₀ x).1
  have he_inv_cd : ContMDiffOn (IEuclFin(n)) (IEuclFin(n)) ∞ e_inv T :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff V e_inv T).1 <| fun z₀ hz₀ ↦ by
      have hev : Subtype.val ∘ e_inv =ᶠ[𝓝 z₀] (Subtype.val : V₀ → EuclFin(n)) ∘ e₁.symm := by
        filter_upwards [hT_open.mem_nhds hz₀] with z hz; dsimp [e_inv]; rw [dite_eq_left hz]
      exact (hev.contMDiffAt_iff.2 (contMDiff_subtype_val.contMDiffAt.comp z₀
        (he₁_symm_cd.contMDiffAt (e₁.open_target.mem_nhds hz₀.1)))).contMDiffWithinAt
  have hm_T (x : V) : e₁ (ι x) ∈ T :=
    ⟨e₁.map_source (hι_S₀ x).1,
      show e₁.symm (e₁ (ι x)) ∈ S₀ by rw [e₁.left_inv (hι_S₀ x).1]; exact hι_S₀ x⟩
  let e : OpenPartialHomeomorph V (EuclFin(n)) :=
    { toFun := fun x ↦ e₁ (ι x), invFun := e_inv, source := Set.univ, target := T,
      map_source' := fun x _ ↦ hm_T x, map_target' := fun _ _ ↦ Set.mem_univ _,
      left_inv' := fun x _ ↦ by
        dsimp [e_inv]; rw [dite_eq_left (hm_T x)]
        exact Subtype.ext (congrArg (Subtype.val : V₀ → EuclFin(n)) (e₁.left_inv (hι_S₀ x).1)),
      right_inv' := fun z hz ↦ by
        dsimp [e_inv]; rw [dite_eq_left hz]
        have hι_symm : ι ⟨(e₁.symm z : EuclFin(n)), ⟨e₁.symm z, hz.2, rfl⟩⟩ = e₁.symm z :=
          Subtype.ext rfl
        rw [hι_symm]; exact e₁.right_inv hz.1,
      open_source := isOpen_univ, open_target := hT_open,
      continuousOn_toFun := he_cd.continuousOn, continuousOn_invFun := he_inv_cd.continuousOn }
  have he_mem : e ∈ IsManifold.maximalAtlas (IEuclFin(n)) ∞ V :=
    e.mem_maximalAtlas_of_contMDiffOn he_cd he_inv_cd
  have he_smooth : ContMDiff (IEuclFin(n)) (IEuclFin(n)) ∞ e := contMDiffOn_univ.1 he_cd
  let w (i : Fin n) : C^∞⟮IEuclFin(n), V; ℝ⟯ :=
    ⟨fun x ↦ e x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp he_smooth⟩
  have hmfd (x : V) (i : Fin n) :
      mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (restrictVectorField hVV₀ (v₀ i) x) =
        EuclideanSpace.basisFun (Fin n) ℝ i := by
    have he_eq : (e : V → EuclFin(n)) = (fun z ↦ z + c₁) ∘ e₀ ∘ ι := rfl
    have he₀_md : MDifferentiableAt (IEuclFin(n)) (IEuclFin(n)) e₀ (ι x) :=
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) he₀).contMDiffAt
        (e₀.open_source.mem_nhds (hι_S₀ x).1)).mdifferentiableAt (by simp)
    have hadd_md : MDifferentiableAt (IEuclFin(n)) (IEuclFin(n)) (fun z ↦ z + c₁) (e₀ (ι x)) :=
      ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).contMDiffAt.mdifferentiableAt
        (by simp)
    rw [he_eq, mfderiv_comp_apply x hadd_md (he₀_md.comp x
      ((contMDiff_inclusion (n := ∞) hVV₀).mdifferentiableAt (by simp))),
      mfderiv_comp_apply x he₀_md ((contMDiff_inclusion (n := ∞) hVV₀).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_inclusion_apply]
    have hv_pt : (restrictVectorField hVV₀ (v₀ i) x : TangentSpace (IEuclFin(n)) (ι x)) =
        v₀ i (ι x) := restrictVectorField_apply hVV₀ (v₀ i) x
    rw [hv_pt, hmfd₀ (ι x) (hι_S₀ x).1 i]
    have hfd : fderiv ℝ (fun z : EuclFin(n) ↦ z + c₁) (e₀ (ι x)) =
        ContinuousLinearMap.id ℝ (EuclFin(n)) :=
      ((hasFDerivAt_id (e₀ (ι x))).add_const c₁).fderiv
    have hadd_fd (u : EuclFin(n)) :
        (show EuclFin(n) from mfderiv (IEuclFin(n)) (IEuclFin(n)) (fun z : EuclFin(n) ↦ z + c₁)
          (e₀ (ι x)) u) = u := by
      rw [mfderiv_eq_fderiv, hfd]; rfl
    exact hadd_fd (EuclideanSpace.basisFun (Fin n) ℝ i)
  refine ⟨V, hVV₀, hx₀V, e, w, fun x h2 ↦ (hι_S₀ x).2 h2, he_mem, rfl, fun _ _ ↦ rfl, hmfd, ?_⟩
  intro i j; ext x
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply]
  have hw_fn : (w j : V → ℝ) = EuclideanSpace.proj (𝕜 := ℝ) j ∘ e := rfl
  rw [hw_fn, mvfderiv_comp_apply x (((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff
    (n := ∞)).mdifferentiableAt (by simp)) (he_smooth.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv, hmfd]
  change (EuclideanSpace.basisFun (Fin n) ℝ i) j = _
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  split_ifs <;> first | rfl | exact absurd ‹_› (Ne.symm ‹_›)

private theorem dualFManifold_isEulerField {n : ℕ} (hn : 0 < n) {V : Opens (EuclFin(n))}
    {FM_dual : FManifold (IEuclFin(n)) V} {E_V v₂ : VF(n, V)}
    (hEV : ∀ x : V, compFun E_V ⟨0, hn⟩ x ≠ 0)
    (hEVw : IsSingleBlockWeakEventualIdentity E_V) (hv₂w : IsSingleBlockWeakEventualIdentity v₂)
    (hcomm : sbBr(n, V) E_V v₂ = 0)
    (hmul_v : ∀ i j : Fin n, FM_dual.mul (singleBlockDualFrame hn hEV v₂ i)
        (singleBlockDualFrame hn hEV v₂ j) =
      if h : i.1 + j.1 < n then singleBlockDualFrame hn hEV v₂ ⟨i.1 + j.1, h⟩ else 0)
    {e : OpenPartialHomeomorph V (EuclFin(n))}
    (he_smooth : ContMDiff (IEuclFin(n)) (IEuclFin(n)) ∞ e)
    (he_inv_md : ∀ x : V, MDifferentiableAt (IEuclFin(n)) (IEuclFin(n)) e.symm (e x))
    (he_left : ∀ x : V, e.symm (e x) = x) (w : Fin n → C^∞⟮IEuclFin(n), V; ℝ⟯)
    (hw_eq : ∀ x : V, ∀ i : Fin n, w i x = e x i)
    (hmfd : ∀ x : V, ∀ i : Fin n,
      mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (singleBlockDualFrame hn hEV v₂ i x) =
        EuclideanSpace.basisFun (Fin n) ℝ i)
    (had_v : ∀ i j : Fin n,
      (LieAlgebroid.tangent (IEuclFin(n)) V).anchorDeriv (singleBlockDualFrame hn hEV v₂ i) (w j) =
        if i = j then 1 else 0) :
    FM_dual.IsEulerField (∑ k : Fin n, w k • singleBlockDualFrame hn hEV v₂ k) := by
  let v := singleBlockDualFrame hn hEV v₂
  let E_dual : VF(n, V) := ∑ k : Fin n, w k • v k
  let L := LieAlgebroid.tangent (IEuclFin(n)) V
  rw [isEulerField_iff, FAlgebroid.isEulerSection_iff]; intro X Y
  have hbr_t (A B : VF(n, V)) : FM_dual.tangentFAlgebroid.bracket A B = L.bracket A B :=
    congrArg (fun L' ↦ L'.bracket A B) FM_dual.tangentFAlgebroid_toLieAlgebroid
  have hmul_t (A B : VF(n, V)) : FM_dual.tangentFAlgebroid.mul A B = FM_dual.mul A B :=
    congrArg (fun C ↦ C.mul A B) FM_dual.tangentFAlgebroid_toCommAssocAlgebroid
  let P (A B : VF(n, V)) : VF(n, V) :=
    L.bracket E_dual (FM_dual.mul A B) - FM_dual.mul (L.bracket E_dual A) B -
      FM_dual.mul A (L.bracket E_dual B)
  have hhm_eq : FM_dual.tangentFAlgebroid.hertlingManinTensor E_dual X Y = P X Y :=
    (FM_dual.tangentFAlgebroid.hertlingManinTensor_def E_dual X Y).trans <|
      congrArg₂ (· - ·)
        (congrArg₂ (· - ·)
          ((congrArg (FM_dual.tangentFAlgebroid.bracket E_dual) (hmul_t X Y)).trans
            (hbr_t E_dual (FM_dual.mul X Y)))
          ((congrArg (fun Z ↦ FM_dual.tangentFAlgebroid.mul Z Y) (hbr_t E_dual X)).trans
            (hmul_t (L.bracket E_dual X) Y)))
        ((congrArg (FM_dual.tangentFAlgebroid.mul X) (hbr_t E_dual Y)).trans
          (hmul_t X (L.bracket E_dual Y)))
  refine hhm_eq.trans ((?hmain : P X Y = FM_dual.mul X Y).trans (hmul_t X Y).symm)
  have hsec_sum (s : Finset (Fin n)) (F_s : Fin n → VF(n, V)) (x : V) :
      (∑ j ∈ s, F_s j) x = ∑ j ∈ s, F_s j x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hX_exp (Z : VF(n, V)) : Z = ∑ j : Fin n, L.anchorDeriv Z (w j) • v j := by
    refine ContMDiffSection.ext fun x ↦ ?_
    have hinj : Function.Injective (mfderiv (IEuclFin(n)) (IEuclFin(n)) e x) := fun a b hab ↦ by
      have hl : e.symm ∘ e = id := funext he_left
      have hcomp := mfderiv_comp x (he_inv_md x) (he_smooth.mdifferentiableAt (by simp))
      rw [hl, mfderiv_id] at hcomp
      exact (DFunLike.congr_fun hcomp a).trans
        ((congrArg (mfderiv _ _ e.symm (e x)) hab).trans (DFunLike.congr_fun hcomp b).symm)
    apply hinj
    rw [hsec_sum, map_sum]
    let u : EuclFin(n) := mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (Z x)
    change u = _
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContMDiffSection.smul_apply, map_smul, hmfd, EuclideanSpace.basisFun_repr]; congr 1
    rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply]
    have hw_fn : (w j : V → ℝ) = EuclideanSpace.proj (𝕜 := ℝ) j ∘ e := funext fun y ↦ hw_eq y j
    rw [hw_fn, mvfderiv_comp_apply x (((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff
      (n := ∞)).mdifferentiableAt (by simp)) (he_smooth.mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv]; rfl
  have hbr_v (k : Fin n) : L.bracket E_dual (v k) = -v k := by
    have h1 : L.bracket E_dual (v k) = -L.bracket (v k) E_dual := L.bracket_swap E_dual (v k)
    have h2 : L.bracket (v k) E_dual = ∑ m : Fin n, L.bracket (v k) (w m • v m) :=
      map_sum (L.bracket (v k)) (fun m ↦ w m • v m) Finset.univ
    have hterm (m : Fin n) : L.bracket (v k) (w m • v m) =
        (if k = m then (1 : C^∞⟮IEuclFin(n), V; ℝ⟯) else 0) • v m :=
      (L.bracket_smul_right (v k) (v m) (w m)).trans <|
        (congrArg (· + L.anchorDeriv (v k) (w m) • v m)
          ((congrArg (w m • ·)
            (singleBlockDualFrame_commute hn hEV hEVw hv₂w hcomm k m).1).trans
            (smul_zero (w m)))).trans <|
          (zero_add _).trans (congrArg (· • v m) (had_v k m))
    have h3 : (∑ m : Fin n, L.bracket (v k) (w m • v m)) = v k :=
      (Finset.sum_eq_single k
        (fun m _ hmk ↦ (hterm m).trans <|
          (congrArg (· • v m) (ite_eq_right hmk.symm)).trans (zero_smul _ (v m)))
        (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans <|
        (hterm k).trans <| (congrArg (· • v k) (ite_eq_left rfl)).trans (one_smul _ (v k))
    exact h1.trans (congrArg Neg.neg (h2.trans h3))
  have hP_vv (j k : Fin n) : P (v j) (v k) = FM_dual.mul (v j) (v k) := by
    have hbm : L.bracket E_dual (FM_dual.mul (v j) (v k)) = -FM_dual.mul (v j) (v k) := by
      rw [hmul_v]; split_ifs with h
      · exact hbr_v ⟨j.1 + k.1, h⟩
      · exact (L.bracket E_dual).map_zero.trans neg_zero.symm
    have hml : FM_dual.mul (L.bracket E_dual (v j)) (v k) = -FM_dual.mul (v j) (v k) :=
      (congrArg (fun Z ↦ FM_dual.mul Z (v k)) (hbr_v j)).trans <|
        (congrArg (· (v k)) (FM_dual.mul.map_neg (v j))).trans
          (LinearMap.neg_apply (FM_dual.mul (v j)) (v k))
    have hmr : FM_dual.mul (v j) (L.bracket E_dual (v k)) = -FM_dual.mul (v j) (v k) :=
      (congrArg (FM_dual.mul (v j)) (hbr_v k)).trans ((FM_dual.mul (v j)).map_neg (v k))
    have hstep : P (v j) (v k) =
        -FM_dual.mul (v j) (v k) - -FM_dual.mul (v j) (v k) - -FM_dual.mul (v j) (v k) :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) hbm hml) hmr
    exact hstep.trans <| coordSection_ext_iff.2 fun i ↦ by
      ext x; simp only [compFun_sub, compFun_neg, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
        Pi.sub_apply, Pi.neg_apply]; ring
  have hP_smul_l (f : C^∞⟮IEuclFin(n), V; ℝ⟯) (A B : VF(n, V)) : P (f • A) B = f • P A B := by
    have ht1 : L.bracket E_dual (FM_dual.mul (f • A) B) =
        f • L.bracket E_dual (FM_dual.mul A B) + L.anchorDeriv E_dual f • FM_dual.mul A B :=
      (congrArg (L.bracket E_dual) (FM_dual.toCommAssocAlgebroid.mul_smul_left f A B)).trans
        (L.bracket_smul_right E_dual (FM_dual.mul A B) f)
    have ht2 : FM_dual.mul (L.bracket E_dual (f • A)) B =
        f • FM_dual.mul (L.bracket E_dual A) B + L.anchorDeriv E_dual f • FM_dual.mul A B :=
      (congrArg (fun Z ↦ FM_dual.mul Z B) (L.bracket_smul_right E_dual A f)).trans <|
        (congrArg (· B) (FM_dual.mul.map_add _ _)).trans <|
          (LinearMap.add_apply _ _ B).trans <| congrArg₂ (· + ·)
            (FM_dual.toCommAssocAlgebroid.mul_smul_left f (L.bracket E_dual A) B)
            (FM_dual.toCommAssocAlgebroid.mul_smul_left (L.anchorDeriv E_dual f) A B)
    have ht3 : FM_dual.mul (f • A) (L.bracket E_dual B) =
        f • FM_dual.mul A (L.bracket E_dual B) :=
      FM_dual.toCommAssocAlgebroid.mul_smul_left f A (L.bracket E_dual B)
    have hstep : P (f • A) B =
        (f • L.bracket E_dual (FM_dual.mul A B) + L.anchorDeriv E_dual f • FM_dual.mul A B) -
          (f • FM_dual.mul (L.bracket E_dual A) B + L.anchorDeriv E_dual f • FM_dual.mul A B) -
          f • FM_dual.mul A (L.bracket E_dual B) :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) ht1 ht2) ht3
    exact hstep.trans <| coordSection_ext_iff.2 fun i ↦ by
      ext x; dsimp only [P]
      simp only [compFun_sub, compFun_add, compFun_smul, ContMDiffMap.coe_sub,
        ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      ring
  have hP_comm (A B : VF(n, V)) : P A B = P B A := by
    have hstep : P A B =
        L.bracket E_dual (FM_dual.mul B A) - FM_dual.mul B (L.bracket E_dual A) -
          FM_dual.mul (L.bracket E_dual B) A :=
      congrArg₂ (· - ·)
        (congrArg₂ (· - ·) (congrArg (L.bracket E_dual) (FM_dual.mul_comm A B))
          (FM_dual.mul_comm (L.bracket E_dual A) B))
        (FM_dual.mul_comm A (L.bracket E_dual B))
    exact hstep.trans <| coordSection_ext_iff.2 fun i ↦ by
      ext x; dsimp only [P]; simp only [compFun_sub, ContMDiffMap.coe_sub, Pi.sub_apply]; ring
  have hP_smul_r (f : C^∞⟮IEuclFin(n), V; ℝ⟯) (A B : VF(n, V)) : P A (f • B) = f • P A B :=
    (hP_comm A (f • B)).trans ((hP_smul_l f B A).trans (congrArg (f • ·) (hP_comm B A)))
  have hP_add_l (A₁ A₂ B : VF(n, V)) : P (A₁ + A₂) B = P A₁ B + P A₂ B := by
    have ht1 : L.bracket E_dual (FM_dual.mul (A₁ + A₂) B) =
        L.bracket E_dual (FM_dual.mul A₁ B) + L.bracket E_dual (FM_dual.mul A₂ B) :=
      (congrArg (L.bracket E_dual)
        ((congrArg (· B) (FM_dual.mul.map_add A₁ A₂)).trans
          (LinearMap.add_apply (FM_dual.mul A₁) (FM_dual.mul A₂) B))).trans
        ((L.bracket E_dual).map_add _ _)
    have ht2 : FM_dual.mul (L.bracket E_dual (A₁ + A₂)) B =
        FM_dual.mul (L.bracket E_dual A₁) B + FM_dual.mul (L.bracket E_dual A₂) B :=
      (congrArg (fun Z ↦ FM_dual.mul Z B) ((L.bracket E_dual).map_add A₁ A₂)).trans
        ((congrArg (· B) (FM_dual.mul.map_add _ _)).trans (LinearMap.add_apply _ _ B))
    have ht3 : FM_dual.mul (A₁ + A₂) (L.bracket E_dual B) =
        FM_dual.mul A₁ (L.bracket E_dual B) + FM_dual.mul A₂ (L.bracket E_dual B) :=
      (congrArg (· (L.bracket E_dual B)) (FM_dual.mul.map_add A₁ A₂)).trans
        (LinearMap.add_apply _ _ _)
    have hstep : P (A₁ + A₂) B =
        (L.bracket E_dual (FM_dual.mul A₁ B) + L.bracket E_dual (FM_dual.mul A₂ B)) -
          (FM_dual.mul (L.bracket E_dual A₁) B + FM_dual.mul (L.bracket E_dual A₂) B) -
          (FM_dual.mul A₁ (L.bracket E_dual B) + FM_dual.mul A₂ (L.bracket E_dual B)) :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) ht1 ht2) ht3
    exact hstep.trans <| coordSection_ext_iff.2 fun i ↦ by
      ext x; dsimp only [P]; simp only [compFun_sub, compFun_add, ContMDiffMap.coe_sub,
        ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply]; ring
  have hP_add_r (A B₁ B₂ : VF(n, V)) : P A (B₁ + B₂) = P A B₁ + P A B₂ :=
    (hP_comm A (B₁ + B₂)).trans ((hP_add_l B₁ B₂ A).trans
      (congrArg₂ (· + ·) (hP_comm B₁ A) (hP_comm B₂ A)))
  have hmul_zero_l (B : VF(n, V)) : FM_dual.mul 0 B = 0 :=
    (congrArg (· B) FM_dual.mul.map_zero).trans (LinearMap.zero_apply B)
  have hP_zero_l (B : VF(n, V)) : P 0 B = 0 := by
    have ht1 : L.bracket E_dual (FM_dual.mul 0 B) = 0 :=
      (congrArg (L.bracket E_dual) (hmul_zero_l B)).trans (L.bracket E_dual).map_zero
    have ht2 : FM_dual.mul (L.bracket E_dual 0) B = 0 :=
      (congrArg (fun Z ↦ FM_dual.mul Z B) (L.bracket E_dual).map_zero).trans (hmul_zero_l B)
    have ht3 : FM_dual.mul 0 (L.bracket E_dual B) = 0 := hmul_zero_l (L.bracket E_dual B)
    exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) ht1 ht2) ht3).trans
      ((congrArg (· - 0) (sub_self (0 : VF(n, V)))).trans (sub_self (0 : VF(n, V))))
  have hP_zero_r (A : VF(n, V)) : P A 0 = 0 := (hP_comm A 0).trans (hP_zero_l A)
  let gY (k : Fin n) : VF(n, V) := L.anchorDeriv Y (w k) • v k
  let gX (j : Fin n) : VF(n, V) := L.anchorDeriv X (w j) • v j
  have hmul_smul_r (f : C^∞⟮IEuclFin(n), V; ℝ⟯) (A B : VF(n, V)) :
      FM_dual.mul A (f • B) = f • FM_dual.mul A B :=
    (FM_dual.mul_comm A (f • B)).trans
      ((FM_dual.toCommAssocAlgebroid.mul_smul_left f B A).trans
        (congrArg (f • ·) (FM_dual.mul_comm B A)))
  have hr (j : Fin n) (s : Finset (Fin n)) :
      P (v j) (∑ k ∈ s, gY k) = FM_dual.mul (v j) (∑ k ∈ s, gY k) := by
    induction s using Finset.induction_on with
    | empty =>
      exact (congrArg (P (v j)) Finset.sum_empty).trans
        ((hP_zero_r (v j)).trans ((FM_dual.mul (v j)).map_zero.symm.trans
          (congrArg (FM_dual.mul (v j)) Finset.sum_empty.symm)))
    | insert k s hk ih =>
      exact (congrArg (P (v j)) (Finset.sum_insert (f := gY) hk)).trans <|
        (hP_add_r (v j) (gY k) (∑ m ∈ s, gY m)).trans <|
          (congrArg₂ (· + ·)
            ((hP_smul_r (L.anchorDeriv Y (w k)) (v j) (v k)).trans <|
              (congrArg (L.anchorDeriv Y (w k) • ·) (hP_vv j k)).trans
                (hmul_smul_r (L.anchorDeriv Y (w k)) (v j) (v k)).symm)
            ih).trans <|
            ((FM_dual.mul (v j)).map_add (gY k) (∑ m ∈ s, gY m)).symm.trans
              (congrArg (FM_dual.mul (v j)) (Finset.sum_insert (f := gY) hk).symm)
  let Y' : VF(n, V) := ∑ k : Fin n, gY k
  have hl_sum (u : Finset (Fin n)) :
      P (∑ j ∈ u, gX j) Y' = FM_dual.mul (∑ j ∈ u, gX j) Y' := by
    induction u using Finset.induction_on with
    | empty =>
      exact (congrArg (fun Z ↦ P Z Y') Finset.sum_empty).trans
        ((hP_zero_l Y').trans ((hmul_zero_l Y').symm.trans
          (congrArg (fun Z ↦ FM_dual.mul Z Y') Finset.sum_empty.symm)))
    | insert j u hj ih =>
      exact (congrArg (fun Z ↦ P Z Y') (Finset.sum_insert (f := gX) hj)).trans <|
        (hP_add_l (gX j) (∑ m ∈ u, gX m) Y').trans <|
          (congrArg₂ (· + ·)
            ((hP_smul_l (L.anchorDeriv X (w j)) (v j) Y').trans <|
              (congrArg (L.anchorDeriv X (w j) • ·) (hr j Finset.univ)).trans
                (FM_dual.toCommAssocAlgebroid.mul_smul_left (L.anchorDeriv X (w j)) (v j) Y').symm)
            ih).trans <|
            ((congrArg (· Y') (FM_dual.mul.map_add (gX j) (∑ m ∈ u, gX m))).trans
              (LinearMap.add_apply _ _ Y')).symm.trans
              (congrArg (fun Z ↦ FM_dual.mul Z Y') (Finset.sum_insert (f := gX) hj).symm)
  exact (congrArg₂ P (hX_exp X) (hX_exp Y)).trans <|
    (hl_sum Finset.univ).trans
      (congrArg₂ (fun A B ↦ FM_dual.mul A B) (hX_exp X).symm (hX_exp Y).symm)

private theorem dualFManifold_isRegular {n : ℕ} (hn : 0 < n) {V : Opens (EuclFin(n))}
    {FM_dual : FManifold (IEuclFin(n)) V} {E_V v₂ : VF(n, V)}
    (hEV : ∀ x : V, compFun E_V ⟨0, hn⟩ x ≠ 0)
    (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0) (hv₂1 : ∀ h2 : 1 < n, ∀ x : V, compFun v₂ ⟨1, h2⟩ x ≠ 0)
    (hId_dual : FM_dual.IsIdentitySection E_V)
    (hmul_v : ∀ i j : Fin n, FM_dual.mul (singleBlockDualFrame hn hEV v₂ i)
        (singleBlockDualFrame hn hEV v₂ j) =
      if h : i.1 + j.1 < n then singleBlockDualFrame hn hEV v₂ ⟨i.1 + j.1, h⟩ else 0)
    {e : OpenPartialHomeomorph V (EuclFin(n))} (he1 : ∀ x : V, ∀ h2 : 1 < n, e x ⟨1, h2⟩ ≠ 0)
    (w : Fin n → C^∞⟮IEuclFin(n), V; ℝ⟯) (hw_eq : ∀ x : V, ∀ i : Fin n, w i x = e x i) :
    FM_dual.IsRegular (∑ k : Fin n, w k • singleBlockDualFrame hn hEV v₂ k) := by
  let v := singleBlockDualFrame hn hEV v₂
  let E_dual : VF(n, V) := ∑ k : Fin n, w k • v k
  rw [FManifold.isRegular_iff]; intro x
  rw [FM_dual.isRegularAt_iff_isCyclicVector hId_dual]
  have hα0 := compFun_singleBlockInv_mul_zero hn hEV hv₂0
  have hα1 (h2 : 1 < n) :
      compFun ((singleBlockFManifold n V).mul (singleBlockInv hn hEV) v₂) ⟨1, h2⟩ x ≠ 0 := by
    rw [compFun_singleBlockInv_mul_one hn h2 hEV hv₂0, ContMDiffMap.coe_mul, Pi.mul_apply,
      compFun_singleBlockInv_zero hn hEV x]; exact mul_ne_zero (inv_ne_zero (hEV x)) (hv₂1 h2 x)
  let B := singleBlockKrylovBasis hn hEV hα0 x hα1
  have hB_v (i : Fin n) : B i = v i x := by
    rw [singleBlockKrylovBasis_apply]; dsimp [v]; rw [singleBlockDualFrame_def]
  let eqv : TangentSpace (IEuclFin(n)) x ≃ₗ[ℝ] EuclFin(n) :=
    B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have heqv_v (i : Fin n) : eqv (v i x) = EuclideanSpace.basisFun (Fin n) ℝ i := by
    rw [← hB_v]; ext j
    change B.equivFun (B i) j = (EuclideanSpace.basisFun (Fin n) ℝ i) j
    rw [Module.Basis.equivFun_self, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> first | rfl | exact absurd ‹_› (Ne.symm ‹_›)
  have hsec_sum (s : Finset (Fin n)) (F_s : Fin n → VF(n, V)) :
      (∑ j ∈ s, F_s j) x = ∑ j ∈ s, F_s j x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hpi_sum (s : Finset (Fin n)) (u_s : Fin n → EuclFin(n)) (i : Fin n) :
      (∑ j ∈ s, u_s j) i = ∑ j ∈ s, u_s j i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hconj : eqv.conj (FM_dual.bundleMul x (E_dual x)).toLinearMap =
      singleBlockShiftOp n (e x) := by
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext; intro k
    have hbk : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis k = eqv (v k x) := (heqv_v k).symm
    rw [hbk]; simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, eqv.symm_apply_apply]
    change eqv (FM_dual.bundleMul x (E_dual x) (v k x)) = _
    rw [FM_dual.bundleMul_apply E_dual (v k) x]
    have hmul_sum : FM_dual.mul E_dual (v k) = ∑ j : Fin n, w j • FM_dual.mul (v j) (v k) := by
      dsimp [E_dual]; rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ FM_dual.toCommAssocAlgebroid.mul_smul_left _ _ _
    have hmul_pt : FM_dual.mul E_dual (v k) x =
        ∑ j : Fin n, w j x • FM_dual.mul (v j) (v k) x := by
      rw [hmul_sum, hsec_sum]; simp [ContMDiffSection.smul_apply]
    rw [hmul_pt, map_sum]; ext i
    rw [hpi_sum, ← hbk, OrthonormalBasis.coe_toBasis, singleBlockShiftOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, hmul_v j k, Finset.sum_eq_single k]
    · simp only [EuclideanSpace.basisFun_apply, PiLp.single_eq_same, mul_one]
      split_ifs with hlt heq heq'
      · rw [heqv_v ⟨j.1 + k.1, hlt⟩, show (⟨j.1 + k.1, hlt⟩ : Fin n) = i from Fin.ext heq,
          EuclideanSpace.basisFun_apply, PiLp.single_eq_same, mul_one, hw_eq]
      · rw [heqv_v ⟨j.1 + k.1, hlt⟩, EuclideanSpace.basisFun_apply,
          PiLp.single_eq_of_ne (p := 2) (fun h ↦ heq (congrArg Fin.val h).symm), mul_zero]
      · exact absurd (heq' ▸ i.2) hlt
      · change w j x * (eqv 0) i = 0; rw [map_zero, PiLp.zero_apply, mul_zero]
    · intro k' _ hk'; simp [EuclideanSpace.basisFun_apply, hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← eqv.isCyclicVector_conj_iff, hconj]
  have he₀_vec : ∀ i : Fin n, eqv (E_V x) i = if i.1 = 0 then 1 else 0 := fun i ↦ by
    rw [← singleBlockDualFrame_zero hn hEV v₂, heqv_v ⟨0, hn⟩, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]; split_ifs <;> first | rfl | (exfalso; simp_all [Fin.ext_iff])
  have hann := singleBlockShiftOp_krylovAnnihilator hn (e x) (eqv (E_V x)) he₀_vec (he1 x)
  have hfin : Module.finrank ℝ ((singleBlockShiftOp n (e x)).krylovSubmodule (eqv (E_V x))) =
      Module.finrank ℝ (EuclFin(n)) := by
    rw [← ((singleBlockShiftOp n (e x)).krylovQuotientEquiv (eqv (E_V x))).finrank_eq,
      ((Submodule.quotEquivOfEq _ _ hann).restrictScalars ℝ).finrank_eq,
      _root_.finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one, finrank_euclideanSpace_fin]
  exact (Module.End.isCyclicVector_def _ _).2 (Submodule.eq_top_of_finrank_eq hfin)

/-- Given an eventual identity `E_sec` on `singleBlockFManifold n U` (`0 < n`) and any point
`p : U`, constructs an open neighborhood `V ≤ U` of `p`, a commuting weak-eventual identity `v₂`
on `V` (`v₂^0 = 0`, `v₂^1 ≠ 0`), a smooth chart `e ∈ IsManifold.maximalAtlas (IEuclFin(n)) ∞ V`
(`e.source = Set.univ`), and smooth coordinates `w : Fin n → C^∞⟮IEuclFin(n), V; ℝ⟯`
(`w i x = e x i`) straightening the dual Krylov frame `v_i` to `∂/∂w^i`
(`mfderiv e x (v i x) = basisFun i`, `anchorDeriv (v i) (w j) = δ_{ij}`) on the regular dual
`F`-manifold `(FM_dual, E_dual)` with `v_i * v_j = v_{i+j}`. -/
theorem singleBlock_dual_coordinates_theorem {n : ℕ} (hn : 0 < n) {U : Opens (EuclFin(n))}
    (p : U) {E_sec : VF(n, U)}
    (hEv : (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) E_sec) :
    ∃ (V : Opens (EuclFin(n))) (hVU : V ≤ U) (_ : (p : EuclFin(n)) ∈ V) (v₂ : VF(n, V))
      (hEV : ∀ x : V, compFun (restrictVectorField hVU E_sec) ⟨0, hn⟩ x ≠ 0)
      (hEV_ps : (singleBlockFManifold n V).IsPseudoeventualIdentity (singleBlockUnit n V)
        (restrictVectorField hVU E_sec))
      (e : OpenPartialHomeomorph V (EuclFin(n))) (w : Fin n → C^∞⟮IEuclFin(n), V; ℝ⟯),
      let E_V := restrictVectorField hVU E_sec
      let v := singleBlockDualFrame hn hEV v₂
      let FM_dual := (singleBlockFManifold n V).dualFManifold
        (singleBlockUnit_isIdentitySection n V) hEV_ps (singleBlockInv_mul hn hEV)
      let E_dual : VF(n, V) := ∑ k : Fin n, w k • v k
      IsSingleBlockWeakEventualIdentity v₂ ∧ compFun v₂ ⟨0, hn⟩ = 0 ∧
        (∀ h2 : 1 < n, ∀ x : V, compFun v₂ ⟨1, h2⟩ x ≠ 0) ∧ sbBr(n, V) E_V v₂ = 0 ∧
        v ⟨0, hn⟩ = E_V ∧ (∀ h2 : 1 < n, v ⟨1, h2⟩ = v₂) ∧
        (∀ i j : Fin n, sbBr(n, V) (v i) (v j) = 0 ∧
          VectorField.mlieBracket (IEuclFin(n)) (v i) (v j) = 0) ∧
        FM_dual.IsIdentitySection E_V ∧
        (∀ i j : Fin n, FM_dual.mul (v i) (v j) =
          if h : i.1 + j.1 < n then v ⟨i.1 + j.1, h⟩ else 0) ∧
        e ∈ IsManifold.maximalAtlas (IEuclFin(n)) ∞ V ∧ e.source = Set.univ ∧
        (∀ x : V, ∀ i : Fin n, w i x = e x i) ∧
        (∀ x : V, ∀ i : Fin n,
          mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (v i x) =
            EuclideanSpace.basisFun (Fin n) ℝ i) ∧
        (∀ i j : Fin n, (LieAlgebroid.tangent (IEuclFin(n)) V).anchorDeriv (v i) (w j) =
          if i = j then 1 else 0) ∧
        FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual ∧
        FM_dual.IsGenericallyRegular E_dual := by
  obtain ⟨hEw, hE_ne⟩ := (isEventualIdentity_iff_weak_and_inv hn E_sec).1 hEv
  obtain ⟨V₀, hV₀U, hpV₀, v₂₀, hEV₀, hv₂₀w, hv₂₀0, hv₂₀1, hcomm₀⟩ :=
    exists_local_commuting_weakEventual_v2 hn p hEw (hE_ne p)
  have hEV₀w := isWeak_restrict hV₀U hEw
  let v₀ := singleBlockDualFrame hn hEV₀ v₂₀
  let x₀ : V₀ := ⟨(p : EuclFin(n)), hpV₀⟩
  obtain ⟨e₀, he₀, hx₀, he₀0, hmfd₀, -⟩ :=
    Manifold.exists_smooth_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero
      (I := IEuclFin(n)) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((singleBlockDualFrame_linearIndependent_iff hn hEV₀ hv₂₀0 x₀).2 fun h2 ↦ hv₂₀1 h2 x₀)
      (fun i j ↦ Eventually.of_forall
        (congrFun (singleBlockDualFrame_commute hn hEV₀ hEV₀w hv₂₀w hcomm₀ i j).2))
  obtain ⟨V, hVV₀, hpV, e, w, he1, he_mem, he_src, hw_eq, hmfd_rest, had_rest⟩ :=
    chart_shift_unit_open he₀ hx₀ he₀0 hmfd₀
  have hVU : V ≤ U := hVV₀.trans hV₀U
  let ι := Opens.inclusion hVV₀
  have hEV (x : V) : compFun (restrictVectorField hVU E_sec) ⟨0, hn⟩ x ≠ 0 := by
    have h := hEV₀ (ι x); rw [compFun_restrictVectorField, restrictSmoothFun_apply] at h ⊢
    have hpt : Opens.inclusion hV₀U (ι x) = Opens.inclusion hVU x := Subtype.ext rfl
    rwa [← hpt]
  have hEVw : IsSingleBlockWeakEventualIdentity (restrictVectorField hVU E_sec) :=
    isWeak_restrict hVU hEw
  have hEV_ps := (isSingleBlockWeakEventualIdentity_iff (restrictVectorField hVU E_sec)).1 hEVw
  let v₂ := restrictVectorField hVV₀ v₂₀
  have hv₂w : IsSingleBlockWeakEventualIdentity v₂ := isWeak_restrict hVV₀ hv₂₀w
  have hv₂0 : compFun v₂ ⟨0, hn⟩ = 0 := by
    dsimp [v₂]; rw [compFun_restrictVectorField, hv₂₀0, map_zero]
  have hv₂1 (h2 : 1 < n) (x : V) : compFun v₂ ⟨1, h2⟩ x ≠ 0 := by
    dsimp [v₂]; rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hv₂₀1 h2 (ι x)
  have hE_eq : restrictVectorField hVU E_sec =
      restrictVectorField hVV₀ (restrictVectorField hV₀U E_sec) :=
    coordSection_ext_iff.2 fun i ↦ by
      ext x; rw [compFun_restrictVectorField, restrictSmoothFun_apply,
        compFun_restrictVectorField, compFun_restrictVectorField,
        restrictSmoothFun_apply, restrictSmoothFun_apply]
  have hcomm : sbBr(n, V) (restrictVectorField hVU E_sec) v₂ = 0 :=
    (congrArg (fun X ↦ sbBr(n, V) X v₂) hE_eq).trans <|
      (restrictVectorField_bracket hVV₀ (restrictVectorField hV₀U E_sec) v₂₀).symm.trans <|
        (congrArg (restrictVectorField hVV₀) hcomm₀).trans (map_zero _)
  let v := singleBlockDualFrame hn hEV v₂
  have hinv_mul : (singleBlockFManifold n V).mul (restrictVectorField hVU E_sec)
      (restrictVectorField hVV₀ (singleBlockInv hn hEV₀)) = singleBlockUnit n V :=
    (congrArg (fun X ↦ (singleBlockFManifold n V).mul X
      (restrictVectorField hVV₀ (singleBlockInv hn hEV₀))) hE_eq).trans <|
      (restrictVectorField_singleBlock_mul hVV₀ (restrictVectorField hV₀U E_sec)
        (singleBlockInv hn hEV₀)).symm.trans <|
        (congrArg (restrictVectorField hVV₀) (mul_singleBlockInv hn hEV₀)).trans
          (restrictVectorField_singleBlockUnit hVV₀)
  have hinv_eq : restrictVectorField hVV₀ (singleBlockInv hn hEV₀) = singleBlockInv hn hEV :=
    ((singleBlockUnit_isIdentitySection n V).mul_left
      (restrictVectorField hVV₀ (singleBlockInv hn hEV₀))).symm.trans <|
      (congrArg (fun X ↦ (singleBlockFManifold n V).mul X
        (restrictVectorField hVV₀ (singleBlockInv hn hEV₀)))
        (singleBlockInv_mul hn hEV).symm).trans <|
      ((singleBlockFManifold n V).mul_assoc (singleBlockInv hn hEV)
        (restrictVectorField hVU E_sec)
        (restrictVectorField hVV₀ (singleBlockInv hn hEV₀))).trans <|
      (congrArg ((singleBlockFManifold n V).mul (singleBlockInv hn hEV)) hinv_mul).trans
        ((singleBlockUnit_isIdentitySection n V).mul_right (singleBlockInv hn hEV))
  have hα_rest : restrictVectorField hVV₀
      ((singleBlockFManifold n V₀).mul (singleBlockInv hn hEV₀) v₂₀) =
      (singleBlockFManifold n V).mul (singleBlockInv hn hEV) v₂ :=
    (restrictVectorField_singleBlock_mul hVV₀ (singleBlockInv hn hEV₀) v₂₀).trans
      (congrArg (fun X ↦ (singleBlockFManifold n V).mul X v₂) hinv_eq)
  have hv_rest_nat (m : ℕ) :
      singleBlockKrylovField (restrictVectorField hVU E_sec)
          ((singleBlockFManifold n V).mul (singleBlockInv hn hEV) v₂) m =
        restrictVectorField hVV₀ (singleBlockKrylovField (restrictVectorField hV₀U E_sec)
          ((singleBlockFManifold n V₀).mul (singleBlockInv hn hEV₀) v₂₀) m) := by
    induction m with
    | zero =>
      exact (singleBlockKrylovField_zero _ _).trans
        (hE_eq.trans (congrArg (restrictVectorField hVV₀) (singleBlockKrylovField_zero _ _).symm))
    | succ m ih =>
      exact (singleBlockKrylovField_succ _ _ m).trans <|
        (congrArg₂ (fun A B ↦ (singleBlockFManifold n V).mul A B) ih hα_rest.symm).trans <|
        (restrictVectorField_singleBlock_mul hVV₀ _ _).symm.trans
          (congrArg (restrictVectorField hVV₀) (singleBlockKrylovField_succ _ _ m).symm)
  have hv_rest (i : Fin n) : v i = restrictVectorField hVV₀ (v₀ i) :=
    (singleBlockDualFrame_def hn hEV v₂ i).trans <|
      (hv_rest_nat i.1).trans
        (congrArg (restrictVectorField hVV₀) (singleBlockDualFrame_def hn hEV₀ v₂₀ i).symm)
  have hmfd (x : V) (i : Fin n) :
      mfderiv (IEuclFin(n)) (IEuclFin(n)) e x (v i x) = EuclideanSpace.basisFun (Fin n) ℝ i :=
    (congrArg (mfderiv (IEuclFin(n)) (IEuclFin(n)) e x)
      (congrArg (· x) (hv_rest i))).trans (hmfd_rest x i)
  have had_v (i j : Fin n) :
      (LieAlgebroid.tangent (IEuclFin(n)) V).anchorDeriv (v i) (w j) = if i = j then 1 else 0 :=
    (congrArg (fun X ↦ (LieAlgebroid.tangent (IEuclFin(n)) V).anchorDeriv X (w j))
      (hv_rest i)).trans (had_rest i j)
  let FM_dual := (singleBlockFManifold n V).dualFManifold
    (singleBlockUnit_isIdentitySection n V) hEV_ps (singleBlockInv_mul hn hEV)
  have hId_dual : FM_dual.IsIdentitySection (restrictVectorField hVU E_sec) :=
    (singleBlockFManifold n V).dualFManifold_isIdentitySection
      (singleBlockUnit_isIdentitySection n V) hEV_ps (singleBlockInv_mul hn hEV)
  have hmul_twist (i j : Fin n) :
      ((singleBlockFManifold n V).toCommAssocAlgebroid.twist (singleBlockInv hn hEV)).mul
          (v i) (v j) = if h : i.1 + j.1 < n then v ⟨i.1 + j.1, h⟩ else 0 := by
    refine (congrArg₂ (fun A B ↦ ((singleBlockFManifold n V).toCommAssocAlgebroid.twist
      (singleBlockInv hn hEV)).mul A B)
      (singleBlockDualFrame_def hn hEV v₂ i) (singleBlockDualFrame_def hn hEV v₂ j)).trans <|
      (singleBlockKrylovField_dualMul hn hEV
        ((singleBlockFManifold n V).mul (singleBlockInv hn hEV) v₂) i.1 j.1).trans ?_
    split_ifs with h
    · exact (singleBlockDualFrame_def hn hEV v₂ ⟨i.1 + j.1, h⟩).symm
    · exact singleBlockKrylovField_eq_zero_of_ge hn (compFun_singleBlockInv_mul_zero hn hEV hv₂0) _
        (Nat.not_lt.1 h)
  have hmul_v (i j : Fin n) :
      FM_dual.mul (v i) (v j) = if h : i.1 + j.1 < n then v ⟨i.1 + j.1, h⟩ else 0 :=
    (congrArg (fun C ↦ C.mul (v i) (v j))
      ((singleBlockFManifold n V).dualFManifold_toCommAssocAlgebroid
        (singleBlockUnit_isIdentitySection n V) hEV_ps (singleBlockInv_mul hn hEV))).trans
      (hmul_twist i j)
  have he_inv_md (x : V) : MDifferentiableAt (IEuclFin(n)) (IEuclFin(n)) e.symm (e x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) he_mem).contMDiffAt
      (e.open_target.mem_nhds (e.map_source
        (by rw [he_src]; exact Set.mem_univ x)))).mdifferentiableAt (by simp)
  have hReg_dual :=
    dualFManifold_isRegular (FM_dual := FM_dual) hn hEV hv₂0 hv₂1 hId_dual hmul_v he1 w hw_eq
  have hEuler_dual :=
    dualFManifold_isEulerField (FM_dual := FM_dual) hn hEV hEVw hv₂w hcomm hmul_v
      (contMDiffOn_univ.1 (he_src ▸ contMDiffOn_of_mem_maximalAtlas (n := ∞) he_mem))
      he_inv_md (fun x ↦ e.left_inv (by rw [he_src]; exact Set.mem_univ x)) w hw_eq hmfd had_v
  refine ⟨V, hVU, hpV, v₂, hEV, hEV_ps, e, w, ?_⟩
  exact ⟨hv₂w, hv₂0, hv₂1, hcomm,
    singleBlockDualFrame_zero hn hEV v₂, fun h2 ↦ singleBlockDualFrame_one hn h2 hEV v₂,
    singleBlockDualFrame_commute hn hEV hEVw hv₂w hcomm, hId_dual, hmul_v, he_mem, he_src,
    hw_eq, hmfd, had_v, hEuler_dual, hReg_dual, hReg_dual.isGenericallyRegular⟩

/-- Intended-domain `3`-dimensional non-vacuity witness for `singleBlock_dual_coordinates_theorem`
on the everywhere-regular single-Jordan-block domain `singleBlockDim3RegularInvDomain` with a
transcendental non-Euler eventual identity
`E_sec = singleBlockDim3Explicit U₃ 1 (u⁰ u¹) (exp u¹)`. -/
theorem singleBlock_theorem2_12_nonvacuous :
    let U₃ := singleBlockDim3RegularInvDomain
    ∃ (p : U₃) (E_sec : VF(3, U₃)),
      (singleBlockFManifold 3 U₃).IsRegular (singleBlockEuler 3 U₃) ∧
        E_sec ≠ singleBlockEuler 3 U₃ ∧
        (singleBlockFManifold 3 U₃).IsEventualIdentity (singleBlockUnit 3 U₃) E_sec ∧
        ∃ (V : Opens (EuclFin(3))) (hVU : V ≤ U₃) (_ : (p : EuclFin(3)) ∈ V) (v₂ : VF(3, V))
          (hEV : ∀ x : V, compFun (restrictVectorField hVU E_sec) 0 x ≠ 0)
          (hEV_ps : (singleBlockFManifold 3 V).IsPseudoeventualIdentity (singleBlockUnit 3 V)
            (restrictVectorField hVU E_sec))
          (e : OpenPartialHomeomorph V (EuclFin(3))) (w : Fin 3 → C^∞⟮IEuclFin(3), V; ℝ⟯),
          let E_V := restrictVectorField hVU E_sec
          let v := singleBlockDualFrame (by decide : 0 < 3) hEV v₂
          let FM_dual := (singleBlockFManifold 3 V).dualFManifold
            (singleBlockUnit_isIdentitySection 3 V) hEV_ps
            (singleBlockInv_mul (by decide : 0 < 3) hEV)
          let E_dual : VF(3, V) := ∑ k : Fin 3, w k • v k
          IsSingleBlockWeakEventualIdentity v₂ ∧ compFun v₂ 0 = 0 ∧
            (∀ x : V, compFun v₂ 1 x ≠ 0) ∧ sbBr(3, V) E_V v₂ = 0 ∧
            (∀ i j : Fin 3, sbBr(3, V) (v i) (v j) = 0) ∧
            (∀ i j : Fin 3, FM_dual.mul (v i) (v j) =
              if h : i.1 + j.1 < 3 then v ⟨i.1 + j.1, h⟩ else 0) ∧
            e ∈ IsManifold.maximalAtlas (IEuclFin(3)) ∞ V ∧
            (∀ x : V, ∀ i : Fin 3,
              mfderiv (IEuclFin(3)) (IEuclFin(3)) e x (v i x) =
                EuclideanSpace.basisFun (Fin 3) ℝ i) ∧
            (∀ i j : Fin 3, (LieAlgebroid.tangent (IEuclFin(3)) V).anchorDeriv (v i) (w j) =
              if i = j then 1 else 0) ∧
            FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual := by
  let U₃ := singleBlockDim3RegularInvDomain
  obtain ⟨p⟩ := singleBlockDim3RegularInvDomain_nonvacuous.1
  let exp_u1 : C^∞⟮IEuclFin(3), U₃; ℝ⟯ :=
    ⟨fun x ↦ Real.exp (coordFun U₃ 1 x), Real.contDiff_exp.contMDiff.comp (coordFun U₃ 1).contMDiff⟩
  let E_sec := singleBlockDim3Explicit U₃ 1 (coordFun U₃ 0 * coordFun U₃ 1) exp_u1
  have hexp_d2 : coordDeriv 2 exp_u1 = 0 := by
    ext x
    let G : EuclFin(3) → ℝ := fun z ↦ Real.exp (z 1)
    have hG_eq : G ∘ (Subtype.val : U₃ → EuclFin(3)) = exp_u1 := by
      ext y; dsimp [G, exp_u1]; rw [coordFun_apply]
    have hG_fd : HasFDerivAt G
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp ((x : EuclFin(3)) 1))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) (x : EuclFin(3)) :=
      (Real.hasDerivAt_exp _).hasFDerivAt.comp (x : EuclFin(3))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    rw [coordDeriv_apply_of_eventuallyEq 2 exp_u1 (EventuallyEq.of_eq hG_eq), hG_fd.fderiv]
    simp [EuclideanSpace.basisFun_apply]
  have hEv : (singleBlockFManifold 3 U₃).IsEventualIdentity (singleBlockUnit 3 U₃) E_sec :=
    singleBlockDim3Explicit_isEventualIdentity U₃ 1 (coordFun U₃ 0 * coordFun U₃ 1) exp_u1
      (Derivation.map_one_eq_zero _) (Derivation.map_one_eq_zero _)
      (by rw [(coordDeriv (U := U₃) 2).leibniz, coordDeriv_coordFun_of_ne U₃ (by decide),
            coordDeriv_coordFun_of_ne U₃ (by decide), smul_zero, smul_zero, add_zero])
      hexp_d2 (fun _ ↦ one_ne_zero)
  have hne : E_sec ≠ singleBlockEuler 3 U₃ := fun h ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (U₃.isOpen.mem_nhds p.2)
    let q_vec : EuclFin(3) := (p : EuclFin(3)) + (δ / 2) • EuclideanSpace.basisFun (Fin 3) ℝ 0
    have hq_mem : q_vec ∈ U₃ := hball <| by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
        (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0, mul_one]
      exact half_lt_self hδ
    let q : U₃ := ⟨q_vec, hq_mem⟩
    have hp0 := congrArg (fun X ↦ compFun X 0 p) h
    have hq0 := congrArg (fun X ↦ compFun X 0 q) h
    rw [compFun_singleBlockDim3Explicit_zero, compFun_singleBlockEuler, coordFun_apply] at hp0 hq0
    change (1 : ℝ) = (p : EuclFin(3)) 0 at hp0
    change (1 : ℝ) = q_vec 0 at hq0
    have hq_coord : q_vec 0 = (p : EuclFin(3)) 0 + δ / 2 := by
      simp [q_vec, EuclideanSpace.basisFun_apply]
    linarith
  obtain ⟨V, hVU, hpV, v₂, hEV, hEV_ps, e, w, hv₂w, hv₂0, hv₂1, hcomm, -, -, hbr, -, hmul,
    he_mem, -, -, hmfd, had, hEuler, hReg, -⟩ :=
    singleBlock_dual_coordinates_theorem (by decide : 0 < 3) p hEv
  exact ⟨p, E_sec, singleBlockDim3RegularInvDomain_nonvacuous.2.1, hne, hEv,
    V, hVU, hpV, v₂, hEV, hEV_ps, e, w, hv₂w, hv₂0, hv₂1 (by decide), hcomm,
    fun i j ↦ (hbr i j).1, hmul, he_mem, hmfd, had, hEuler, hReg⟩

end DualCoordinatesTheorem

end Papers.arxiv_2407_06368
