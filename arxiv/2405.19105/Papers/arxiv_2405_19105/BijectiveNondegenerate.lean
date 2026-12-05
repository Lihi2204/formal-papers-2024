module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.RackReflections
public import Papers.arxiv_2405_19105.RightNondegenerate
public import PaperLib.Algebra.LeftBrace.Retraction

/-!
# Reflections for Bijective Non-Degenerate Solutions

This module formalizes the first half of Section 4 of Andrea Albano, Marzia Mazzotta, and Paola
Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter equation*
(`arXiv:2405.19105`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

It covers the involutive retraction characterizations (`\label{rem_rho_T}`, `\label{retrazione}`
for arbitrary cardinality without finiteness hypotheses), the anti-isomorphism $T$ between the left
and right derived racks of a bijective non-degenerate solution (`\label{bijnondeg_rack}`), the
square-free and derived-type remarks, the reflection equivalences via an anti-isomorphism
(`\label{prop:refl-bnsol}`), the derived-type automorphism remark, and the simultaneous
$\rho$-centralizing and $\rho$-invariant characterization (`\label{rem:maps-lambda-rho-cent-inv}`).

## Main declarations

- `Papers.«arxiv-2405.19105».involStructureT`,
  `Papers.«arxiv-2405.19105».rightPerm_eq_conj_leftPerm_symm`,
  `Papers.«arxiv-2405.19105».ybeRetractSetoid_eq_ker_ybeRight`: conjugacy $\rho_x =
  T \lambda_x^{-1} T^{-1}$ and right-translation retraction (`\label{rem_rho_T}`).
- `Papers.«arxiv-2405.19105».isNondegenerate_ret`, `Papers.«arxiv-2405.19105».retractSol`,
  `Papers.«arxiv-2405.19105».forall_ybeRetractSetoid_iff_isReflection_and_isRhoInvariant`,
  `Papers.«arxiv-2405.19105».retractQuotMap`: arbitrary-cardinality retraction non-degeneracy and
  $\rho$-invariant reflection descent (`\label{retrazione}`).
- `Papers.«arxiv-2405.19105».bijStructureT`, `Papers.«arxiv-2405.19105».bijStructureS`,
  `Papers.«arxiv-2405.19105».bijStructureT_leftDerivedOp`,
  `Papers.«arxiv-2405.19105».leftDerivedRackAntiEquiv`: anti-isomorphism $T$ between
  `(X, ▷_r)` and `(X, ◁_r)` (`\label{bijnondeg_rack}`), plus square-free/Lyubashenko/derived-type
  remarks.
- `Papers.«arxiv-2405.19105».isReflection_leftDerived_rightDerived_tfae`,
  `Papers.«arxiv-2405.19105».isReflection_iff_antiEquiv_leftDerivedOp_of_isRhoInvariant`,
  `Papers.«arxiv-2405.19105».solAutLeftShelfSolMulEquiv`,
  `Papers.«arxiv-2405.19105».isReflection_iff_isLambdaCentralizing_and_rightDerivedOp_of_rho`:
  `\label{prop:refl-bnsol}`, derived-type specialization, and
  `\label{rem:maps-lambda-rho-cent-inv}`.

## Source notes

Part 2 of `\label{prop:refl-bnsol}` and `\label{rem:maps-lambda-rho-cent-inv}` inherit the omitted
derived `(T)` condition $R_{\kappa x}(\kappa y) = R_{\kappa x}(y)$ from Section 3; both the
unconditional forward implications and the sharp repaired equivalences are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Involutive Retraction and `rem_rho_T` / `retrazione` -/

section InvolutiveRetraction

/-- The bijection $T(x) = \rho_x^{-1}(x)$ of an involutive non-degenerate solution, realized as
the inverse of the squaring map on `r.toNondegenerateCycleSet`. -/
noncomputable def involStructureT {X : Type*} (r : InvolutiveNondegenerateYBESolution X) :
    Equiv.Perm X :=
  (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
    r.toNondegenerateCycleSet.instIsNondegenerate).symm

lemma involStructureT_def {X : Type*} (r : InvolutiveNondegenerateYBESolution X) :
    involStructureT r = (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
      r.toNondegenerateCycleSet.instIsNondegenerate).symm := rfl

@[simp, grind =] lemma involStructureT_apply {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    involStructureT r x = (r.rightPerm x).symm x :=
  r.sqEquiv_toCycleSet_symm_apply x

@[simp, grind =] lemma involStructureT_symm_apply {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    (involStructureT r).symm x = (r.leftPerm x).symm x := rfl

/-- Conjugacy identity $\rho_x = T \lambda_x^{-1} T^{-1}$ for an involutive non-degenerate
solution (`\label{rem_rho_T}`). -/
theorem rightPerm_eq_conj_leftPerm_symm {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.rightPerm x = involStructureT r * (r.leftPerm x).symm * (involStructureT r)⁻¹ := by
  let cs := r.toNondegenerateCycleSet
  let _ : CycleSet X := cs.toCycleSet
  let _ : CycleSet.IsNondegenerate X := cs.instIsNondegenerate
  ext y
  change r.rightPerm x y = involStructureT r ((r.leftPerm x).symm ((involStructureT r).symm y))
  apply (involStructureT r).symm.injective
  rw [Equiv.symm_apply_apply]
  have hsq : CycleSet.sqMap X (r.rightPerm x y) =
      CycleSet.sqMap X (CycleSet.sigma ((CycleSet.sigma y).symm x) y) := by
    congr 1
    exact r.rightPerm_eq_sigmaPerm_leftPerm y x
  rw [CycleSet.sqMap_sigma_symm_self] at hsq
  exact hsq

/-- Pointwise form of `\label{rem_rho_T}`:
$\rho_x(y) = T(\lambda_x^{-1}(T^{-1}(y)))$. -/
theorem ybeRight_eq_involStructureT {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x y : X) :
    ybeRight r x y = involStructureT r ((r.leftPerm x).symm ((involStructureT r).symm y)) :=
  congrArg (fun p : Equiv.Perm X ↦ p y) (rightPerm_eq_conj_leftPerm_symm r x)

/-- Two elements have equal left translations iff they have equal right translations
(`\label{rem_rho_T}`). -/
theorem ybeLeft_eq_iff_ybeRight_eq {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x y : X) :
    ybeLeft r x = ybeLeft r y ↔ ybeRight r x = ybeRight r y := by
  have h1 : ybeLeft r x = ybeLeft r y ↔ r.leftPerm x = r.leftPerm y :=
    ⟨fun h ↦ Equiv.ext fun z ↦ congrFun h z, fun h ↦ funext fun z ↦ congrArg (fun p ↦ p z) h⟩
  have h2 : r.leftPerm x = r.leftPerm y ↔ (r.leftPerm x).symm = (r.leftPerm y).symm :=
    ⟨fun h ↦ congrArg Equiv.symm h, fun h ↦ Equiv.symm_bijective.1 h⟩
  have h3 : (r.leftPerm x).symm = (r.leftPerm y).symm ↔ r.rightPerm x = r.rightPerm y := by
    rw [rightPerm_eq_conj_leftPerm_symm r x, rightPerm_eq_conj_leftPerm_symm r y]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel (mul_right_cancel h)⟩
  have h4 : r.rightPerm x = r.rightPerm y ↔ ybeRight r x = ybeRight r y :=
    ⟨fun h ↦ funext fun z ↦ congrArg (fun p ↦ p z) h, fun h ↦ Equiv.ext fun z ↦ congrFun h z⟩
  exact h1.trans (h2.trans (h3.trans h4))

/-- Unbundled form of `\label{rem_rho_T}` for an involutive non-degenerate solution `r`. -/
theorem ybeLeft_eq_iff_ybeRight_eq_of_involutive {X : Type*} {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hnd : IsNondegenerateYBESolution r) (x y : X) :
    ybeLeft r x = ybeLeft r y ↔ ybeRight r x = ybeRight r y :=
  ybeLeft_eq_iff_ybeRight_eq ⟨r, hnd.1, hinv.2, hnd.2.1, hnd.2.2⟩ x y

/-- The retraction equivalence relation of an involutive non-degenerate solution coincides with
the kernel of $\rho$ (`\label{rem_rho_T}`). -/
theorem ybeRetractSetoid_eq_ker_ybeRight {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) :
    ybeRetractSetoid (r : X × X → X × X) = Setoid.ker (ybeRight (r : X × X → X × X)) :=
  Setoid.ext fun x y ↦ ybeLeft_eq_iff_ybeRight_eq r x y

/-- Unbundled form of `ybeRetractSetoid_eq_ker_ybeRight`. -/
theorem ybeRetractSetoid_eq_ker_ybeRight_of_involutive {X : Type*} {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hnd : IsNondegenerateYBESolution r) :
    ybeRetractSetoid r = Setoid.ker (ybeRight r) :=
  ybeRetractSetoid_eq_ker_ybeRight ⟨r, hnd.1, hinv.2, hnd.2.1, hnd.2.2⟩

/-- Rump's `CycleSet.toYBE` on `r.toNondegenerateCycleSet` recovers `r`. -/
theorem toYBE_toNondegenerateCycleSet {X : Type*} (r : InvolutiveNondegenerateYBESolution X) :
    @CycleSet.toYBE X r.toNondegenerateCycleSet.toCycleSet = (r : X × X → X × X) :=
  congrArg DFunLike.coe ((NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X).right_inv r)

/-- The cycle-set retraction relation of `r.toNondegenerateCycleSet` coincides with
`ybeRetractSetoid r` (`\label{retrazione}`). -/
theorem retractSetoid_toNondegenerateCycleSet {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) :
    @CycleSet.retractSetoid X r.toNondegenerateCycleSet.toCycleSet =
      ybeRetractSetoid (r : X × X → X × X) := by
  let _ : CycleSet X := r.toNondegenerateCycleSet.toCycleSet
  rw [CycleSet.retractSetoid_eq_ybeRetractSetoid, toYBE_toNondegenerateCycleSet]

/-- For any non-degenerate cycle set `X` (of arbitrary cardinality), `CycleSet.ybeRightInv X`
respects `CycleSet.retractSetoid X` in both arguments. -/
lemma ybeRightInv_retractSetoid_rel {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    {y₁ y₂ z₁ z₂ : X} (hy : CycleSet.retractSetoid X y₁ y₂)
    (hz : CycleSet.retractSetoid X z₁ z₂) :
    CycleSet.retractSetoid X (CycleSet.ybeRightInv X y₁ z₁) (CycleSet.ybeRightInv X y₂ z₂) := by
  have hy_eq : CycleSet.ybeRightInv X y₁ z₁ = CycleSet.ybeRightInv X y₂ z₁ := by
    let rYBE : InvolutiveNondegenerateYBESolution X :=
      ⟨CycleSet.toYBE X, CycleSet.isYBESolution_toYBE, CycleSet.toYBE_involutive,
        CycleSet.bijective_ybeLeft_toYBE, CycleSet.bijective_ybeRight_toYBE⟩
    have hl : ybeLeft (rYBE : X × X → X × X) y₁ = ybeLeft (rYBE : X × X → X × X) y₂ := by
      funext w
      change ybeLeft (CycleSet.toYBE X) y₁ w = ybeLeft (CycleSet.toYBE X) y₂ w
      rw [CycleSet.ybeLeft_toYBE, CycleSet.ybeLeft_toYBE, (CycleSet.retractSetoid_rel y₁ y₂).mp hy]
    have hr := (ybeLeft_eq_iff_ybeRight_eq rYBE y₁ y₂).mp hl
    have hp : CycleSet.ybeRightPerm X y₁ = CycleSet.ybeRightPerm X y₂ :=
      Equiv.ext fun w ↦ congrFun hr w
    change (CycleSet.ybeRightPerm X y₁).symm z₁ = (CycleSet.ybeRightPerm X y₂).symm z₁
    rw [hp]
  rw [hy_eq]
  have hz_sigma : CycleSet.sigma z₁ = CycleSet.sigma z₂ :=
    (CycleSet.retractSetoid_rel z₁ z₂).mp hz
  let u : X := (CycleSet.sqEquiv X).symm ((CycleSet.sigma z₁).symm (CycleSet.sqMap X y₂))
  have hu : (CycleSet.sqEquiv X).symm ((CycleSet.sigma z₂).symm (CycleSet.sqMap X y₂)) = u := by
    rw [← hz_sigma]
  rw [CycleSet.ybeRightInv_apply, CycleSet.ybeRightInv_apply, hu]
  exact CycleSet.IsCongruence.sigma_symm_rel ((CycleSet.retractSetoid X).refl u) hz

/-- Unconditional non-degeneracy of the retraction cycle set `CycleSet.Ret X` for any
non-degenerate cycle set `X` of arbitrary cardinality (`\label{retrazione}`). -/
theorem isNondegenerate_ret {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X] :
    @CycleSet.IsNondegenerate (CycleSet.Ret X) CycleSet.instCycleSetRet := by
  let qInv : CycleSet.Ret X → CycleSet.Ret X → CycleSet.Ret X :=
    Quotient.lift₂ (fun y z ↦ CycleSet.retMk (CycleSet.ybeRightInv X y z))
      (fun _ _ _ _ hy hz ↦ Quotient.sound (ybeRightInv_retractSetoid_rel hy hz))
  have hright_bij : ∀ q : CycleSet.Ret X,
      Function.Bijective (ybeRight (CycleSet.toYBE (CycleSet.Ret X)) q) := by
    intro q
    refine Function.bijective_iff_has_inverse.mpr ⟨qInv q, fun a ↦ ?_, fun a ↦ ?_⟩
    · refine Quotient.inductionOn₂ q a fun y x ↦ Quotient.sound ?_
      have hid : (CycleSet.ybeRightPerm X y).symm (CycleSet.ybeRightPerm X y x) = x :=
        (CycleSet.ybeRightPerm X y).symm_apply_apply x
      change CycleSet.retractSetoid X
        ((CycleSet.ybeRightPerm X y).symm (CycleSet.ybeRightPerm X y x)) x
      rw [hid]
    · refine Quotient.inductionOn₂ q a fun y z ↦ Quotient.sound ?_
      have hid : CycleSet.ybeRightPerm X y ((CycleSet.ybeRightPerm X y).symm z) = z :=
        (CycleSet.ybeRightPerm X y).apply_symm_apply z
      change CycleSet.retractSetoid X
        (CycleSet.ybeRightPerm X y ((CycleSet.ybeRightPerm X y).symm z)) z
      rw [hid]
  let rRet : InvolutiveNondegenerateYBESolution (CycleSet.Ret X) :=
    ⟨CycleSet.toYBE (CycleSet.Ret X), CycleSet.isYBESolution_toYBE, CycleSet.toYBE_involutive,
      CycleSet.bijective_ybeLeft_toYBE, hright_bij⟩
  have hsq : (fun q : CycleSet.Ret X ↦ rRet.sigmaPerm q q) = CycleSet.sqMap (CycleSet.Ret X) := by
    funext q
    apply (rRet.leftPerm q).injective
    rw [rRet.leftPerm_sigmaPerm]
    change q = (CycleSet.sigma q).symm (CycleSet.sigma q q)
    exact (CycleSet.sigma q).symm_apply_apply q |>.symm
  refine @CycleSet.IsNondegenerate.mk (CycleSet.Ret X) CycleSet.instCycleSetRet ?_
  rw [← hsq]
  exact rRet.bijective_sqMap_sigmaPerm

/-- The retracted Yang--Baxter solution $\mathrm{Ret}(X, r)$ on the cycle-set retraction
$\mathrm{Ret}(X)$ of an involutive non-degenerate solution `(X, r)` (`\label{retrazione}`). -/
noncomputable def retractSol {X : Type*} (r : InvolutiveNondegenerateYBESolution X) :
    @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet ×
      @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet →
    @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet ×
      @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet :=
  @CycleSet.toYBE (@CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet)
    (@CycleSet.instCycleSetRet X r.toNondegenerateCycleSet.toCycleSet
      (@CycleSet.instIsCongruenceRetractOfNondegenerate X
        r.toNondegenerateCycleSet.toCycleSet r.toNondegenerateCycleSet.instIsNondegenerate))

lemma retractSol_def {X : Type*} (r : InvolutiveNondegenerateYBESolution X) :
    retractSol r =
      @CycleSet.toYBE (@CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet)
        (@CycleSet.instCycleSetRet X r.toNondegenerateCycleSet.toCycleSet
          (@CycleSet.instIsCongruenceRetractOfNondegenerate X
            r.toNondegenerateCycleSet.toCycleSet r.toNondegenerateCycleSet.instIsNondegenerate)) :=
  rfl

@[simp, grind =] lemma retractSol_apply {X : Type*} (r : InvolutiveNondegenerateYBESolution X)
    (q₁ q₂ : @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet) :
    retractSol r (q₁, q₂) =
      @CycleSet.toYBE (@CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet)
        (@CycleSet.instCycleSetRet X r.toNondegenerateCycleSet.toCycleSet
          (@CycleSet.instIsCongruenceRetractOfNondegenerate X
            r.toNondegenerateCycleSet.toCycleSet r.toNondegenerateCycleSet.instIsNondegenerate))
        (q₁, q₂) := rfl

@[grind =] theorem retractSol_retMk {X : Type*} (r : InvolutiveNondegenerateYBESolution X)
    (x y : X) :
    retractSol r
        (@CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet x,
          @CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet y) =
      Prod.map (@CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet)
        (@CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet) (r (x, y)) := by
  let _ : CycleSet X := r.toNondegenerateCycleSet.toCycleSet
  let _ : CycleSet.IsNondegenerate X := r.toNondegenerateCycleSet.instIsNondegenerate
  change CycleSet.toYBE (CycleSet.Ret X) (CycleSet.retMk x, CycleSet.retMk y) =
    Prod.map CycleSet.retMk CycleSet.retMk (r (x, y))
  rw [CycleSet.toYBE_retMk, toYBE_toNondegenerateCycleSet]

/-- The retracted solution `retractSol r` is an involutive Yang--Baxter solution (for arbitrary
cardinality, `\label{retrazione}`). -/
theorem isInvolutiveYBESolution_retractSol {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) :
    IsInvolutiveYBESolution (retractSol r) := by
  let _ : CycleSet X := r.toNondegenerateCycleSet.toCycleSet
  let _ : CycleSet.IsNondegenerate X := r.toNondegenerateCycleSet.instIsNondegenerate
  exact CycleSet.isInvolutiveYBESolution_toYBE

/-- The retracted solution `retractSol r` is a non-degenerate Yang--Baxter solution (for arbitrary
cardinality, `\label{retrazione}`). -/
theorem isNondegenerateYBESolution_retractSol {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) :
    IsNondegenerateYBESolution (retractSol r) := by
  let _ : CycleSet X := r.toNondegenerateCycleSet.toCycleSet
  let _ : CycleSet.IsNondegenerate X := r.toNondegenerateCycleSet.instIsNondegenerate
  let _ : CycleSet.IsNondegenerate (CycleSet.Ret X) := isNondegenerate_ret
  exact CycleSet.isNondegenerateYBESolution_toYBE

/-- A map $\kappa : X \to X$ satisfies $\kappa(x) \in [x]_\sim$ for every $x \in X$ iff $\kappa$
is $\rho$-invariant (`\label{retrazione}`, 1). -/
theorem forall_ybeRetractSetoid_iff_isRhoInvariant {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (κ : X → X) :
    (∀ x : X, ybeRetractSetoid (r : X × X → X × X) (κ x) x) ↔
      IsRhoInvariant (r : X × X → X × X) κ := by
  rw [ybeRetractSetoid_eq_ker_ybeRight]
  simp only [Setoid.ker_def, isRhoInvariant_iff]
  exact ⟨fun h y x ↦ congrFun (h y) x, fun h y ↦ funext fun x ↦ h y x⟩

/-- A map $\kappa : X \to X$ satisfies $\kappa(x) \in [x]_\sim$ for every $x \in X$ iff $\kappa$
is a $\rho$-invariant reflection (`\label{retrazione}`, 1). -/
theorem forall_ybeRetractSetoid_iff_isReflection_and_isRhoInvariant {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (κ : X → X) :
    (∀ x : X, ybeRetractSetoid (r : X × X → X × X) (κ x) x) ↔
      IsReflection (r : X × X → X × X) κ ∧ IsRhoInvariant (r : X × X → X × X) κ := by
  rw [forall_ybeRetractSetoid_iff_isRhoInvariant]
  exact ⟨fun h ↦ ⟨h.isReflection_of_involutive_rightNondegenerate
    r.isInvolutiveYBESolution r.bijective_right', h⟩, fun h ↦ h.2⟩

lemma retractSetoid_respects_of_isRhoInvariant {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) {κ : X → X}
    (hκ : IsRhoInvariant (r : X × X → X × X) κ) {x y : X}
    (hxy : @CycleSet.retractSetoid X r.toNondegenerateCycleSet.toCycleSet x y) :
    @CycleSet.retractSetoid X r.toNondegenerateCycleSet.toCycleSet (κ x) (κ y) := by
  rw [retractSetoid_toNondegenerateCycleSet] at hxy ⊢
  have hrel := (forall_ybeRetractSetoid_iff_isRhoInvariant r κ).mpr hκ
  exact (ybeRetractSetoid (r : X × X → X × X)).trans (hrel x)
    ((ybeRetractSetoid (r : X × X → X × X)).trans hxy
      ((ybeRetractSetoid (r : X × X → X × X)).symm (hrel y)))

/-- Induced map $\tilde{\kappa} : \mathrm{Ret}(X) \to \mathrm{Ret}(X)$ sending
$[x]_\sim \mapsto [\kappa(x)]_\sim$ for a $\rho$-invariant map $\kappa$ (`\label{retrazione}`,
2). -/
noncomputable def retractQuotMap {X : Type*} (r : InvolutiveNondegenerateYBESolution X) {κ : X → X}
    (hκ : IsRhoInvariant (r : X × X → X × X) κ) :
    @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet →
      @CycleSet.Ret X r.toNondegenerateCycleSet.toCycleSet :=
  Quotient.lift (fun x ↦ @CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet (κ x))
    (fun _ _ hxy ↦ Quotient.sound (retractSetoid_respects_of_isRhoInvariant r hκ hxy))

lemma retractQuotMap_def {X : Type*} (r : InvolutiveNondegenerateYBESolution X) {κ : X → X}
    (hκ : IsRhoInvariant (r : X × X → X × X) κ) :
    retractQuotMap r hκ =
      Quotient.lift (fun x ↦ @CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet (κ x))
        (fun _ _ hxy ↦ Quotient.sound (retractSetoid_respects_of_isRhoInvariant r hκ hxy)) :=
  rfl

@[simp, grind =] lemma retractQuotMap_retMk {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) {κ : X → X}
    (hκ : IsRhoInvariant (r : X × X → X × X) κ) (x : X) :
    retractQuotMap r hκ (@CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet x) =
      @CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet (κ x) := rfl

/-- The induced map $\tilde{\kappa}$ on $\mathrm{Ret}(X)$ coincides with $\mathrm{id}$
(`\label{retrazione}`, 2). -/
theorem retractQuotMap_eq_id {X : Type*} (r : InvolutiveNondegenerateYBESolution X) {κ : X → X}
    (hκ : IsRhoInvariant (r : X × X → X × X) κ) :
    retractQuotMap r hκ = id := by
  funext q
  refine Quotient.inductionOn q fun x ↦ ?_
  change retractQuotMap r hκ (@CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet x) =
    @CycleSet.retMk X r.toNondegenerateCycleSet.toCycleSet x
  rw [retractQuotMap_retMk]
  apply Quotient.sound
  rw [retractSetoid_toNondegenerateCycleSet]
  exact (forall_ybeRetractSetoid_iff_isRhoInvariant r κ).mpr hκ x

/-- Every $\rho$-invariant reflection $\kappa$ descends to a reflection $\tilde{\kappa}$ of the
retracted solution `retractSol r` (`\label{retrazione}`, 2). -/
theorem isReflection_retractQuotMap {X : Type*} (r : InvolutiveNondegenerateYBESolution X)
    {κ : X → X} (hκ : IsRhoInvariant (r : X × X → X × X) κ) :
    IsReflection (retractSol r) (retractQuotMap r hκ) := by
  rw [retractQuotMap_eq_id]
  exact isReflection_id (retractSol r)

end InvolutiveRetraction

/-! ### Anti-Isomorphism Between Left and Right Derived Racks (`bijnondeg_rack`) -/

section BijectiveDerivedRack

/-- The bijection $T(x) = \rho_x^{-1}(x)$ associated with a right non-degenerate map
$r : X \times X \to X \times X$. -/
noncomputable def bijStructureT {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) (x : X) : X :=
  (ybeRightEquiv hr x).symm x

lemma bijStructureT_def {X : Type*} {r : X × X → X × X} (hr : IsRightNondegenerate r) (x : X) :
    bijStructureT hr x = (ybeRightEquiv hr x).symm x := rfl

@[simp, grind =] lemma bijStructureT_apply {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) (x : X) :
    bijStructureT hr x = (ybeRightEquiv hr x).symm x := rfl

lemma ybeRight_bijStructureT {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) (x : X) :
    ybeRight r x (bijStructureT hr x) = x :=
  ybeRight_ybeRightEquiv_symm hr x x

lemma eq_bijStructureT_of_ybeRight_eq {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) {x z : X} (h : ybeRight r x z = x) :
    z = bijStructureT hr x :=
  (ybeRightEquiv hr x).injective (by simpa only [ybeRightEquiv_apply, ybeRight_bijStructureT])

/-- The inverse structure map $S(x) = \lambda_x^{-1}(x \triangleright_r x)$ associated with a left
non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def bijStructureS {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) (x : X) : X :=
  (ybeLeftEquiv hl x).symm (leftDerivedOp hl x x)

lemma bijStructureS_def {X : Type*} {r : X × X → X × X} (hl : IsLeftNondegenerate r) (x : X) :
    bijStructureS hl x = (ybeLeftEquiv hl x).symm (leftDerivedOp hl x x) := rfl

@[simp, grind =] lemma bijStructureS_apply {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) (x : X) :
    bijStructureS hl x = (ybeLeftEquiv hl x).symm (leftDerivedOp hl x x) := rfl

lemma bijStructureS_eq_ybeRight {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) (x : X) :
    bijStructureS hl x = ybeRight r ((ybeLeftEquiv hl x).symm x) x := by
  rw [bijStructureS_apply, leftDerivedOp_def, ybeLeftEquiv_symm_ybeLeft]

/-- Right-inverse identity $T(S(x)) = x$, holding for every non-degenerate Yang--Baxter solution
(even without bijectivity of $r$). -/
theorem bijStructureT_bijStructureS {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (x : X) :
    bijStructureT hnd.2.2 (bijStructureS hnd.2.1 x) = x := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let u := (ybeLeftEquiv hl x).symm x
  have hu : ybeLeft r x u = x := ybeLeft_ybeLeftEquiv_symm hl x x
  have hs : bijStructureS hl x = ybeRight r u x := bijStructureS_eq_ybeRight hl x
  have hy3 := ybe_y3 hnd.1 ((ybeRightEquiv hr x).symm x) x u
  rw [ybeRight_ybeRightEquiv_symm hr x x, hu, ybeRight_ybeRightEquiv_symm hr x x, ← hs] at hy3
  exact (eq_bijStructureT_of_ybeRight_eq hr hy3.symm).symm

/-- If $r : X \times X \to X \times X$ is a bijective YBE solution, its inverse $r^{-1}$ is also a
YBE solution. -/
theorem isYBESolution_equivSymm {X : Type*} {r : X × X → X × X}
    (hsol : IsYBESolution r) (hbij : Function.Bijective r) :
    IsYBESolution ((Equiv.ofBijective r hbij).symm : X × X → X × X) := by
  let er := Equiv.ofBijective r hbij
  let e12 : (X × X × X) ≃ (X × X × X) :=
    ⟨map12 r, map12 (er.symm : X × X → X × X),
      fun ⟨x, y, z⟩ ↦ by
        simp only [map12_apply]
        have h1 : (er.symm (r (x, y))).1 = x := congrArg Prod.fst (er.symm_apply_apply (x, y))
        have h2 : (er.symm (r (x, y))).2 = y := congrArg Prod.snd (er.symm_apply_apply (x, y))
        exact Prod.ext h1 (Prod.ext h2 rfl),
      fun ⟨x, y, z⟩ ↦ by
        simp only [map12_apply]
        have h1 : (r (er.symm (x, y))).1 = x := congrArg Prod.fst (er.apply_symm_apply (x, y))
        have h2 : (r (er.symm (x, y))).2 = y := congrArg Prod.snd (er.apply_symm_apply (x, y))
        exact Prod.ext h1 (Prod.ext h2 rfl)⟩
  let e23 : (X × X × X) ≃ (X × X × X) :=
    ⟨map23 r, map23 (er.symm : X × X → X × X),
      fun ⟨x, y, z⟩ ↦ by
        simp only [map23_apply]
        exact Prod.ext rfl (er.symm_apply_apply (y, z)),
      fun ⟨x, y, z⟩ ↦ by
        simp only [map23_apply]
        exact Prod.ext rfl (er.apply_symm_apply (y, z))⟩
  have hcomp : (e12.trans (e23.trans e12)) = (e23.trans (e12.trans e23)) :=
    Equiv.ext fun t ↦ by
      change map12 r (map23 r (map12 r t)) = map23 r (map12 r (map23 r t))
      exact congrFun hsol t
  rw [isYBESolution_iff]
  funext t
  exact congrArg (fun e : (X × X × X) ≃ (X × X × X) ↦ e.symm t) hcomp

/-- If `r` is a bijective non-degenerate YBE solution, then `flipSol er.symm` is also a
non-degenerate YBE solution. -/
theorem isNondegenerateYBESolution_flipSol_equivSymm {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    IsNondegenerateYBESolution (flipSol ((Equiv.ofBijective r hbij).symm : X × X → X × X)) := by
  have hl0 : IsLeftNondegenerate r := hnd.2.1
  have hr0 : IsRightNondegenerate r := hnd.2.2
  let er := Equiv.ofBijective r hbij
  have hys : IsYBESolution (flipSol (er.symm : X × X → X × X)) :=
    (isYBESolution_flipSol_iff _).mpr (isYBESolution_equivSymm hnd.1 hbij)
  have hl : IsLeftNondegenerate (flipSol (er.symm : X × X → X × X)) := fun x ↦ by
    have hfun : ybeLeft (flipSol (er.symm : X × X → X × X)) x =
        (fun z ↦ rightDerivedInvOp hr0 hbij z x) ∘ ybeRight r x := by
      funext y
      rw [Function.comp_apply, rightDerivedInvOp_def, ybeRightEquiv_symm_ybeRight]
      rfl
    have hinvBij : Function.Bijective (fun z ↦ rightDerivedInvOp hr0 hbij z x) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun w ↦ rightDerivedOp hr0 w x,
          fun z ↦ rightDerivedOp_rightDerivedInvOp hr0 hbij z x,
          fun w ↦ rightDerivedInvOp_rightDerivedOp hr0 hbij w x⟩
    rw [hfun]
    exact hinvBij.comp (hr0 x)
  have hr : IsRightNondegenerate (flipSol (er.symm : X × X → X × X)) := fun y ↦ by
    have hfun : ybeRight (flipSol (er.symm : X × X → X × X)) y =
        leftDerivedInvOp hl0 hbij y ∘ ybeLeft r y := by
      funext x
      rw [Function.comp_apply, leftDerivedInvOp_def, ybeLeftEquiv_symm_ybeLeft]
      rfl
    have hinvBij : Function.Bijective (leftDerivedInvOp hl0 hbij y) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨leftDerivedOp hl0 y,
          leftDerivedOp_leftDerivedInvOp hl0 hbij y,
          leftDerivedInvOp_leftDerivedOp hl0 hbij y⟩
    rw [hfun]
    exact hinvBij.comp (hl0 y)
  exact ⟨hys, hl, hr⟩

/-- Left-inverse identity $S(T(x)) = x$ for any bijective non-degenerate Yang--Baxter solution
(`\label{bijnondeg_rack}`). -/
theorem bijStructureS_bijStructureT {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) (x : X) :
    bijStructureS hnd.2.1 (bijStructureT hnd.2.2 x) = x := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let er := Equiv.ofBijective r hbij
  let s := flipSol (er.symm : X × X → X × X)
  have hsnd : IsNondegenerateYBESolution s :=
    isNondegenerateYBESolution_flipSol_equivSymm hnd hbij
  have hsl : IsLeftNondegenerate s := hsnd.2.1
  have hsr : IsRightNondegenerate s := hsnd.2.2
  have hTs : ∀ y : X, bijStructureT hsr y = bijStructureS hl y := fun y ↦ by
    let u := (ybeLeftEquiv hl y).symm y
    have hr_yu : r (y, u) = (y, bijStructureS hl y) :=
      Prod.ext (ybeLeft_ybeLeftEquiv_symm hl y y) (bijStructureS_eq_ybeRight hl y).symm
    have hinv_yu : er.symm (y, bijStructureS hl y) = (y, u) :=
      er.symm_apply_eq.mpr hr_yu.symm
    have hyr : ybeRight s y (bijStructureS hl y) = y := by
      change (er.symm (y, bijStructureS hl y)).1 = y
      rw [hinv_yu]
    exact (eq_bijStructureT_of_ybeRight_eq hsr hyr).symm
  have hSs : bijStructureS hsl x = bijStructureT hr x := by
    let t := bijStructureT hr x
    have hr_tx : r (t, x) = (ybeLeft r t x, x) :=
      Prod.ext rfl (ybeRight_bijStructureT hr x)
    have hinv_tx : er.symm (ybeLeft r t x, x) = (t, x) := er.symm_apply_eq.mpr hr_tx.symm
    have hyl : ybeLeft s x (ybeLeft r t x) = x := by
      change (er.symm (ybeLeft r t x, x)).2 = x
      rw [hinv_tx]
    have hus : (ybeLeftEquiv hsl x).symm x = ybeLeft r t x :=
      (ybeLeftEquiv hsl x).symm_apply_eq.mpr hyl.symm
    rw [bijStructureS_eq_ybeRight hsl x, hus]
    change (er.symm (ybeLeft r t x, x)).1 = t
    rw [hinv_tx]
  calc bijStructureS hnd.2.1 (bijStructureT hnd.2.2 x)
      = bijStructureT hsr (bijStructureT hr x) := (hTs (bijStructureT hr x)).symm
    _ = bijStructureT hsr (bijStructureS hsl x) := congrArg (bijStructureT hsr) hSs.symm
    _ = x := bijStructureT_bijStructureS hsnd x

private lemma ybeRight_ybeLeft_bijStructureT {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (x w : X) :
    ybeRight r (ybeLeft r (bijStructureT hnd.2.2 x) x) w =
      ybeRight r (bijStructureT hnd.2.2 x) w := by
  have hr : IsRightNondegenerate r := hnd.2.2
  apply (hr x).1
  have hy3 := ybe_y3 hnd.1 w (bijStructureT hr x) x
  rw [ybeRight_bijStructureT hr x] at hy3
  exact hy3.symm

private lemma bijStructureT_ybeRight {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (w x : X) :
    bijStructureT hnd.2.2 (ybeRight r w x) =
      ybeRight r (ybeLeft r x w) (bijStructureT hnd.2.2 x) := by
  have hr : IsRightNondegenerate r := hnd.2.2
  have hy3 := ybe_y3 hnd.1 (bijStructureT hr x) x w
  rw [ybeRight_bijStructureT hr x] at hy3
  exact (eq_bijStructureT_of_ybeRight_eq hr hy3.symm).symm

private lemma bijStructureT_ybeLeft {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (u y : X) :
    bijStructureT hnd.2.2 (ybeLeft r u y) =
      ybeLeft r ((ybeRightEquiv hnd.2.2 (bijStructureT hnd.2.2 y)).symm u)
        (bijStructureT hnd.2.2 y) := by
  have hr : IsRightNondegenerate r := hnd.2.2
  let w := (ybeRightEquiv hr (bijStructureT hr y)).symm u
  have hw : ybeRight r (bijStructureT hr y) w = u :=
    ybeRight_ybeRightEquiv_symm hr (bijStructureT hr y) u
  have hy2 := ybe_y2 hnd.1 w (bijStructureT hr y) y
  have hyr : ybeRight r (ybeLeft r (bijStructureT hr y) y) w = ybeRight r (bijStructureT hr y) w :=
    ybeRight_ybeLeft_bijStructureT hnd y w
  rw [ybeRight_bijStructureT hr y, hyr, hw] at hy2
  exact (eq_bijStructureT_of_ybeRight_eq hr hy2.symm).symm

/-- Anti-homomorphism relation $T(x \triangleright_r y) = T(y) \triangleleft_r T(x)$ for any
non-degenerate Yang--Baxter solution (`\label{bijnondeg_rack}`). -/
theorem bijStructureT_leftDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (x y : X) :
    bijStructureT hnd.2.2 (leftDerivedOp hnd.2.1 x y) =
      rightDerivedOp hnd.2.2 (bijStructureT hnd.2.2 y) (bijStructureT hnd.2.2 x) := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let u := (ybeLeftEquiv hl y).symm x
  have hu : ybeLeft r y u = x := ybeLeft_ybeLeftEquiv_symm hl y x
  let z := ybeRight r x (bijStructureT hr y)
  have hTu : bijStructureT hr (ybeRight r u y) = z := by
    have hbt := bijStructureT_ybeRight hnd u y
    change bijStructureT hr (ybeRight r u y) =
      ybeRight r (ybeLeft r y u) (bijStructureT hr y) at hbt
    rw [hbt, hu]
  have hld : leftDerivedOp hl x y = ybeLeft r x (ybeRight r u y) := rfl
  have h1 : bijStructureT hr (leftDerivedOp hl x y) =
      ybeLeft r ((ybeRightEquiv hr z).symm x) z := by
    rw [hld]
    have hbt := bijStructureT_ybeLeft hnd x (ybeRight r u y)
    change bijStructureT hr (ybeLeft r x (ybeRight r u y)) =
      ybeLeft r ((ybeRightEquiv hr (bijStructureT hr (ybeRight r u y))).symm x)
        (bijStructureT hr (ybeRight r u y)) at hbt
    rwa [hTu] at hbt
  have h2 := ybeLeft_eq_rightDerivedOp hr ((ybeRightEquiv hr z).symm x) z
  rw [ybeRight_ybeRightEquiv_symm hr z x] at h2
  have h3 : rightDerivedOp hr z x =
      ybeRight r x (rightDerivedOp hr (bijStructureT hr y) (bijStructureT hr x)) := by
    have hxy := (ybeRight_map_rightDerivedOp (isRightNondegenerateYBESolution_of_nondeg hnd) x
      (bijStructureT hr y) (bijStructureT hr x)).symm
    change rightDerivedOp hr z (ybeRight r x (bijStructureT hr x)) =
      ybeRight r x (rightDerivedOp hr (bijStructureT hr y) (bijStructureT hr x)) at hxy
    rwa [ybeRight_bijStructureT hr x] at hxy
  have h4 : (ybeRightEquiv hr x).symm
      (ybeRight r x (rightDerivedOp hr (bijStructureT hr y) (bijStructureT hr x))) =
      rightDerivedOp hr (bijStructureT hr y) (bijStructureT hr x) :=
    ybeRightEquiv_symm_ybeRight hr x _
  exact h1.trans (h2.trans ((congrArg (ybeRightEquiv hr x).symm h3).trans h4))

/-- The canonical anti-isomorphism $T : (X, \triangleright_r) \simeq (X, \triangleleft_r)$
between the left and right derived racks of a bijective non-degenerate solution
(`\label{bijnondeg_rack}`). -/
noncomputable def leftDerivedRackAntiEquiv {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij) where
  toFun x := RightDerivedRack.ofVal (bijStructureT hnd.2.2 x.val)
  invFun y := LeftDerivedRack.ofVal (bijStructureS hnd.2.1 y.val)
  left_inv x := LeftDerivedRack.ext (bijStructureS_bijStructureT hnd hbij x.val)
  right_inv y := RightDerivedRack.ext (bijStructureT_bijStructureS hnd y.val)
  map_act_anti' {x y} := RightDerivedRack.ext (bijStructureT_leftDerivedOp hnd x.val y.val)

lemma leftDerivedRackAntiEquiv_def {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) :
    (leftDerivedRackAntiEquiv hnd hbij :
        LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij →
          RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij) =
      fun x ↦ RightDerivedRack.ofVal (bijStructureT hnd.2.2 x.val) := rfl

@[simp, grind =] lemma leftDerivedRackAntiEquiv_val {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (x : LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij) :
    (leftDerivedRackAntiEquiv hnd hbij x).val = bijStructureT hnd.2.2 x.val := rfl

@[simp, grind =] lemma leftDerivedRackAntiEquiv_symm_val {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (y : RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij) :
    ((leftDerivedRackAntiEquiv hnd hbij :
        LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij ≃
          RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij).symm y).val =
      bijStructureS hnd.2.1 y.val := rfl

/-- Equivalent conjugation form $L_x = T^{-1} R_{T(x)} T$ of `\label{bijnondeg_rack}`. -/
theorem leftDerivedOp_eq_bijStructureS_rightDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r) (x y : X) :
    leftDerivedOp hnd.2.1 x y =
      bijStructureS hnd.2.1
        (rightDerivedOp hnd.2.2 (bijStructureT hnd.2.2 y) (bijStructureT hnd.2.2 x)) := by
  rw [← bijStructureT_leftDerivedOp hnd x y, bijStructureS_bijStructureT hnd hbij]

/-- If `(X, r)` is a non-degenerate square-free solution (`IsDiagonal r`), then $T = \mathrm{id}_X$
(Section 4 Remark). -/
theorem bijStructureT_eq_id_of_isDiagonal {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) (hdiag : IsDiagonal r) :
    bijStructureT hr = id := by
  funext x
  have hrx : ybeRight r x x = x := congrArg Prod.snd (hdiag x)
  exact (eq_bijStructureT_of_ybeRight_eq hr hrx).symm

/-- If `(X, r)` is a non-degenerate square-free solution (`IsDiagonal r`), then
$\triangleright_r = \triangleleft_r^{\mathrm{op}}$ (Section 4 Remark). -/
theorem leftDerivedOp_eq_rightDerivedOp_flip_of_isDiagonal {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hdiag : IsDiagonal r) (x y : X) :
    leftDerivedOp hnd.2.1 x y = rightDerivedOp hnd.2.2 y x := by
  have hT := bijStructureT_eq_id_of_isDiagonal hnd.2.2 hdiag
  have h := bijStructureT_leftDerivedOp hnd x y
  simpa only [hT, id_eq] using h

/-- Converse failure for the square-free remark: the non-trivial involutive Lyubashenko solution
on `Bool` determined by `Equiv.swap false true` satisfies
$\triangleright_r = \triangleleft_r^{\mathrm{op}}$ while failing square-freeness
(`¬ IsDiagonal r`). -/
theorem lyubashenko_bool_swap_derived_eq_not_isDiagonal :
    let σ : Equiv.Perm Bool := Equiv.swap false true
    let r : Bool × Bool → Bool × Bool := lyubashenkoSol (σ : Bool → Bool) σ
    ∃ (hnd : IsNondegenerateYBESolution r),
      Function.Bijective r ∧
      (∀ x y : Bool, leftDerivedOp hnd.2.1 x y = rightDerivedOp hnd.2.2 y x) ∧
      ¬ IsDiagonal r ∧
      r ≠ Prod.swap := by
  let σ : Equiv.Perm Bool := Equiv.swap false true
  let r : Bool × Bool → Bool × Bool := lyubashenkoSol (σ : Bool → Bool) σ
  have hinv : IsInvolutiveYBESolution r := by
    have hσ : (σ⁻¹ : Equiv.Perm Bool) = σ := by decide
    simpa only [r, hσ] using isInvolutiveYBESolution_lyubashenkoSol_inv σ
  have hnd : IsNondegenerateYBESolution r :=
    isNondegenerateYBESolution_lyubashenkoSol (by decide : σ * σ = σ * σ)
  refine ⟨hnd, bijective_lyubashenkoSol σ σ, fun x y ↦ ?_, fun hd ↦ ?_, fun hs ↦ ?_⟩
  · rw [leftDerivedOp_eq_of_involutive hinv hnd.2.1, rightDerivedOp_eq_of_involutive hinv hnd.2.2]
  · exact absurd (hd false) (by decide)
  · exact absurd (congrFun hs (false, false)) (by decide)

/-- Two solutions of derived type `(X, leftShelfSol X)` and `(Y, rightShelfSol Y)` are isomorphic
iff `X ≃ Y` and both shelves are trivial (`L_a = id` and `R_u = id`) (Section 4 Remark). -/
theorem nonempty_solEquiv_leftShelfSol_rightShelfSol_iff (X Y : Type*)
    [Shelf X] [RightShelf Y] :
    Nonempty (SolEquiv (leftShelfSol X) (rightShelfSol Y)) ↔
      Nonempty (X ≃ Y) ∧ (∀ a x : X, a ◃ x = x) ∧ (∀ u y : Y, y ◁ u = y) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨e.toEquiv⟩, fun a x ↦ ?_, fun u y ↦ ?_⟩
    · have hsnd := congrArg Prod.snd (e.map_pair x a)
      simp only [rightShelfSol_apply, leftShelfSol_apply] at hsnd
      exact (e.injective hsnd).symm
    · have hfst := congrArg Prod.fst (e.map_pair (e.toEquiv.symm u) (e.toEquiv.symm y))
      simp only [rightShelfSol_apply, leftShelfSol_apply] at hfst
      have h1 : e (e.toEquiv.symm y) = y := e.toEquiv.apply_symm_apply y
      have h2 : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
      rw [h1, h2] at hfst
      exact hfst
  · rintro ⟨⟨e⟩, hX, hY⟩
    refine ⟨⟨e, fun x y ↦ ?_⟩⟩
    change (e y ◁ e x, e x) = (e y, e (y ◃ x))
    rw [hY (e x) (e y), hX y x]

/-- In particular, `(X, leftShelfSol X)` and `(Y, rightShelfSol Y)` can only be isomorphic when both
solutions are involutive (`Prod.swap`) (Section 4 Remark). -/
theorem isInvolutiveYBESolution_of_nonempty_solEquiv_leftShelfSol_rightShelfSol
    {X Y : Type*} [Shelf X] [RightShelf Y]
    (h : Nonempty (SolEquiv (leftShelfSol X) (rightShelfSol Y))) :
    IsInvolutiveYBESolution (leftShelfSol X) ∧ IsInvolutiveYBESolution (rightShelfSol Y) := by
  obtain ⟨_, hX, hY⟩ := (nonempty_solEquiv_leftShelfSol_rightShelfSol_iff X Y).mp h
  have hl : leftShelfSol X = Prod.swap := funext fun ⟨x, y⟩ ↦ by simp [leftShelfSol_apply, hX y x]
  have hr : rightShelfSol Y = Prod.swap := funext fun ⟨x, y⟩ ↦ by simp [rightShelfSol_apply, hY x y]
  rw [hl, hr]
  exact ⟨isInvolutiveYBESolution_swap, isInvolutiveYBESolution_swap⟩

end BijectiveDerivedRack

/-! ### Reflection Equivalences via Anti-Isomorphisms (`prop:refl-bnsol` and Remarks) -/

section BijectiveReflections

private noncomputable def antiEquivToEquiv {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) : X ≃ X :=
  (LeftDerivedRack.equiv (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij).symm.trans
    (F.toEquiv.trans (RightDerivedRack.equiv (isRightNondegenerateYBESolution_of_nondeg hnd) hbij))

private lemma antiEquivToEquiv_leftDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij))
    {hl : IsLeftNondegenerate r} {hr : IsRightNondegenerate r} (x y : X) :
    antiEquivToEquiv hnd hbij F (leftDerivedOp hl x y) =
      rightDerivedOp hr (antiEquivToEquiv hnd hbij F y) (antiEquivToEquiv hnd hbij F x) :=
  congrArg RightDerivedRack.val
    (F.map_act_anti (LeftDerivedRack.ofVal x) (LeftDerivedRack.ofVal y))

private lemma antiEquivToEquiv_symm_rightDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij))
    {hl : IsLeftNondegenerate r} {hr : IsRightNondegenerate r} (x y : X) :
    (antiEquivToEquiv hnd hbij F).symm (rightDerivedOp hr x y) =
      leftDerivedOp hl
        ((antiEquivToEquiv hnd hbij F).symm y) ((antiEquivToEquiv hnd hbij F).symm x) :=
  congrArg LeftDerivedRack.val
    (F.symm_map_actR_anti (RightDerivedRack.ofVal x) (RightDerivedRack.ofVal y))

/-- Conjugation formula $L_x = F^{-1} R_{F(x)} F$ for any anti-isomorphism $F$ from `(X, ▷_r)` to
`(X, ◁_r)` (Section 4, preceding `\label{prop:refl-bnsol}`). -/
theorem leftDerivedOp_eq_antiEquiv_symm_rightDerivedOp {X : Type*} {r : X × X → X × X}
    {hnd : IsNondegenerateYBESolution r} {hbij : Function.Bijective r}
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) (x y : X) :
    leftDerivedOp hnd.2.1 x y =
      (F.toEquiv.symm (RightDerivedRack.ofVal
        (rightDerivedOp hnd.2.2 (F (LeftDerivedRack.ofVal y)).val
          (F (LeftDerivedRack.ofVal x)).val))).val := by
  have h := F.symm_apply_apply (LeftDerivedRack.ofVal x ◃ LeftDerivedRack.ofVal y)
  rw [F.map_act_anti] at h
  exact (congrArg LeftDerivedRack.val h).symm

/-- Dual conjugation formula $R_x = F L_{F^{-1}(x)} F^{-1}$ for any anti-isomorphism $F$ from
`(X, ▷_r)` to `(X, ◁_r)`. -/
theorem rightDerivedOp_eq_antiEquiv_leftDerivedOp {X : Type*} {r : X × X → X × X}
    {hnd : IsNondegenerateYBESolution r} {hbij : Function.Bijective r}
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) (x y : X) :
    rightDerivedOp hnd.2.2 x y =
      (F (LeftDerivedRack.ofVal
        (leftDerivedOp hnd.2.1 (F.toEquiv.symm (RightDerivedRack.ofVal y)).val
          (F.toEquiv.symm (RightDerivedRack.ofVal x)).val))).val := by
  have h := F.apply_symm_apply (RightDerivedRack.ofVal x ◁ RightDerivedRack.ofVal y)
  rw [F.symm_map_actR_anti] at h
  exact (congrArg RightDerivedRack.val h).symm

/-- Equivalence between the `(X, ▷_r)` and `(X, ◁_r)` conditions in part 1 of
`\label{prop:refl-bnsol}`. -/
theorem leftDerivedOp_hom_iff_antiEquiv_rightDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) (κ : X → X) :
    let ω := fun x ↦ (F (LeftDerivedRack.ofVal
      (κ ((F.toEquiv.symm (RightDerivedRack.ofVal x)).val)))).val
    ((∀ x y : X, κ (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 (κ x) (κ y)) ∧
      (∀ x y : X, κ (leftDerivedOp hnd.2.1 x y) = κ (leftDerivedOp hnd.2.1 (κ x) y))) ↔
    ((∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = rightDerivedOp hnd.2.2 (ω y) (ω x)) ∧
      (∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = ω (rightDerivedOp hnd.2.2 y (ω x)))) := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let eF := antiEquivToEquiv hnd hbij F
  let ω := fun x ↦ eF (κ (eF.symm x))
  have hL : ∀ a b, eF (leftDerivedOp hl a b) = rightDerivedOp hr (eF b) (eF a) :=
    antiEquivToEquiv_leftDerivedOp hnd hbij F
  have hR : ∀ a b, eF.symm (rightDerivedOp hr a b) = leftDerivedOp hl (eF.symm b) (eF.symm a) :=
    antiEquivToEquiv_symm_rightDerivedOp hnd hbij F
  change ((∀ x y, κ (leftDerivedOp hl x y) = leftDerivedOp hl (κ x) (κ y)) ∧
      (∀ x y, κ (leftDerivedOp hl x y) = κ (leftDerivedOp hl (κ x) y))) ↔
    ((∀ x y, ω (rightDerivedOp hr y x) = rightDerivedOp hr (ω y) (ω x)) ∧
      (∀ x y, ω (rightDerivedOp hr y x) = ω (rightDerivedOp hr y (ω x))))
  refine and_congr ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · calc eF (κ (eF.symm (rightDerivedOp hr y x)))
        = eF (κ (leftDerivedOp hl (eF.symm x) (eF.symm y))) := by rw [hR]
      _ = eF (leftDerivedOp hl (κ (eF.symm x)) (κ (eF.symm y))) := by rw [h]
      _ = rightDerivedOp hr (eF (κ (eF.symm y))) (eF (κ (eF.symm x))) := hL _ _
  · calc κ (leftDerivedOp hl x y)
        = eF.symm (eF (κ (eF.symm (eF (leftDerivedOp hl x y))))) := by
          simp only [Equiv.symm_apply_apply]
      _ = eF.symm (eF (κ (eF.symm (rightDerivedOp hr (eF y) (eF x))))) := by rw [hL]
      _ = eF.symm (rightDerivedOp hr (eF (κ (eF.symm (eF y)))) (eF (κ (eF.symm (eF x))))) :=
          congrArg eF.symm (h (eF x) (eF y))
      _ = leftDerivedOp hl (eF.symm (eF (κ (eF.symm (eF x)))))
            (eF.symm (eF (κ (eF.symm (eF y))))) := hR _ _
      _ = leftDerivedOp hl (κ x) (κ y) := by simp only [Equiv.symm_apply_apply]
  · calc eF (κ (eF.symm (rightDerivedOp hr y x)))
        = eF (κ (leftDerivedOp hl (eF.symm x) (eF.symm y))) := by rw [hR]
      _ = eF (κ (leftDerivedOp hl (κ (eF.symm x)) (eF.symm y))) := by rw [h]
      _ = eF (κ (eF.symm (eF (leftDerivedOp hl (κ (eF.symm x)) (eF.symm y))))) := by
          simp only [Equiv.symm_apply_apply]
      _ = eF (κ (eF.symm (rightDerivedOp hr (eF (eF.symm y)) (eF (κ (eF.symm x)))))) := by
          rw [hL]
      _ = eF (κ (eF.symm (rightDerivedOp hr y (eF (κ (eF.symm x)))))) := by
          rw [Equiv.apply_symm_apply]
  · calc κ (leftDerivedOp hl x y)
        = eF.symm (eF (κ (eF.symm (eF (leftDerivedOp hl x y))))) := by
          simp only [Equiv.symm_apply_apply]
      _ = eF.symm (eF (κ (eF.symm (rightDerivedOp hr (eF y) (eF x))))) := by rw [hL]
      _ = eF.symm (eF (κ (eF.symm (rightDerivedOp hr (eF y) (eF (κ (eF.symm (eF x)))))))) :=
          congrArg eF.symm (h (eF x) (eF y))
      _ = eF.symm (eF (κ (leftDerivedOp hl (eF.symm (eF (κ (eF.symm (eF x)))))
            (eF.symm (eF y))))) := by rw [hR]
      _ = κ (leftDerivedOp hl (κ x) y) := by simp only [Equiv.symm_apply_apply]

/-- Right-derived characterization of $\lambda$-centralizing reflections via any anti-isomorphism
$F$ (`\label{prop:refl-bnsol}`, part 1). -/
theorem isReflection_iff_antiEquiv_rightDerivedOp_of_isLambdaCentralizing {X : Type*}
    {r : X × X → X × X} (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hlam : IsLambdaCentralizing r κ)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) :
    let ω := fun x ↦ (F (LeftDerivedRack.ofVal
      (κ ((F.toEquiv.symm (RightDerivedRack.ofVal x)).val)))).val
    IsReflection r κ ↔
      (∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = rightDerivedOp hnd.2.2 (ω y) (ω x)) ∧
      (∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = ω (rightDerivedOp hnd.2.2 y (ω x))) :=
  (isReflection_iff_leftDerivedOp_hom_of_bijective
    (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij hlam).trans
    (leftDerivedOp_hom_iff_antiEquiv_rightDerivedOp hnd hbij F κ)

/-- Three-way `List.TFAE` formulation of `\label{prop:refl-bnsol}`, part 1. -/
theorem isReflection_leftDerived_rightDerived_tfae {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hlam : IsLambdaCentralizing r κ)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) :
    let ω := fun x ↦ (F (LeftDerivedRack.ofVal
      (κ ((F.toEquiv.symm (RightDerivedRack.ofVal x)).val)))).val
    List.TFAE
      [IsReflection r κ,
       (∀ x y : X, κ (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 (κ x) (κ y)) ∧
         (∀ x y : X, κ (leftDerivedOp hnd.2.1 x y) = κ (leftDerivedOp hnd.2.1 (κ x) y)),
       (∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = rightDerivedOp hnd.2.2 (ω y) (ω x)) ∧
         (∀ x y : X, ω (rightDerivedOp hnd.2.2 y x) = ω (rightDerivedOp hnd.2.2 y (ω x)))] := by
  tfae_have 1 ↔ 2 := isReflection_iff_leftDerivedOp_hom_of_bijective
    (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij hlam
  tfae_have 2 ↔ 3 := leftDerivedOp_hom_iff_antiEquiv_rightDerivedOp hnd hbij F κ
  tfae_finish

/-- Equivalence between commutation with all $R_x$ and commutation of
$\bar{\omega} = F^{-1} \kappa F$ with all $L_x$ (`\label{prop:refl-bnsol}`, part 2). -/
theorem comm_rightDerivedOp_iff_comm_antiEquiv_leftDerivedOp {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) (κ : X → X) :
    let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
      (κ (F (LeftDerivedRack.ofVal x)).val))).val
    (∀ x y : X, κ (rightDerivedOp hnd.2.2 y x) = rightDerivedOp hnd.2.2 (κ y) x) ↔
      (∀ x y : X, ωbar (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 x (ωbar y)) := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let eF := antiEquivToEquiv hnd hbij F
  let ωbar := fun x ↦ eF.symm (κ (eF x))
  have hL : ∀ a b, eF (leftDerivedOp hl a b) = rightDerivedOp hr (eF b) (eF a) :=
    antiEquivToEquiv_leftDerivedOp hnd hbij F
  have hR : ∀ a b, eF.symm (rightDerivedOp hr a b) = leftDerivedOp hl (eF.symm b) (eF.symm a) :=
    antiEquivToEquiv_symm_rightDerivedOp hnd hbij F
  change (∀ x y, κ (rightDerivedOp hr y x) = rightDerivedOp hr (κ y) x) ↔
    (∀ x y, ωbar (leftDerivedOp hl x y) = leftDerivedOp hl x (ωbar y))
  constructor
  · intro h x y
    calc eF.symm (κ (eF (leftDerivedOp hl x y)))
        = eF.symm (κ (rightDerivedOp hr (eF y) (eF x))) := by rw [hL]
      _ = eF.symm (rightDerivedOp hr (κ (eF y)) (eF x)) := by rw [h]
      _ = leftDerivedOp hl (eF.symm (eF x)) (eF.symm (κ (eF y))) := hR _ _
      _ = leftDerivedOp hl x (eF.symm (κ (eF y))) := by rw [Equiv.symm_apply_apply]
  · intro h x y
    calc κ (rightDerivedOp hr y x)
        = eF (eF.symm (κ (eF (eF.symm (rightDerivedOp hr y x))))) := by
          simp only [Equiv.apply_symm_apply]
      _ = eF (eF.symm (κ (eF (leftDerivedOp hl (eF.symm x) (eF.symm y))))) := by rw [hR]
      _ = eF (leftDerivedOp hl (eF.symm x) (eF.symm (κ (eF (eF.symm y))))) :=
          congrArg eF (h (eF.symm x) (eF.symm y))
      _ = rightDerivedOp hr (eF (eF.symm (κ (eF (eF.symm y))))) (eF (eF.symm x)) := hL _ _
      _ = rightDerivedOp hr (κ y) x := by simp only [Equiv.apply_symm_apply]

private lemma derivedT_rightDerivedOp_iff_antiEquiv {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) (κ : X → X) :
    let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
      (κ (F (LeftDerivedRack.ofVal x)).val))).val
    (∀ x y : X, rightDerivedOp hnd.2.2 (κ x) (κ y) = rightDerivedOp hnd.2.2 (κ x) y) ↔
      (∀ x y : X, leftDerivedOp hnd.2.1 (ωbar x) (ωbar y) = leftDerivedOp hnd.2.1 x (ωbar y)) := by
  have hl : IsLeftNondegenerate r := hnd.2.1
  have hr : IsRightNondegenerate r := hnd.2.2
  let eF := antiEquivToEquiv hnd hbij F
  let ωbar := fun x ↦ eF.symm (κ (eF x))
  have hL : ∀ a b, eF (leftDerivedOp hl a b) = rightDerivedOp hr (eF b) (eF a) :=
    antiEquivToEquiv_leftDerivedOp hnd hbij F
  have hR : ∀ a b, eF.symm (rightDerivedOp hr a b) = leftDerivedOp hl (eF.symm b) (eF.symm a) :=
    antiEquivToEquiv_symm_rightDerivedOp hnd hbij F
  change (∀ x y, rightDerivedOp hr (κ x) (κ y) = rightDerivedOp hr (κ x) y) ↔
    (∀ x y, leftDerivedOp hl (ωbar x) (ωbar y) = leftDerivedOp hl x (ωbar y))
  constructor
  · intro h x y
    calc leftDerivedOp hl (eF.symm (κ (eF x))) (eF.symm (κ (eF y)))
        = eF.symm (rightDerivedOp hr (κ (eF y)) (κ (eF x))) := (hR _ _).symm
      _ = eF.symm (rightDerivedOp hr (κ (eF y)) (eF x)) := congrArg eF.symm (h (eF y) (eF x))
      _ = leftDerivedOp hl (eF.symm (eF x)) (eF.symm (κ (eF y))) := hR _ _
      _ = leftDerivedOp hl x (eF.symm (κ (eF y))) := by rw [Equiv.symm_apply_apply]
  · intro h x y
    calc rightDerivedOp hr (κ x) (κ y)
        = rightDerivedOp hr (eF (eF.symm (κ (eF (eF.symm x)))))
            (eF (eF.symm (κ (eF (eF.symm y))))) := by simp only [Equiv.apply_symm_apply]
      _ = eF (leftDerivedOp hl (eF.symm (κ (eF (eF.symm y))))
            (eF.symm (κ (eF (eF.symm x))))) := (hL _ _).symm
      _ = eF (leftDerivedOp hl (eF.symm y) (eF.symm (κ (eF (eF.symm x))))) :=
          congrArg eF (h (eF.symm y) (eF.symm x))
      _ = rightDerivedOp hr (eF (eF.symm (κ (eF (eF.symm x))))) (eF (eF.symm y)) := hL _ _
      _ = rightDerivedOp hr (κ x) y := by simp only [Equiv.apply_symm_apply]

/-- Forward implication of `\label{prop:refl-bnsol}`, part 2: every $\rho$-invariant reflection
commutes with all $R_x$, and $\bar{\omega} = F^{-1} \kappa F$ commutes with all $L_x$. -/
theorem isReflection_rnd_and_antiEquiv_forward {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ) (hκ : IsReflection r κ)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) :
    let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
      (κ (F (LeftDerivedRack.ofVal x)).val))).val
    (∀ x y : X, κ (rightDerivedOp hnd.2.2 y x) = rightDerivedOp hnd.2.2 (κ y) x) ∧
      (∀ x y : X, ωbar (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 x (ωbar y)) := by
  have hcomm :=
    (isReflection_rnd_forward (isRightNondegenerateYBESolution_of_nondeg hnd) hrho hκ).1
  exact ⟨hcomm, (comm_rightDerivedOp_iff_comm_antiEquiv_leftDerivedOp hnd hbij F κ).mp hcomm⟩

/-- Sharp repaired characterization of `\label{prop:refl-bnsol}`, part 2 in terms of
$\bar{\omega} = F^{-1} \kappa F$ on `(X, ▷_r)` (including the derived `(T)` condition). -/
theorem isReflection_iff_antiEquiv_leftDerivedOp_of_isRhoInvariant {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrho : IsRhoInvariant r κ)
    (F : ShelfAntiEquiv (LeftDerivedRack (isLeftNondegenerateYBESolution_of_nondeg hnd) hbij)
      (RightDerivedRack (isRightNondegenerateYBESolution_of_nondeg hnd) hbij)) :
    let ωbar := fun x ↦ (F.toEquiv.symm (RightDerivedRack.ofVal
      (κ (F (LeftDerivedRack.ofVal x)).val))).val
    IsReflection r κ ↔
      (∀ x y : X, ωbar (leftDerivedOp hnd.2.1 x y) = leftDerivedOp hnd.2.1 x (ωbar y)) ∧
      (∀ x y : X, leftDerivedOp hnd.2.1 (ωbar x) (ωbar y) = leftDerivedOp hnd.2.1 x (ωbar y)) := by
  rw [isReflection_iff_comm_and_rightDerivedOp_of_bijective
    (isRightNondegenerateYBESolution_of_nondeg hnd) hbij hrho]
  exact and_congr
    (Iff.trans ⟨fun h x y ↦ congrFun (h x) y, fun h x ↦ funext fun y ↦ h x y⟩
      (comm_rightDerivedOp_iff_comm_antiEquiv_leftDerivedOp hnd hbij F κ))
    (derivedT_rightDerivedOp_iff_antiEquiv hnd hbij F κ)

/-- For a left rack `R`, the right derived operation of `leftShelfSol R` is `y ◃ x`
(Section 4 Remark following `\label{prop:refl-bnsol}`). -/
theorem rightDerivedOp_leftShelfSol (R : Type*) [Rack R] (x y : R) :
    rightDerivedOp (isNondegenerateYBESolution_leftShelfSol R).2.2 x y = y ◃ x := by
  change ybeRight (leftShelfSol R) y
    (ybeLeft (leftShelfSol R) ((ybeRightEquiv _ x).symm y) x) = y ◃ x
  rfl

/-- For a left rack `R`, the right derived solution of `leftShelfSol R` sends `(x, y)` to
`(x ◃ y, x)`. -/
theorem rightDerivedSol_leftShelfSol (R : Type*) [Rack R] (x y : R) :
    rightDerivedSol (isNondegenerateYBESolution_leftShelfSol R).2.2 (x, y) = (x ◃ y, x) := by
  change (rightDerivedOp (isNondegenerateYBESolution_leftShelfSol R).2.2 y x, x) = (x ◃ y, x)
  rw [rightDerivedOp_leftShelfSol]

/-- For a left rack `R`, the structure map $T(x) = x \triangleright^{-1} x$ from
`\label{bijnondeg_rack}` for `leftShelfSol R` is an automorphism of `(R, ◃)`
(Section 4 Remark). -/
noncomputable def leftShelfSolStructureAut (R : Type*) [Rack R] : R ≃◃ R where
  toFun := bijStructureT (isNondegenerateYBESolution_leftShelfSol R).2.2
  invFun := bijStructureS (isNondegenerateYBESolution_leftShelfSol R).2.1
  left_inv x := bijStructureS_bijStructureT (isNondegenerateYBESolution_leftShelfSol R)
    (bijective_leftShelfSol R) x
  right_inv x := bijStructureT_bijStructureS (isNondegenerateYBESolution_leftShelfSol R) x
  map_act' {x y} := by
    have h := bijStructureT_leftDerivedOp (isNondegenerateYBESolution_leftShelfSol R) x y
    simpa only [leftDerivedOp_leftShelfSol, rightDerivedOp_leftShelfSol] using h

lemma leftShelfSolStructureAut_def (R : Type*) [Rack R] :
    (leftShelfSolStructureAut R : R → R) =
      bijStructureT (isNondegenerateYBESolution_leftShelfSol R).2.2 := rfl

@[simp, grind =] lemma leftShelfSolStructureAut_apply (R : Type*) [Rack R] (x : R) :
    leftShelfSolStructureAut R x = x ◃⁻¹ x := by
  have hr : IsRightNondegenerate (leftShelfSol R) := (isNondegenerateYBESolution_leftShelfSol R).2.2
  change (ybeRightEquiv hr x).symm x = x ◃⁻¹ x
  apply (ybeRightEquiv hr x).injective
  rw [Equiv.apply_symm_apply]
  exact (Rack.act_invAct_eq x x).symm

@[simp, grind =] lemma leftShelfSolStructureAut_symm_apply (R : Type*) [Rack R] (x : R) :
    (leftShelfSolStructureAut R).symm x = x ◃ x := by
  have hl : IsLeftNondegenerate (leftShelfSol R) := (isNondegenerateYBESolution_leftShelfSol R).2.1
  change bijStructureS hl x = x ◃ x
  rw [bijStructureS_apply, leftDerivedOp_leftShelfSol]
  exact (ybeLeftEquiv hl x).symm_apply_eq.mpr rfl

/-- Canonical group isomorphism
$\mathrm{Aut}(R, r_\triangleright) \simeq \mathrm{Aut}(R, \triangleright)$
for any left rack `R` (Section 4 Remark). -/
def solAutLeftShelfSolMulEquiv (R : Type*) [Rack R] :
    SolAut (leftShelfSol R) ≃* (R ≃◃ R) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_act' := fun {x y} ↦ by
        have hsnd := congrArg Prod.snd (φ.map_pair y x)
        simp only [leftShelfSol_apply] at hsnd
        exact hsnd.symm }
  invFun φ :=
    { toEquiv := φ.toEquiv
      map_sol := fun x y ↦ Prod.ext rfl (φ.map_act y x).symm }
  left_inv _ := SolEquiv.ext fun _ ↦ rfl
  right_inv _ := ShelfEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := ShelfEquiv.ext fun _ ↦ rfl

lemma solAutLeftShelfSolMulEquiv_def (R : Type*) [Rack R] (φ : SolAut (leftShelfSol R)) :
    (solAutLeftShelfSolMulEquiv R φ : R → R) = φ :=
  funext fun _ ↦ rfl

@[simp, grind =] lemma solAutLeftShelfSolMulEquiv_apply (R : Type*) [Rack R]
    (φ : SolAut (leftShelfSol R)) (x : R) :
    solAutLeftShelfSolMulEquiv R φ x = φ x := by
  rfl

@[simp, grind =] lemma solAutLeftShelfSolMulEquiv_symm_apply (R : Type*) [Rack R]
    (φ : R ≃◃ R) (x : R) :
    (solAutLeftShelfSolMulEquiv R).symm φ x = φ x := by
  rfl

private lemma ybeRightEquiv_symm_comm_of_isRhoCentralizing {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) {κ : X → X} (hrc : IsRhoCentralizing r κ) (b x : X) :
    (ybeRightEquiv hr b).symm (κ x) = κ ((ybeRightEquiv hr b).symm x) := by
  apply (ybeRightEquiv hr b).injective
  simp only [ybeRightEquiv_apply]
  rw [ybeRight_ybeRightEquiv_symm, hrc b ((ybeRightEquiv hr b).symm x), ybeRight_ybeRightEquiv_symm]

/-- Under $\rho$-centralizing and $\rho$-invariance of $\kappa$, $\lambda$-centralizing is
equivalent to commutation with all right derived multiplications $R_x$
(`\label{rem:maps-lambda-rho-cent-inv}`). -/
theorem isLambdaCentralizing_iff_comm_rightDerivedOp_of_rho {X : Type*} {r : X × X → X × X}
    (hr : IsRightNondegenerate r) {κ : X → X}
    (hrc : IsRhoCentralizing r κ) (hri : IsRhoInvariant r κ) :
    IsLambdaCentralizing r κ ↔
      ∀ x y : X, κ (rightDerivedOp hr y x) = rightDerivedOp hr (κ y) x := by
  constructor
  · intro hlc x y
    have heq : ybeRightEquiv hr (κ y) = ybeRightEquiv hr y :=
      Equiv.ext fun z ↦ (isRhoInvariant_iff r κ).mp hri y z
    rw [rightDerivedOp_def, rightDerivedOp_def, heq, ← hrc x,
      ← (isLambdaCentralizing_iff r κ).mp hlc]
  · intro hcomm x y
    calc ybeLeft r x (κ y)
        = (ybeRightEquiv hr (ybeRight r (κ y) x)).symm
            (rightDerivedOp hr (κ y) (ybeRight r (κ y) x)) :=
          ybeLeft_eq_rightDerivedOp hr x (κ y)
      _ = (ybeRightEquiv hr (ybeRight r y x)).symm
            (rightDerivedOp hr (κ y) (ybeRight r y x)) := by
          rw [(isRhoInvariant_iff r κ).mp hri y x]
      _ = (ybeRightEquiv hr (ybeRight r y x)).symm
            (κ (rightDerivedOp hr y (ybeRight r y x))) := by
          rw [hcomm (ybeRight r y x) y]
      _ = κ ((ybeRightEquiv hr (ybeRight r y x)).symm
            (rightDerivedOp hr y (ybeRight r y x))) :=
          ybeRightEquiv_symm_comm_of_isRhoCentralizing hr hrc _ _
      _ = κ (ybeLeft r x y) := by
          rw [← ybeLeft_eq_rightDerivedOp hr x y]

/-- Forward implication of `\label{rem:maps-lambda-rho-cent-inv}`: for a bijective non-degenerate
solution, every $\rho$-centralizing $\rho$-invariant reflection is $\lambda$-centralizing. -/
theorem isLambdaCentralizing_of_isReflection_of_rho {X : Type*} {r : X × X → X × X}
    (hnd : IsNondegenerateYBESolution r) {κ : X → X}
    (hrc : IsRhoCentralizing r κ) (hri : IsRhoInvariant r κ) (hκ : IsReflection r κ) :
    IsLambdaCentralizing r κ :=
  (isLambdaCentralizing_iff_comm_rightDerivedOp_of_rho hnd.2.2 hrc hri).mpr
    (isReflection_rnd_forward (isRightNondegenerateYBESolution_of_nondeg hnd) hri hκ).1

/-- Sharp repaired characterization for `\label{rem:maps-lambda-rho-cent-inv}`: for a bijective
non-degenerate solution and a $\rho$-centralizing $\rho$-invariant map $\kappa$, $\kappa$ is a
reflection iff $\kappa$ is $\lambda$-centralizing and satisfies the derived `(T)` condition
$R_{\kappa x}(\kappa y) = R_{\kappa x}(y)$. -/
theorem isReflection_iff_isLambdaCentralizing_and_rightDerivedOp_of_rho {X : Type*}
    {r : X × X → X × X} (hnd : IsNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hrc : IsRhoCentralizing r κ) (hri : IsRhoInvariant r κ) :
    IsReflection r κ ↔
      IsLambdaCentralizing r κ ∧
        ∀ x y : X, rightDerivedOp hnd.2.2 (κ x) (κ y) = rightDerivedOp hnd.2.2 (κ x) y := by
  rw [isReflection_iff_comm_and_rightDerivedOp_of_bijective
      (isRightNondegenerateYBESolution_of_nondeg hnd) hbij hri,
    isLambdaCentralizing_iff_comm_rightDerivedOp_of_rho hnd.2.2 hrc hri]
  exact and_congr ⟨fun h x y ↦ congrFun (h x) y, fun h x ↦ funext fun y ↦ h x y⟩ Iff.rfl

end BijectiveReflections

end Papers.arxiv_2405_19105
