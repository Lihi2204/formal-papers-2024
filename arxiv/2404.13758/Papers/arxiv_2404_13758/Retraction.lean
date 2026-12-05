module

/- Source paper attribution (adapted work):
   Adapted from: Marco Castelli, "On commutative set-theoretic solutions of the
   Pentagon Equation", arXiv:2404.13758 (v1, 2024-04-21),
   https://arxiv.org/abs/2404.13758v1. Copyright (c) 2024 Marco Castelli, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization and adaptations; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2404_13758.SemiRegular

/-!
# Section 3: Retraction of Commutative Non-Degenerate Solutions

This module formalizes Section 3 of Marco Castelli, *On commutative set-theoretic solutions of the
Pentagon Equation* (`arXiv:2404.13758v1`), developing the retraction congruence $\sim$ and quotient
solution $\mathrm{Ret}(S, s)$, proving that $\mathrm{Ret}(S, s)$ is again a commutative
non-degenerate solution, defining irretractable solutions, proving unique orbit representatives for
each element of $\mathcal{G}(S, s)$, showing that every commutative non-degenerate solution arises
from the automorphism-group and left-zero construction, and establishing the cardinality formulas
for $\mathrm{Ret}(S, s)$ and its retraction classes.

## Main declarations

- `Papers.arxiv_2404_13758.retractCon`, `Papers.arxiv_2404_13758.Ret`,
  `Papers.arxiv_2404_13758.retMk`, `Papers.arxiv_2404_13758.instSemigroupRet`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_ret`, `Papers.arxiv_2404_13758.retMap`,
  `Papers.arxiv_2404_13758.retMap_mk`, `Papers.arxiv_2404_13758.retMap_mk_eq`,
  `Papers.arxiv_2404_13758.mul_retMap_mk`, `Papers.arxiv_2404_13758.theta_retMap_mk`,
  `Papers.arxiv_2404_13758.isSolHom_retMk`: the retraction congruence $x \sim y \iff \theta_x =
  \theta_y$, quotient semigroup $\mathrm{Ret}(S, s)$, and induced quotient map.
- `Papers.arxiv_2404_13758.isSolution_retMap`, `Papers.arxiv_2404_13758.isCommutative_retMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_retMap`, `Papers.arxiv_2404_13758.bijective_retMap`,
  `Papers.arxiv_2404_13758.toSemigroup_retMap_eq`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_toSemigroup_retMap`: $\mathrm{Ret}(S, s)$ is a
  commutative non-degenerate pentagon solution whose underlying semigroup agrees with the quotient
  left-zero semigroup.
- `Papers.arxiv_2404_13758.IsIrretractable`,
  `Papers.arxiv_2404_13758.isIrretractable_iff_retractCon_eq_bot`,
  `Papers.arxiv_2404_13758.isIrretractable_iff_bijective_retMk`,
  `Papers.arxiv_2404_13758.retSolEquivOfIsIrretractable`,
  `Papers.arxiv_2404_13758.IsIrretractable.isLeftZeroSemigroup`: irretractable solutions,
  characterizations via $\sim = \bot$ and bijectivity of `retMk`, and the left-zero property of
  irretractable solutions.
- `Papers.arxiv_2404_13758.existsUnique_thetaPerm_eq_of_mem_orbit`,
  `Papers.arxiv_2404_13758.existsUnique_theta_eq_of_mem_orbit`,
  `Papers.arxiv_2404_13758.existsUnique_orbit_and_retractCon`: unique element $z$ in every
  $\mathcal{G}(S, s)$-orbit with $\theta_z = g$, proved for arbitrary (possibly infinite)
  commutative non-degenerate solutions.
- `Papers.arxiv_2404_13758.thetaAut`, `Papers.arxiv_2404_13758.assocAutSubgroup`,
  `Papers.arxiv_2404_13758.assocAutSubgroupMulEquiv`,
  `Papers.arxiv_2404_13758.isWeakCommutative_toSemigroup`,
  `Papers.arxiv_2404_13758.exists_cosimpo_eq_of_isCommutative`: lifting $\mathcal{G}(S, s)$ into
  $\mathrm{Aut}(S, \cdot)$ and realizing every nonempty commutative non-degenerate solution via
  `Papers.arxiv_2404_13758.cosimpoMap`.
- `Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZero`,
  `Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZeroSemigroup`: realizing every
  commutative non-degenerate solution on a left-zero semigroup via
  `Papers.arxiv_2404_13758.leftZeroPermMap`, for arbitrary (possibly empty or infinite) carriers.
- `Papers.arxiv_2404_13758.retToAssocPermGroup`,
  `Papers.arxiv_2404_13758.retEquivAssocPermGroup`,
  `Papers.arxiv_2404_13758.natCard_ret_eq_natCard_assocPermGroup`,
  `Papers.arxiv_2404_13758.retractClassProdAssocPermGroupEquiv`,
  `Papers.arxiv_2404_13758.natCard_retractClass_mul_assocPermGroup`,
  `Papers.arxiv_2404_13758.natCard_assocPermGroup_pos`,
  `Papers.arxiv_2404_13758.natCard_assocPermGroup_dvd`,
  `Papers.arxiv_2404_13758.natCard_retractClass_eq_div`,
  `Papers.arxiv_2404_13758.card_ret_and_retractClass`: cardinality identities $|\mathrm{Ret}(S,
  s)| = |\mathcal{G}(S, s)|$ and $|C_x| \cdot |\mathcal{G}(S, s)| = |S|$ for arbitrary carriers,
  together with $|C_x| = |S| / |\mathcal{G}(S, s)|$ in the finite case.
- `Papers.arxiv_2404_13758.ret_retractable_fin_example`,
  `Papers.arxiv_2404_13758.ret_irretractable_elemAbelianTwoMap_example`,
  `Papers.arxiv_2404_13758.ret_infinite_finProdInt_example`: concrete finite retractable, finite
  irretractable, and infinite verification witnesses.

## Source correspondence

References labels in `main_ArXiv.tex` (`arXiv:2404.13758v1`,
Section 3, lines 289--360):

- Retraction congruence and $\mathrm{Ret}(S, s)$ (lines 293--298):
  `Papers.arxiv_2404_13758.retractCon`, `Papers.arxiv_2404_13758.Ret`,
  `Papers.arxiv_2404_13758.retMk`, `Papers.arxiv_2404_13758.instSemigroupRet`,
  `Papers.arxiv_2404_13758.isLeftZeroSemigroup_ret`, `Papers.arxiv_2404_13758.retMap`,
  `Papers.arxiv_2404_13758.retMap_mk`, `Papers.arxiv_2404_13758.retMap_mk_eq`.
- Theorem (lines 310--318): `Papers.arxiv_2404_13758.isSolution_retMap`,
  `Papers.arxiv_2404_13758.isCommutative_retMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_retMap`,
  `Papers.arxiv_2404_13758.toSemigroup_retMap_eq`.
- Definition (lines 320--322): `Papers.arxiv_2404_13758.IsIrretractable`,
  `Papers.arxiv_2404_13758.isIrretractable_iff_retractCon_eq_bot`,
  `Papers.arxiv_2404_13758.isIrretractable_iff_bijective_retMk`,
  `Papers.arxiv_2404_13758.IsIrretractable.isLeftZeroSemigroup`.
- `\label{lemgr}` (lines 326--332):
  `Papers.arxiv_2404_13758.existsUnique_thetaPerm_eq_of_mem_orbit`,
  `Papers.arxiv_2404_13758.existsUnique_theta_eq_of_mem_orbit` (generalized to arbitrary,
  possibly infinite, sets $S$).
- `\label{invsol}` (lines 334--340): `Papers.arxiv_2404_13758.exists_cosimpo_eq_of_isCommutative`.
- Left-zero corollary (lines 343--349):
  `Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZero`,
  `Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZeroSemigroup` (generalized to
  arbitrary, possibly empty or infinite, sets $S$).
- `\label{cardretr}` (lines 353--359):
  `Papers.arxiv_2404_13758.natCard_ret_eq_natCard_assocPermGroup` (generalized to arbitrary
  nonempty sets $S$), `Papers.arxiv_2404_13758.natCard_retractClass_mul_assocPermGroup`
  (generalized to arbitrary sets $S$), `Papers.arxiv_2404_13758.natCard_retractClass_eq_div`, and
  `Papers.arxiv_2404_13758.card_ret_and_retractClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-! ### Retraction Congruence and Quotient Solution `Ret(S, s)` -/

section RetractionQuotient
variable {S : Type*} {s : S × S → S × S}

/-- The retraction congruence on the underlying semigroup `Pentagon.toSemigroup hs` of a
commutative pentagon solution, relating $x \sim y$ iff $\theta_x = \theta_y$. -/
def retractCon (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    @Con S (toSemigroup hs).toMul :=
  let _ := toSemigroup hs
  { r x y := theta s x = theta s y
    iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    mul' {w x y z} h₁ _ := by
      have hcomm := ((isCommutative_iff_equations s).mp hc).2
      change theta s (mul s w y) = theta s (mul s x z)
      rw [hcomm w y, hcomm x z, h₁] }

lemma retractCon_def (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x y : S) :
    retractCon hs hc x y = (theta s x = theta s y) := rfl

@[simp, grind =]
lemma retractCon_iff (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x y : S) :
    retractCon hs hc x y ↔ theta s x = theta s y := Iff.rfl

/-- The underlying quotient type $S / {\sim}$ of the retraction of a commutative solution. -/
def Ret (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) : Type _ :=
  let _ := toSemigroup hs
  (retractCon hs hc).Quotient

lemma Ret.def_eq (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    let _ := toSemigroup hs
    Ret hs hc = (retractCon hs hc).Quotient := rfl

/-- Quotient projection $S \to \mathrm{Ret}(S, s)$ sending $x$ to its retraction class $\bar{x}$. -/
def retMk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x : S) : Ret hs hc :=
  let _ := toSemigroup hs
  (retractCon hs hc).toQuotient x

lemma retMk_def (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x : S) :
    let _ := toSemigroup hs
    retMk hs hc x = (retractCon hs hc).toQuotient x := rfl

/-- Induction principle for `Papers.arxiv_2404_13758.Ret hs hc` via
`Papers.arxiv_2404_13758.retMk hs hc`. -/
@[induction_eliminator]
protected theorem Ret.inductionOn {hs : IsSolution s} {hc : YangBaxter.IsCommutative s}
    {C : Ret hs hc → Prop} (q : Ret hs hc) (h : ∀ x : S, C (retMk hs hc x)) : C q :=
  let _ := toSemigroup hs
  Quotient.ind h q

@[simp, grind =]
theorem retMk_eq_iff (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) {x y : S} :
    retMk hs hc x = retMk hs hc y ↔ theta s x = theta s y :=
  let _ := toSemigroup hs
  (Con.eq (retractCon hs hc)).trans (retractCon_iff hs hc x y)

/-- The retraction quotient map `Papers.arxiv_2404_13758.retMk hs hc` is surjective. -/
theorem retMk_surjective (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    Function.Surjective (retMk hs hc) :=
  let _ := toSemigroup hs
  Quotient.mk''_surjective

/-- Universal lift of a function `f : S → α` constant on retraction classes to `Ret hs hc → α`. -/
def Ret.lift {α : Type*} (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (f : S → α)
    (hf : ∀ x y : S, theta s x = theta s y → f x = f y) : Ret hs hc → α :=
  let _ := toSemigroup hs
  Quotient.lift f fun x y h ↦ hf x y ((retractCon_iff hs hc x y).mp h)

@[simp, grind =]
lemma Ret.lift_mk {α : Type*} (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (f : S → α)
    (hf : ∀ x y : S, theta s x = theta s y → f x = f y) (x : S) :
    Ret.lift hs hc f hf (retMk hs hc x) = f x := rfl

/-- Semigroup instance on `Papers.arxiv_2404_13758.Ret hs hc` coinciding with `Con.semigroup`. -/
instance instSemigroupRet (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    Semigroup (Ret hs hc) :=
  let _ := toSemigroup hs
  { mul := Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ (retractCon hs hc).mul h₁ h₂
    mul_assoc a b c := by
      induction a using Ret.inductionOn with | h x =>
      induction b using Ret.inductionOn with | h y =>
      induction c using Ret.inductionOn with | h z =>
      exact congrArg (retMk hs hc) (mul_assoc x y z) }

/-- Compatibility of `Papers.arxiv_2404_13758.retMk` with `Pentagon.mul s` and quotient
multiplication. -/
theorem retMk_mul (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x y : S) :
    retMk hs hc (mul s x y) = retMk hs hc x * retMk hs hc y := rfl

/-- In `Ret hs hc`, the image of `mul s x y` equals `retMk hs hc x`. -/
theorem retMk_mul_eq (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (x y : S) :
    retMk hs hc (mul s x y) = retMk hs hc x :=
  (retMk_eq_iff hs hc).mpr (((isCommutative_iff_equations s).mp hc).2 x y)

/-- The quotient semigroup `Papers.arxiv_2404_13758.Ret hs hc` is a left-zero semigroup. -/
theorem isLeftZeroSemigroup_ret (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    Semigroup.IsLeftZeroSemigroup (Ret hs hc) := by
  intro q₁ q₂
  induction q₁ with | h x =>
  induction q₂ with | h y =>
  exact (retMk_mul hs hc x y).symm.trans (retMk_mul_eq hs hc x y)

/-- The retraction map $\bar{s}(\bar{x}, \bar{y}) = (\overline{x \cdot y}, \overline{\theta_x(y)})$
on `Ret hs hc × Ret hs hc` for a commutative non-degenerate pentagon solution. -/
def retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Ret hs hc × Ret hs hc → Ret hs hc × Ret hs hc :=
  let _ := toSemigroup hs
  fun p ↦ Quotient.lift₂
    (fun x y ↦ (retMk hs hc (mul s x y), retMk hs hc (theta s x y)))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : theta s x₁ = theta s x₂ := (retractCon_iff hs hc x₁ x₂).mp hx
      have hy' : theta s y₁ = theta s y₂ := (retractCon_iff hs hc y₁ y₂).mp hy
      have hcomm := ((isCommutative_iff_equations s).mp hc).2
      refine Prod.ext ((retMk_eq_iff hs hc).mpr ?_) ((retMk_eq_iff hs hc).mpr ?_)
      · rw [hcomm x₁ y₁, hcomm x₂ y₂, hx']
      · have hpx : thetaPerm hnd x₁ = thetaPerm hnd x₂ := Equiv.ext fun z ↦ congrFun hx' z
        have hpy : thetaPerm hnd y₁ = thetaPerm hnd y₂ := Equiv.ext fun z ↦ congrFun hy' z
        have hp : thetaPerm hnd (theta s x₁ y₁) = thetaPerm hnd (theta s x₂ y₂) := by
          rw [thetaPerm_theta_eq hs hc hnd, thetaPerm_theta_eq hs hc hnd, hpx, hpy]
        exact funext fun z ↦ Equiv.ext_iff.mp hp z)
    p.1 p.2

lemma retMap_def (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (p : Ret hs hc × Ret hs hc) :
    let _ := toSemigroup hs
    retMap hs hc hnd p = Quotient.lift₂
      (fun x y ↦ (retMk hs hc (mul s x y), retMk hs hc (theta s x y)))
      (fun x₁ y₁ x₂ y₂ hx hy ↦ by
        have hx' : theta s x₁ = theta s x₂ := (retractCon_iff hs hc x₁ x₂).mp hx
        have hy' : theta s y₁ = theta s y₂ := (retractCon_iff hs hc y₁ y₂).mp hy
        have hcomm := ((isCommutative_iff_equations s).mp hc).2
        refine Prod.ext ((retMk_eq_iff hs hc).mpr ?_) ((retMk_eq_iff hs hc).mpr ?_)
        · rw [hcomm x₁ y₁, hcomm x₂ y₂, hx']
        · have hpx : thetaPerm hnd x₁ = thetaPerm hnd x₂ := Equiv.ext fun z ↦ congrFun hx' z
          have hpy : thetaPerm hnd y₁ = thetaPerm hnd y₂ := Equiv.ext fun z ↦ congrFun hy' z
          have hp : thetaPerm hnd (theta s x₁ y₁) = thetaPerm hnd (theta s x₂ y₂) := by
            rw [thetaPerm_theta_eq hs hc hnd, thetaPerm_theta_eq hs hc hnd, hpx, hpy]
          exact funext fun z ↦ Equiv.ext_iff.mp hp z)
      p.1 p.2 := rfl

@[simp, grind =]
lemma retMap_mk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x y : S) :
    retMap hs hc hnd (retMk hs hc x, retMk hs hc y) =
      (retMk hs hc (mul s x y), retMk hs hc (theta s x y)) := rfl

/-- Simplified evaluation of `Papers.arxiv_2404_13758.retMap` using the left-zero property of
`Ret hs hc`. -/
theorem retMap_mk_eq (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x y : S) :
    retMap hs hc hnd (retMk hs hc x, retMk hs hc y) =
      (retMk hs hc x, retMk hs hc (theta s x y)) := by
  rw [retMap_mk, retMk_mul_eq hs hc x y]

/-- First component operation `Pentagon.mul` of `Papers.arxiv_2404_13758.retMap` on
representatives. -/
theorem mul_retMap_mk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x y : S) :
    mul (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc y) = retMk hs hc (mul s x y) := rfl

/-- The first component operation `Pentagon.mul` of `Papers.arxiv_2404_13758.retMap` is
left-zero. -/
theorem mul_retMap_eq_fst (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (q₁ q₂ : Ret hs hc) :
    mul (retMap hs hc hnd) q₁ q₂ = q₁ := by
  induction q₁ with | h x =>
  induction q₂ with | h y =>
  exact (mul_retMap_mk hs hc hnd x y).trans (retMk_mul_eq hs hc x y)

/-- Second component map `Pentagon.theta` of `Papers.arxiv_2404_13758.retMap` on representatives.
-/
theorem theta_retMap_mk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x y : S) :
    theta (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc y) = retMk hs hc (theta s x y) := rfl

/-- The quotient projection `Papers.arxiv_2404_13758.retMk hs hc` is a solution homomorphism from
`(S, s)` to `Ret(S, s)`. -/
theorem isSolHom_retMk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    YangBaxter.IsSolHom s (retMap hs hc hnd) (retMk hs hc) := fun x y ↦ by
  rw [retMap_mk, ← mul_apply, ← theta_apply]

end RetractionQuotient

/-! ### `Ret(S, s)` as a Commutative Non-Degenerate Solution -/

section RetractionProperties
variable {S : Type*} {s : S × S → S × S}

/-- The retraction map `Papers.arxiv_2404_13758.retMap hs hc hnd` is a set-theoretic solution of
the pentagon equation. -/
theorem isSolution_retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : IsSolution (retMap hs hc hnd) := by
  rw [isSolution_iff_equations]
  obtain ⟨h1, h2, h3⟩ := (isSolution_iff_equations s).mp hs
  refine ⟨fun q₁ q₂ q₃ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_⟩
  · induction q₁ with | h x =>
    induction q₂ with | h y =>
    induction q₃ with | h z =>
    simp only [mul_retMap_mk]
    exact congrArg (retMk hs hc) (h1 x y z)
  · induction q₁ with | h x =>
    induction q₂ with | h y =>
    induction q₃ with | h z =>
    simp only [mul_retMap_mk, theta_retMap_mk]
    exact congrArg (retMk hs hc) (h2 x y z)
  · induction q₁ with | h x =>
    induction q₂ with | h y =>
    induction q₃ with | h z =>
    simp only [mul_retMap_mk, theta_retMap_mk]
    exact congrArg (retMk hs hc) (h3 x y z)

/-- The retraction map `Papers.arxiv_2404_13758.retMap hs hc hnd` is commutative. -/
theorem isCommutative_retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : YangBaxter.IsCommutative (retMap hs hc hnd) :=
  isCommutative_of_mul_eq_fst (mul_retMap_eq_fst hs hc hnd)

/-- The retraction map `Papers.arxiv_2404_13758.retMap hs hc hnd` is non-degenerate (without
assuming finiteness of `S`). -/
theorem isNondegenerate_retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : IsNondegenerate (retMap hs hc hnd) := by
  intro q
  induction q with | h x =>
  have h3 := ((isSolution_iff_equations _).mp (isSolution_retMap hs hc hnd)).2.2
  obtain ⟨z, _, hz_id⟩ := exists_theta_eq_id_of_mem_orbit hs hc hnd x
  have hz_ret : ∀ q' : Ret hs hc,
      theta (retMap hs hc hnd) (retMk hs hc z) q' = q' := by
    intro q'
    induction q' with | h y =>
    rw [theta_retMap_mk, hz_id, id_eq]
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun q' ↦ ?_⟩
  · have hleft : ∀ q' : Ret hs hc,
        theta (retMap hs hc hnd) (theta (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc z))
          (theta (retMap hs hc hnd) (retMk hs hc x) q') = q' := by
      intro q'
      have heq := h3 (retMk hs hc x) (retMk hs hc z) q'
      rw [mul_retMap_eq_fst, hz_ret] at heq
      exact heq
    calc q₁ = theta (retMap hs hc hnd) (theta (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc z))
          (theta (retMap hs hc hnd) (retMk hs hc x) q₁) := (hleft q₁).symm
      _ = theta (retMap hs hc hnd) (theta (retMap hs hc hnd) (retMk hs hc x) (retMk hs hc z))
          (theta (retMap hs hc hnd) (retMk hs hc x) q₂) := by rw [hq]
      _ = q₂ := hleft q₂
  · induction q' with | h y =>
    obtain ⟨w, hw⟩ := (hnd x).2 y
    exact ⟨retMk hs hc w, by rw [theta_retMap_mk, hw]⟩

/-- The retraction map `Papers.arxiv_2404_13758.retMap hs hc hnd` is bijective. -/
theorem bijective_retMap (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : Function.Bijective (retMap hs hc hnd) :=
  (bijective_iff_isNondegenerate_of_mul_eq_fst (mul_retMap_eq_fst hs hc hnd)).mpr
    (isNondegenerate_retMap hs hc hnd)

/-- The underlying semigroup `Pentagon.toSemigroup (isSolution_retMap hs hc hnd)` coincides with
the quotient semigroup `Papers.arxiv_2404_13758.instSemigroupRet hs hc`. -/
theorem toSemigroup_retMap_eq (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    toSemigroup (isSolution_retMap hs hc hnd) = instSemigroupRet hs hc := by
  ext q₁ q₂
  induction q₁ with | h x =>
  induction q₂ with | h y =>
  exact (toSemigroup_mul (isSolution_retMap hs hc hnd) _ _).trans rfl

/-- The underlying semigroup `Pentagon.toSemigroup (isSolution_retMap hs hc hnd)` is a left-zero
semigroup. -/
theorem isLeftZeroSemigroup_toSemigroup_retMap (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    let _ := toSemigroup (isSolution_retMap hs hc hnd)
    Semigroup.IsLeftZeroSemigroup (Ret hs hc) := by
  rw [toSemigroup_retMap_eq hs hc hnd]
  exact isLeftZeroSemigroup_ret hs hc

end RetractionProperties

/-! ### Irretractable Solutions -/

section Irretractable
variable {S : Type*} {s : S × S → S × S}

/-- A map $s : S \times S \to S \times S$ is *irretractable* if $x \mapsto \theta_x$ is
injective, i.e. $\theta_x = \theta_y \implies x = y$. -/
def IsIrretractable (s : S × S → S × S) : Prop :=
  Function.Injective (theta s)

lemma isIrretractable_def (s : S × S → S × S) :
    IsIrretractable s = Function.Injective (theta s) := rfl

@[simp, grind =]
lemma isIrretractable_iff (s : S × S → S × S) :
    IsIrretractable s ↔ Function.Injective (theta s) := Iff.rfl

/-- A commutative pentagon solution is irretractable iff its retraction congruence is `⊥`. -/
theorem isIrretractable_iff_retractCon_eq_bot (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) :
    let _ := toSemigroup hs
    IsIrretractable s ↔ retractCon hs hc = ⊥ := by
  let _ := toSemigroup hs
  rw [isIrretractable_iff, Con.ext_iff]
  refine ⟨fun hinj x y ↦ ?_, fun h x y heq ↦ ?_⟩
  · change retractCon hs hc x y ↔ x = y
    rw [retractCon_iff]
    exact ⟨fun heq ↦ hinj heq, fun heq ↦ heq ▸ rfl⟩
  · exact (h x y).mp ((retractCon_iff hs hc x y).mpr heq)

/-- A commutative pentagon solution is irretractable iff the quotient projection
`Papers.arxiv_2404_13758.retMk` is bijective. -/
theorem isIrretractable_iff_bijective_retMk (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) :
    IsIrretractable s ↔ Function.Bijective (retMk hs hc) := by
  refine ⟨fun hinj ↦ ⟨fun x y hxy ↦ hinj ((retMk_eq_iff hs hc).mp hxy), retMk_surjective hs hc⟩,
    fun ⟨hinj, _⟩ x y hxy ↦ hinj ((retMk_eq_iff hs hc).mpr hxy)⟩

/-- Canonical solution equivalence `(S, s) ≃ Ret(S, s)` induced by
`Papers.arxiv_2404_13758.retMk` for an irretractable commutative non-degenerate solution. -/
noncomputable def retSolEquivOfIsIrretractable (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (hirr : IsIrretractable s) :
    YangBaxter.SolEquiv s (retMap hs hc hnd) where
  toEquiv := Equiv.ofBijective (retMk hs hc)
    ((isIrretractable_iff_bijective_retMk hs hc).mp hirr)
  map_sol x y := by
    change retMap hs hc hnd (retMk hs hc x, retMk hs hc y) =
      (retMk hs hc (s (x, y)).1, retMk hs hc (s (x, y)).2)
    rw [retMap_mk, ← mul_apply, ← theta_apply]

/-- The underlying semigroup of an irretractable commutative pentagon solution is a left-zero
semigroup. -/
theorem IsIrretractable.isLeftZeroSemigroup (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hirr : IsIrretractable s) :
    let _ := toSemigroup hs
    Semigroup.IsLeftZeroSemigroup S := by
  dsimp only
  intro x y
  change mul s x y = x
  exact hirr (((isCommutative_iff_equations s).mp hc).2 x y)

end Irretractable

/-! ### Unique Orbit Representatives for Elements of `assocPermGroup` -/

section OrbitRepresentatives
variable {S : Type*} {s : S × S → S × S}

/-- For any (possibly infinite) commutative non-degenerate pentagon solution, every
`assocPermGroup hnd`-orbit contains a unique element `z` with `thetaPerm hnd z = g`. -/
theorem existsUnique_thetaPerm_eq_of_mem_orbit (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S)
    (g : assocPermGroup hnd) :
    ∃! z : S,
      z ∈ MulAction.orbit (assocPermGroup hnd) x ∧ thetaPerm hnd z = (g : Equiv.Perm S) := by
  obtain ⟨z₀, hz₀_orb, hz₀_one⟩ := exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd x
  obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hz₀_orb
  refine ⟨g⁻¹ • (k • x), ⟨⟨g⁻¹ * k, mul_smul g⁻¹ k x⟩, ?_⟩, ?_⟩
  · rw [thetaPerm_smul_eq hs hc hnd g⁻¹ (k • x), hz₀_one, one_mul]
    rfl
  · rintro z ⟨hz_orb, hz_eq⟩
    obtain ⟨m, rfl⟩ := MulAction.mem_orbit_iff.mp hz_orb
    have hstep : ((m * (g⁻¹ * k)⁻¹ : assocPermGroup hnd)) • (g⁻¹ • (k • x)) = m • x := by
      rw [mul_smul, inv_smul_eq_iff.mpr (mul_smul g⁻¹ k x).symm]
    have htheta := thetaPerm_smul_eq hs hc hnd (m * (g⁻¹ * k)⁻¹) (g⁻¹ • (k • x))
    rw [hstep, hz_eq, thetaPerm_smul_eq hs hc hnd g⁻¹ (k • x), hz₀_one, one_mul] at htheta
    change (g : Equiv.Perm S) = (g : Equiv.Perm S) *
      ((m * (g⁻¹ * k)⁻¹ : assocPermGroup hnd) : Equiv.Perm S)⁻¹ at htheta
    have hinv : ((m * (g⁻¹ * k)⁻¹ : assocPermGroup hnd) : Equiv.Perm S)⁻¹ = 1 :=
      mul_eq_left.mp htheta.symm
    have h1 : m * (g⁻¹ * k)⁻¹ = 1 := Subtype.ext (inv_eq_one.mp hinv)
    have hmg : m = g⁻¹ * k := eq_of_mul_inv_eq_one h1
    rw [hmg, mul_smul]

/-- Functional form of `Papers.arxiv_2404_13758.existsUnique_thetaPerm_eq_of_mem_orbit`: every
`assocPermGroup hnd`-orbit contains a unique `z` with `theta s z = ⇑(g : Equiv.Perm S)`. -/
theorem existsUnique_theta_eq_of_mem_orbit (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S)
    (g : assocPermGroup hnd) :
    ∃! z : S, z ∈ MulAction.orbit (assocPermGroup hnd) x ∧ theta s z = ⇑(g : Equiv.Perm S) := by
  simpa only [← thetaPerm_coe hnd, DFunLike.coe_fn_eq] using
    existsUnique_thetaPerm_eq_of_mem_orbit hs hc hnd x g

/-- Every `assocPermGroup hnd`-orbit meets every `retractCon hs hc`-class in a unique point. -/
theorem existsUnique_orbit_and_retractCon (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x y : S) :
    ∃! z : S, z ∈ MulAction.orbit (assocPermGroup hnd) x ∧ retractCon hs hc z y := by
  simpa only [retractCon_iff, thetaPerm_coe] using
    existsUnique_theta_eq_of_mem_orbit hs hc hnd x
      ⟨thetaPerm hnd y, thetaPerm_mem_assocPermGroup hnd y⟩

end OrbitRepresentatives

/-! ### Lifting `assocPermGroup` to `MulAut S` and Representation via `cosimpoMap` -/

section RealizationCosimpo
variable {S : Type*} {s : S × S → S × S}

/-- For a commutative non-degenerate pentagon solution, each `thetaPerm hnd x` is a multiplicative
automorphism of `Pentagon.toSemigroup hs`. -/
noncomputable def thetaAut (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x : S) :
    @MulAut S (toSemigroup hs).toMul :=
  let _ := toSemigroup hs
  { toEquiv := thetaPerm hnd x
    map_mul' y z := by
      have h2 := ((isSolution_iff_equations s).mp hs).2.1
      have hcomm := ((isCommutative_iff_equations s).mp hc).2
      change theta s x (mul s y z) = mul s (theta s x y) (theta s x z)
      have hxy : theta s (mul s x y) z = theta s x z := congrFun (hcomm x y) z
      rw [← hxy]
      exact (h2 x y z).symm }

@[simp, grind =]
lemma thetaAut_toPerm (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x : S) :
    @MulAut.toPerm S (toSemigroup hs).toMul (thetaAut hs hc hnd x) = thetaPerm hnd x := rfl

@[simp, grind =]
lemma thetaAut_apply (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x y : S) :
    thetaAut hs hc hnd x y = theta s x y := rfl

/-- The associated permutation group lifted into `MulAut S` on `Pentagon.toSemigroup hs`. -/
noncomputable def assocAutSubgroup (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    @Subgroup (@MulAut S (toSemigroup hs).toMul)
      (let _ := toSemigroup hs; inferInstance) :=
  let _ := toSemigroup hs
  Subgroup.closure (Set.range (thetaAut hs hc hnd))

lemma assocAutSubgroup_def (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    let _ := toSemigroup hs
    assocAutSubgroup hs hc hnd = Subgroup.closure (Set.range (thetaAut hs hc hnd)) := rfl

/-- Under `MulAut.toPerm S`, the image of `Papers.arxiv_2404_13758.assocAutSubgroup hs hc hnd` is
`Pentagon.assocPermGroup hnd`. -/
theorem assocAutSubgroup_map_toPerm (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    let _ := toSemigroup hs
    (assocAutSubgroup hs hc hnd).map (MulAut.toPerm S) = assocPermGroup hnd := by
  dsimp only
  let _ := toSemigroup hs
  rw [assocAutSubgroup_def, assocPermGroup_def, MonoidHom.map_closure]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨thetaAut hs hc hnd x, ⟨x, rfl⟩, rfl⟩

/-- Canonical group isomorphism between `Papers.arxiv_2404_13758.assocAutSubgroup hs hc hnd` and
`Pentagon.assocPermGroup hnd`. -/
noncomputable def assocAutSubgroupMulEquiv (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) :
    assocAutSubgroup hs hc hnd ≃* assocPermGroup hnd :=
  let _ := toSemigroup hs
  have hinj : Function.Injective (MulAut.toPerm S) := fun _ _ h ↦
    MulEquiv.ext fun z ↦ Equiv.Perm.ext_iff.mp h z
  ((assocAutSubgroup hs hc hnd).equivMapOfInjective (MulAut.toPerm S) hinj).trans
    (MulEquiv.subgroupCongr (assocAutSubgroup_map_toPerm hs hc hnd))

/-- Scalar action compatibility for `Papers.arxiv_2404_13758.assocAutSubgroupMulEquiv`. -/
theorem assocAutSubgroupMulEquiv_smul (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (g : assocAutSubgroup hs hc hnd) (x : S) :
    let _ := toSemigroup hs
    assocAutSubgroupMulEquiv hs hc hnd g • x = g • x := rfl

private theorem orbit_assocAutSubgroup_eq (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x : S) :
    let _ := toSemigroup hs
    MulAction.orbit (assocAutSubgroup hs hc hnd) x = MulAction.orbit (assocPermGroup hnd) x := by
  let _ := toSemigroup hs
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨assocAutSubgroupMulEquiv hs hc hnd g, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(assocAutSubgroupMulEquiv hs hc hnd).symm g, ?_⟩
    change (assocAutSubgroupMulEquiv hs hc hnd).symm g • x = g • x
    rw [← assocAutSubgroupMulEquiv_smul, MulEquiv.apply_symm_apply]

/-- The underlying semigroup `Pentagon.toSemigroup hs` of any commutative pentagon solution is
weak commutative. -/
theorem isWeakCommutative_toSemigroup (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) :
    let _ := toSemigroup hs
    IsWeakCommutative S :=
  ((isCommutative_iff_isWeakCommutative hs).mp hc).1

/-- Every nonempty commutative non-degenerate solution of the pentagon equation can be constructed
via `Papers.arxiv_2404_13758.cosimpoMap` from its retraction congruence and its associated
automorphism group. -/
theorem exists_cosimpo_eq_of_isCommutative [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    let _ := toSemigroup hs
    ∃ (c : Con S) (G : Subgroup (MulAut S)) (hsemi : MulAction.IsSemiregular G S)
      (hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y) (t₀ : S),
      Semigroup.IsLeftZeroSemigroup c.Quotient ∧
      MulAction.IsBlockSystem G c.toSetoid.classes ∧
      s = cosimpoMap c G hsemi hrep t₀ := by
  let _ := toSemigroup hs
  let c : Con S := retractCon hs hc
  have hL : Semigroup.IsLeftZeroSemigroup c.Quotient := by
    change Semigroup.IsLeftZeroSemigroup (Ret hs hc)
    exact isLeftZeroSemigroup_ret hs hc
  let G : Subgroup (MulAut S) := assocAutSubgroup hs hc hnd
  have hsemi : MulAction.IsSemiregular G S := by
    rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
    intro g x hg
    have hg' : assocAutSubgroupMulEquiv hs hc hnd g • x = x := hg
    have h1 : assocAutSubgroupMulEquiv hs hc hnd g = 1 :=
      (MulAction.isSemiregular_iff_eq_one_of_smul_eq (assocPermGroup hnd) S).mp
        (isSemiregular_assocPermGroup hs hc hnd) _ x hg'
    exact (assocAutSubgroupMulEquiv hs hc hnd).injective (h1.trans (map_one _).symm)
  have hrep : ∀ x y : S, ∃! z : S, z ∈ MulAction.orbit G x ∧ c z y := by
    intro x y
    have h := existsUnique_orbit_and_retractCon hs hc hnd x y
    rwa [← orbit_assocAutSubgroup_eq hs hc hnd x] at h
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨t₀, _, ht₀⟩ := exists_theta_eq_id_of_mem_orbit hs hc hnd x₀
  refine ⟨c, G, hsemi, hrep, t₀, hL,
    isBlockSystem_conClasses_of_isSemiregular c G hsemi hrep, funext fun p ↦ ?_⟩
  rcases p with ⟨x, y⟩
  rw [cosimpoMap_apply]
  refine Prod.ext (toSemigroup_mul hs x y).symm ?_
  let g : G := ⟨thetaAut hs hc hnd x, Subgroup.subset_closure ⟨x, rfl⟩⟩
  have htheta : cosimpoTheta c G hsemi hrep t₀ x = g := by
    rw [cosimpoTheta_eq_iff]
    change theta s (theta s x x) = theta s t₀
    have hxx : thetaPerm hnd (theta s x x) = 1 := by
      rw [thetaPerm_theta_eq hs hc hnd x x, mul_inv_cancel]
    have hxx' : theta s (theta s x x) = id := by
      rw [← thetaPerm_coe hnd (theta s x x), hxx, Equiv.Perm.coe_one]
    exact hxx'.trans ht₀.symm
  rw [htheta]
  exact (thetaAut_apply hs hc hnd x y).symm

end RealizationCosimpo

/-! ### Representation of Left-Zero Solutions via `leftZeroPermMap` -/

section RealizationLeftZero

/-- Every non-degenerate solution on a left-zero semigroup `[Semigroup S]` with `mul s x y = x * y`
can be constructed via `Papers.arxiv_2404_13758.leftZeroPermMap` using `assocPermGroup hnd`
(without finiteness or nonemptiness hypotheses on `S`). -/
theorem exists_leftZeroPermMap_eq_of_isLeftZero {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) {s : S × S → S × S} (hs : IsSolution s)
    (hmul : ∀ x y : S, mul s x y = x * y) (hnd : IsNondegenerate s) :
    ∃ (G : Subgroup (Equiv.Perm S)) (hsemi : MulAction.IsSemiregular G S)
      (rep : MulAction.orbitRel.Quotient G S → S)
      (hrep : ∀ q, Quotient.mk'' (rep q) = q), s = leftZeroPermMap G hsemi rep hrep := by
  have hc : YangBaxter.IsCommutative s := isCommutative_of_isLeftZeroSemigroup hL hmul
  let G : Subgroup (Equiv.Perm S) := assocPermGroup hnd
  have hsemi : MulAction.IsSemiregular G S := isSemiregular_assocPermGroup hs hc hnd
  let rep : MulAction.orbitRel.Quotient G S → S :=
    fun q ↦ (exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd q.out).choose
  have hrep : ∀ q : MulAction.orbitRel.Quotient G S, Quotient.mk'' (rep q) = q := fun q ↦ by
    have hmem := (exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd q.out).choose_spec.1
    exact (Quotient.sound (MulAction.mem_orbit_iff.mp hmem)).trans q.out_eq'
  refine ⟨G, hsemi, rep, hrep, funext fun p ↦ ?_⟩
  rcases p with ⟨x, y⟩
  rw [leftZeroPermMap_apply]
  refine Prod.ext (hmul x y) ?_
  obtain ⟨g, hg⟩ := Quotient.exact (hrep (Quotient.mk'' x)).symm
  dsimp only at hg
  have hlt : leftZeroPermTheta G hsemi rep hrep x = g⁻¹ :=
    leftZeroPermTheta_eq_inv_of_smul G hsemi rep hrep (Quotient.mk'' x) g hg
  have htp_rep : thetaPerm hnd (rep (Quotient.mk'' x)) = 1 :=
    (exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd (Quotient.mk'' x).out).choose_spec.2
  have htp : thetaPerm hnd x = ((g⁻¹ : G) : Equiv.Perm S) := by
    calc thetaPerm hnd x = thetaPerm hnd (g • rep (Quotient.mk'' x)) := by rw [hg]
      _ = thetaPerm hnd (rep (Quotient.mk'' x)) * (g : Equiv.Perm S)⁻¹ :=
        thetaPerm_smul_eq hs hc hnd g _
      _ = ((g⁻¹ : G) : Equiv.Perm S) := by rw [htp_rep, one_mul]; rfl
  change theta s x y = (leftZeroPermTheta G hsemi rep hrep x : Equiv.Perm S) y
  rw [hlt, ← htp, thetaPerm_apply]

/-- Solution-semigroup form of
`Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZero`. -/
theorem exists_leftZeroPermMap_eq_of_isLeftZeroSemigroup {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) :
    let _ := toSemigroup hs
    ∃ (G : Subgroup (Equiv.Perm S)) (hsemi : MulAction.IsSemiregular G S)
      (rep : MulAction.orbitRel.Quotient G S → S)
      (hrep : ∀ q, Quotient.mk'' (rep q) = q), s = leftZeroPermMap G hsemi rep hrep :=
  let _ := toSemigroup hs
  exists_leftZeroPermMap_eq_of_isLeftZero hL hs (fun x y ↦ (toSemigroup_mul hs x y).symm) hnd

end RealizationLeftZero

/-! ### Cardinality Formulas for `Ret(S, s)` and Retraction Classes -/

section Cardinality
variable {S : Type*} {s : S × S → S × S}

/-- Canonical map `Ret hs hc → assocPermGroup hnd` sending `retMk hs hc x` to `thetaPerm hnd x`. -/
noncomputable def retToAssocPermGroup (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : Ret hs hc → assocPermGroup hnd :=
  Ret.lift hs hc (fun x ↦ ⟨thetaPerm hnd x, thetaPerm_mem_assocPermGroup hnd x⟩)
    fun _ _ h ↦ Subtype.ext (Equiv.ext fun z ↦ congrFun h z)

@[simp, grind =]
lemma retToAssocPermGroup_mk (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (x : S) :
    (retToAssocPermGroup hs hc hnd (retMk hs hc x) : Equiv.Perm S) = thetaPerm hnd x := rfl

/-- `Papers.arxiv_2404_13758.retToAssocPermGroup` is always injective. -/
theorem retToAssocPermGroup_injective (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : Function.Injective (retToAssocPermGroup hs hc hnd) := by
  intro q₁ q₂ hq
  induction q₁ with | h x =>
  induction q₂ with | h y =>
  rw [retMk_eq_iff]
  have hperm : thetaPerm hnd x = thetaPerm hnd y := by
    simpa only [retToAssocPermGroup_mk] using congrArg Subtype.val hq
  exact funext fun z ↦ Equiv.ext_iff.mp hperm z

/-- When `S` is nonempty, `Papers.arxiv_2404_13758.retToAssocPermGroup` is surjective. -/
theorem retToAssocPermGroup_surjective [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Function.Surjective (retToAssocPermGroup hs hc hnd) := by
  intro g
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨z₀, _, hz₀⟩ := exists_thetaPerm_eq_one_of_mem_orbit hs hc hnd x₀
  refine ⟨retMk hs hc (g⁻¹ • z₀), Subtype.ext ?_⟩
  rw [retToAssocPermGroup_mk, thetaPerm_smul_eq hs hc hnd g⁻¹ z₀, hz₀, one_mul]
  rfl

/-- Canonical bijection `Ret hs hc ≃ assocPermGroup hnd` for any nonempty (possibly infinite)
commutative non-degenerate pentagon solution. -/
noncomputable def retEquivAssocPermGroup [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Ret hs hc ≃ assocPermGroup hnd :=
  Equiv.ofBijective (retToAssocPermGroup hs hc hnd)
    ⟨retToAssocPermGroup_injective hs hc hnd, retToAssocPermGroup_surjective hs hc hnd⟩

@[simp, grind =]
lemma retEquivAssocPermGroup_mk [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    (retEquivAssocPermGroup hs hc hnd (retMk hs hc x) : Equiv.Perm S) = thetaPerm hnd x := rfl

/-- For any nonempty (possibly infinite) commutative non-degenerate pentagon solution,
`Nat.card (Ret hs hc) = Nat.card (assocPermGroup hnd)`. -/
theorem natCard_ret_eq_natCard_assocPermGroup [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Nat.card (Ret hs hc) = Nat.card (assocPermGroup hnd) :=
  Nat.card_congr (retEquivAssocPermGroup hs hc hnd)

/-- Bijection `{y : S // retractCon hs hc x y} × assocPermGroup hnd ≃ S` via `(y, g) ↦ g • y.1`
for any (possibly infinite) commutative non-degenerate pentagon solution. -/
noncomputable def retractClassProdAssocPermGroupEquiv (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    {y : S // retractCon hs hc x y} × assocPermGroup hnd ≃ S :=
  Equiv.ofBijective (fun p ↦ p.2 • p.1.1)
    ⟨fun ⟨y₁, g₁⟩ ⟨y₂, g₂⟩ heq ↦ by
      have hth := congrArg (thetaPerm hnd) heq
      rw [thetaPerm_smul_eq hs hc hnd g₁ y₁.1, thetaPerm_smul_eq hs hc hnd g₂ y₂.1] at hth
      have hy1 : thetaPerm hnd y₁.1 = thetaPerm hnd x :=
        Equiv.ext fun z ↦ congrFun ((retractCon_iff hs hc x y₁.1).mp y₁.2).symm z
      have hy2 : thetaPerm hnd y₂.1 = thetaPerm hnd x :=
        Equiv.ext fun z ↦ congrFun ((retractCon_iff hs hc x y₂.1).mp y₂.2).symm z
      rw [hy1, hy2] at hth
      have hg : g₁ = g₂ := Subtype.ext (inv_inj.mp (mul_left_cancel hth))
      subst hg
      exact Prod.ext (Subtype.ext (MulAction.injective g₁ heq)) rfl,
    fun w ↦ by
      obtain ⟨y, ⟨hy_orb, hy_rel⟩, _⟩ := existsUnique_orbit_and_retractCon hs hc hnd w x
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_symm.mp hy_orb
      let _ := toSemigroup hs
      exact ⟨(⟨y, (retractCon hs hc).symm hy_rel⟩, g), hg⟩⟩

@[simp, grind =]
lemma retractClassProdAssocPermGroupEquiv_apply (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S)
    (p : {y : S // retractCon hs hc x y} × assocPermGroup hnd) :
    retractClassProdAssocPermGroupEquiv hs hc hnd x p = p.2 • p.1.1 := rfl

/-- Product cardinality formula `Nat.card {y : S // retractCon hs hc x y} * Nat.card
(assocPermGroup hnd) = Nat.card S` for any (possibly infinite) commutative non-degenerate
pentagon solution. -/
theorem natCard_retractClass_mul_assocPermGroup (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    Nat.card {y : S // retractCon hs hc x y} * Nat.card (assocPermGroup hnd) = Nat.card S := by
  rw [← Nat.card_prod, Nat.card_congr (retractClassProdAssocPermGroupEquiv hs hc hnd x)]

/-- For a finite non-degenerate map `s`, `assocPermGroup hnd` has strictly positive cardinality. -/
theorem natCard_assocPermGroup_pos [Finite S] (hnd : IsNondegenerate s) :
    0 < Nat.card (assocPermGroup hnd) :=
  Nat.card_pos

/-- The cardinality of `assocPermGroup hnd` divides `Nat.card S`. -/
theorem natCard_assocPermGroup_dvd (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) : Nat.card (assocPermGroup hnd) ∣ Nat.card S := by
  rcases isEmpty_or_nonempty S with hE | ⟨⟨x⟩⟩
  · simp only [Nat.card_of_isEmpty, dvd_zero]
  · exact ⟨Nat.card {y : S // retractCon hs hc x y},
      ((natCard_retractClass_mul_assocPermGroup hs hc hnd x).symm.trans (Nat.mul_comm _ _))⟩

/-- For a finite commutative non-degenerate pentagon solution, every retraction class has
cardinality `Nat.card S / Nat.card (assocPermGroup hnd)`. -/
theorem natCard_retractClass_eq_div [Finite S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) (x : S) :
    Nat.card {y : S // retractCon hs hc x y} = Nat.card S / Nat.card (assocPermGroup hnd) := by
  rw [← natCard_retractClass_mul_assocPermGroup hs hc hnd x,
    Nat.mul_div_cancel _ (natCard_assocPermGroup_pos hnd)]

/-- Bundled cardinality proposition for finite nonempty commutative non-degenerate solutions:
`|\mathrm{Ret}(S, s)| = |\mathcal{G}(S, s)|`, `|\mathcal{G}(S, s)|` is positive and divides `|S|`,
and every retraction class has size `|S| / |\mathcal{G}(S, s)|`. -/
theorem card_ret_and_retractClass [Finite S] [Nonempty S] (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s) :
    Nat.card (Ret hs hc) = Nat.card (assocPermGroup hnd) ∧
      0 < Nat.card (assocPermGroup hnd) ∧
      Nat.card (assocPermGroup hnd) ∣ Nat.card S ∧
      ∀ x : S, Nat.card {y : S // retractCon hs hc x y} =
        Nat.card S / Nat.card (assocPermGroup hnd) :=
  ⟨natCard_ret_eq_natCard_assocPermGroup hs hc hnd, natCard_assocPermGroup_pos hnd,
    natCard_assocPermGroup_dvd hs hc hnd, natCard_retractClass_eq_div hs hc hnd⟩

end Cardinality

/-! ### Concrete Verification Witnesses -/

section Witnesses

/-- Concrete finite retractable commutative non-degenerate witness on `Fin 3 × ZMod 2`:
`s ((a, x), (b, y)) = ((a, x), (b, x + y))` satisfies `|\mathrm{Ret}| = |\mathcal{G}| = 2` and
each retraction class has cardinality `6 / 2 = 3`. -/
theorem ret_retractable_fin_example :
    let s : (Fin 3 × ZMod 2) × (Fin 3 × ZMod 2) → (Fin 3 × ZMod 2) × (Fin 3 × ZMod 2) :=
      fun p ↦ (p.1, (p.2.1, p.1.2 + p.2.2))
    ∃ (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s),
      ¬ IsIrretractable s ∧
      Nat.card (Ret hs hc) = 2 ∧
      Nat.card (assocPermGroup hnd) = 2 ∧
      ∀ x : Fin 3 × ZMod 2, Nat.card {y : Fin 3 × ZMod 2 // retractCon hs hc x y} = 3 := by
  let s : (Fin 3 × ZMod 2) × (Fin 3 × ZMod 2) → (Fin 3 × ZMod 2) × (Fin 3 × ZMod 2) :=
    fun p ↦ (p.1, (p.2.1, p.1.2 + p.2.2))
  have hs : IsSolution s := by
    rw [isSolution_iff_equations]
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun ⟨_, x⟩ ⟨_, y⟩ ⟨c, z⟩ ↦ ?_⟩
    simp only [mul_apply, theta_apply, s]
    refine Prod.ext rfl ?_
    dsimp only
    have h2 : x + x = 0 := by fin_cases x <;> rfl
    rw [← add_assoc, add_right_comm x y x, h2, zero_add]
  have hc : YangBaxter.IsCommutative s := isCommutative_of_mul_eq_fst fun _ _ ↦ rfl
  have hnd : IsNondegenerate s := fun ⟨_, x⟩ ↦
    Function.Involutive.bijective fun ⟨b, y⟩ ↦ by
      simp only [theta_apply, s]
      refine Prod.ext rfl ?_
      dsimp only
      have h2 : x + x = 0 := by fin_cases x <;> rfl
      rw [← add_assoc, h2, zero_add]
  have hirr : ¬ IsIrretractable s := by
    intro h
    have heq := h (show theta s ((0 : Fin 3), (0 : ZMod 2)) = theta s (1, 0) from rfl)
    exact Fin.zero_ne_one (congrArg Prod.fst heq)
  have hret_card : Nat.card (Ret hs hc) = 2 := by
    let toZMod : Ret hs hc → ZMod 2 :=
      Ret.lift hs hc (fun p : Fin 3 × ZMod 2 ↦ p.2) fun p q hpq ↦ by
        have h0 := congrFun hpq ((0 : Fin 3), (0 : ZMod 2))
        simp only [theta_apply, s, add_zero, Prod.mk.injEq, true_and] at h0
        exact h0
    let e : Ret hs hc ≃ ZMod 2 :=
      ⟨toZMod, fun x ↦ retMk hs hc (0, x),
        fun q ↦ by
          induction q with | h p =>
          rw [retMk_eq_iff]
          ext ⟨c, z⟩ <;> rfl,
        fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_zmod]
  have hg_card : Nat.card (assocPermGroup hnd) = 2 :=
    (natCard_ret_eq_natCard_assocPermGroup hs hc hnd).symm.trans hret_card
  refine ⟨hs, hc, hnd, hirr, hret_card, hg_card, fun x ↦ ?_⟩
  rw [natCard_retractClass_eq_div hs hc hnd x, hg_card, Nat.card_prod, Nat.card_fin,
    Nat.card_zmod]

/-- Concrete finite irretractable witness: `Pentagon.elemAbelianTwoMap` on `ZMod 2 × ZMod 2`
is irretractable, with `retractCon = ⊥`, bijective `retMk`, and `|\mathrm{Ret}| = 4`. -/
theorem ret_irretractable_elemAbelianTwoMap_example :
    let s := elemAbelianTwoMap (S := ZMod 2 × ZMod 2)
    ∃ (hs : IsSolution s) (hc : YangBaxter.IsCommutative s),
      IsNondegenerate s ∧
      IsIrretractable s ∧
      (let _ := toSemigroup hs; retractCon hs hc = ⊥) ∧
      Function.Bijective (retMk hs hc) ∧
      Nat.card (Ret hs hc) = 4 := by
  let s := elemAbelianTwoMap (S := ZMod 2 × ZMod 2)
  have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := fun ⟨a, b⟩ ↦ by
    ext <;> fin_cases a <;> fin_cases b <;> rfl
  have hs := isSolution_elemAbelianTwoMap h2
  have hc : YangBaxter.IsCommutative s := isCommutative_elemAbelianTwoMap
  have hnd : IsNondegenerate s := isNondegenerate_elemAbelianTwoMap
  have hirr : IsIrretractable s := fun x y hxy ↦ by
    have h0 := congrFun hxy 0
    simpa only [s, theta_apply, elemAbelianTwoMap_apply, add_zero] using h0
  have hbij := (isIrretractable_iff_bijective_retMk hs hc).mp hirr
  have hcard : Nat.card (Ret hs hc) = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective (retMk hs hc) hbij), Nat.card_prod, Nat.card_zmod]
  exact ⟨hs, hc, hnd, hirr, (isIrretractable_iff_retractCon_eq_bot hs hc).mp hirr, hbij, hcard⟩

/-- Infinite retractable witness on `Fin 3 × ℤ`: `s ((a, m), (b, n)) = ((a, m), (b, n - m))` is
a commutative non-degenerate pentagon solution with finite retraction classes of cardinality `3`
and infinite `Ret(S, s)` and `assocPermGroup` (showing `[Finite S]` is needed for
`natCard_retractClass_eq_div`). -/
theorem ret_infinite_finProdInt_example :
    let s : (Fin 3 × ℤ) × (Fin 3 × ℤ) → (Fin 3 × ℤ) × (Fin 3 × ℤ) :=
      fun p ↦ (p.1, (p.2.1, p.2.2 - p.1.2))
    ∃ (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s),
      Infinite (Fin 3 × ℤ) ∧
      ¬ IsIrretractable s ∧
      Infinite (Ret hs hc) ∧
      Infinite (assocPermGroup hnd) ∧
      ∀ x : Fin 3 × ℤ, Nat.card {y : Fin 3 × ℤ // retractCon hs hc x y} = 3 := by
  let s : (Fin 3 × ℤ) × (Fin 3 × ℤ) → (Fin 3 × ℤ) × (Fin 3 × ℤ) :=
    fun p ↦ (p.1, (p.2.1, p.2.2 - p.1.2))
  have hs : IsSolution s := by
    rw [isSolution_iff_equations]
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun ⟨_, m⟩ ⟨_, k⟩ ⟨c, n⟩ ↦ ?_⟩
    simp only [mul_apply, theta_apply, s]
    exact Prod.ext rfl (by dsimp only; omega)
  have hc : YangBaxter.IsCommutative s := isCommutative_of_mul_eq_fst fun _ _ ↦ rfl
  have hnd : IsNondegenerate s := fun ⟨_, m⟩ ↦ by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.1, p.2 + m), fun ⟨b, n⟩ ↦ ?_,
      fun ⟨b, n⟩ ↦ ?_⟩ <;> simp only [theta_apply, s] <;> exact Prod.ext rfl (by dsimp only; omega)
  have hirr : ¬ IsIrretractable s := fun h ↦
    Fin.zero_ne_one (congrArg Prod.fst (h (show theta s ((0 : Fin 3), (0 : ℤ)) = theta s (1, 0)
      from rfl)))
  let toInt : Ret hs hc → ℤ :=
    Ret.lift hs hc (fun p : Fin 3 × ℤ ↦ p.2) fun p q hpq ↦ by
      have h0 := congrFun hpq ((0 : Fin 3), (0 : ℤ))
      simp only [theta_apply, s, zero_sub, Prod.mk.injEq, true_and] at h0
      omega
  let retEquiv : Ret hs hc ≃ ℤ :=
    ⟨toInt, fun m ↦ retMk hs hc (0, m),
      fun q ↦ by
        induction q with | h p =>
        rw [retMk_eq_iff]
        ext ⟨c, n⟩ <;> rfl,
      fun _ ↦ rfl⟩
  have hret_inf : Infinite (Ret hs hc) := (Equiv.infinite_iff retEquiv).mpr inferInstance
  have hg_inf : Infinite (assocPermGroup hnd) :=
    (Equiv.infinite_iff (retEquivAssocPermGroup hs hc hnd).symm).mpr hret_inf
  refine ⟨hs, hc, hnd, inferInstance, hirr, hret_inf, hg_inf, fun x ↦ ?_⟩
  rcases x with ⟨a, m⟩
  let clsEquiv : {y : Fin 3 × ℤ // retractCon hs hc (a, m) y} ≃ Fin 3 :=
    ⟨fun y ↦ y.1.1,
      fun i ↦ ⟨(i, m), (retractCon_iff hs hc (a, m) (i, m)).mpr rfl⟩,
      fun ⟨⟨b, n⟩, hy⟩ ↦ by
        have h0 := congrFun ((retractCon_iff hs hc (a, m) (b, n)).mp hy) ((0 : Fin 3), (0 : ℤ))
        simp only [theta_apply, s, zero_sub, Prod.mk.injEq, true_and] at h0
        exact Subtype.ext (Prod.ext rfl (by change m = n; omega)),
      fun _ ↦ rfl⟩
  rw [Nat.card_congr clsEquiv, Nat.card_fin]

end Witnesses

end Papers.arxiv_2404_13758
