module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Papers.arxiv_2411_19065.ExponentReduction
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Preliminaries and the Footprint Bound for Multivariate Evaluation Codes

This module formalizes Section 2 ("Preliminaries. The Footprint Bound") and Remark 1 of Adrián
Fidalgo-Díaz and Umberto Martínez-Peñas,
*Distributed matrix multiplication with straggler tolerance over very small fields*
(`arXiv:2411.19065v1`).

## Main declarations

* `Papers.arxiv_2411_19065.fieldIdeal`, `Papers.arxiv_2411_19065.QuotientRing`,
  `Papers.arxiv_2411_19065.evalAlgHom`, `Papers.arxiv_2411_19065.quotientRingEvalAlgEquiv`,
  `Papers.arxiv_2411_19065.reducedPolyQuotientLinearEquiv`,
  `Papers.arxiv_2411_19065.quotientRing_mk_eq_iff`,
  `Papers.arxiv_2411_19065.quotientRing_mk_monomial_mul`:
  the quotient algebra $\mathcal{R} = \mathbb{F}_q[x_1, \ldots, x_\ell]/(x_1^q - x_1, \ldots,
  x_\ell^q - x_\ell)$, its evaluation isomorphism with functions $\mathbb{F}_q^\ell \to
  \mathbb{F}_q$ and reduced polynomials, and Remark 1.
* `Papers.arxiv_2411_19065.restrictedFootprint`, `Papers.arxiv_2411_19065.footprintDelta`,
  `Papers.arxiv_2411_19065.zeroSet`, `Papers.arxiv_2411_19065.card_zeroSet_le_footprintDelta`,
  `Papers.arxiv_2411_19065.subspaceFootprintDelta`,
  `Papers.arxiv_2411_19065.card_zeroSet_le_subspaceFootprintDelta`:
  restricted footprint $\Delta_{q,\prec}(f)$, Geil–Høholdt footprint bound
  $|Z(f)| \le \delta(f) \le \delta(\mathcal{V})$, and quotient-ring versions.
* `Papers.arxiv_2411_19065.subspaceEvalLinearMap`,
  `Papers.arxiv_2411_19065.injective_subspaceEval_of_card_gt`,
  `Papers.arxiv_2411_19065.interpMatrix`,
  `Papers.arxiv_2411_19065.interpMatrix_hasRightInverse_iff_injective_subspaceEval`,
  `Papers.arxiv_2411_19065.exists_rightInverse_interpMatrix`:
  evaluation map injectivity and right inverse of the interpolation matrix $G$ (Eq. (1)).
* `Papers.arxiv_2411_19065.monomialSubspace`,
  `Papers.arxiv_2411_19065.subspaceFootprintDelta_monomialSubspace_eq`,
  `Papers.arxiv_2411_19065.not_card_zeroSet_eq_subspaceFootprintDelta_general`,
  `Papers.arxiv_2411_19065.exists_card_zeroSet_eq_subspaceFootprintDelta_of_downwardClosed`:
  monomial-subspace footprint identity $\delta(\mathcal{V}) = q^\ell - \mathrm{FB}(S)$ and the
  end-of-Section-2 sharpness remark.

## Source correspondence

* Section 2 (`\label{section:preliminaries}`, lines 76–110) and Remark 1
  (`\label{remark:ring_of_functions}`,
  lines 154–156).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MvPolynomial Submodule
open scoped BigOperators MonomialOrder

namespace Papers.arxiv_2411_19065

/-! ### Part 1. The quotient $\mathbb{F}_q$-algebra $\mathcal{R}$ and evaluation isomorphism -/

/-- The ideal $(x_1^{|F|} - x_1, \ldots, x_\ell^{|F|} - x_\ell)$ of
`MvPolynomial (Fin ℓ) F` over a finite field $F$. -/
def fieldIdeal (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : Ideal (MvPolynomial (Fin ℓ) F) :=
  Ideal.span (Set.range fun j : Fin ℓ ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)

/-- Definitional formula for `fieldIdeal`. -/
theorem fieldIdeal_def (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : fieldIdeal F ℓ =
    Ideal.span (Set.range fun j : Fin ℓ ↦ MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j) :=
  (rfl)

/-- The quotient $F$-algebra
$\mathcal{R} = F[x_1, \ldots, x_\ell] / (x_1^{|F|} - x_1, \ldots, x_\ell^{|F|} - x_\ell)$. -/
abbrev QuotientRing (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) : Type _ :=
  MvPolynomial (Fin ℓ) F ⧸ fieldIdeal F ℓ

/-- Multivariate polynomial evaluation packaged as an $F$-algebra homomorphism
`MvPolynomial (Fin ℓ) F →ₐ[F] ((Fin ℓ → F) → F)`. -/
def evalAlgHom (F : Type*) [CommSemiring F] (ℓ : ℕ) :
    MvPolynomial (Fin ℓ) F →ₐ[F] ((Fin ℓ → F) → F) := MvPolynomial.aeval (fun j x ↦ x j)

/-- Definitional formula for `evalAlgHom`. -/
theorem evalAlgHom_def (F : Type*) [CommSemiring F] (ℓ : ℕ) :
    evalAlgHom F ℓ = MvPolynomial.aeval (fun j x ↦ x j) := (rfl)

/-- Pointwise evaluation of `evalAlgHom F ℓ`. -/
@[simp, grind =]
theorem evalAlgHom_apply (F : Type*) [CommSemiring F] (ℓ : ℕ)
    (f : MvPolynomial (Fin ℓ) F) (x : Fin ℓ → F) :
    evalAlgHom F ℓ f x = MvPolynomial.eval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAlgHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Pi.mul_apply, hp, evalAlgHom, MvPolynomial.aeval_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X]

/-- The canonical $F$-algebra isomorphism between the quotient ring
$\mathcal{R} = F[x_1, \ldots, x_\ell]/(x_1^{|F|} - x_1, \ldots, x_\ell^{|F|} - x_\ell)$
and the ring of functions `(Fin ℓ → F) → F`. -/
def quotientRingEvalAlgEquiv (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    QuotientRing F ℓ ≃ₐ[F] ((Fin ℓ → F) → F) :=
  have hker : RingHom.ker (evalAlgHom F ℓ : MvPolynomial (Fin ℓ) F →+* ((Fin ℓ → F) → F)) =
      fieldIdeal F ℓ := TauCeti.ker_evalFuncLinearMap_eq_fieldIdeal F ℓ
  have hI : ∀ a : MvPolynomial (Fin ℓ) F, a ∈ fieldIdeal F ℓ → evalAlgHom F ℓ a = 0 := by
    intro a ha; rw [← hker, RingHom.mem_ker] at ha; exact ha
  AlgEquiv.ofBijective (Ideal.Quotient.liftₐ (fieldIdeal F ℓ) (evalAlgHom F ℓ) hI)
    ⟨(Ideal.injective_lift_iff hI).mpr hker, fun g ↦ by
      obtain ⟨p, hp⟩ := TauCeti.surjective_evalFuncLinearMap_domRestrict F ℓ g
      refine ⟨Ideal.Quotient.mk (fieldIdeal F ℓ) p.1, ?_⟩
      ext x; change evalAlgHom F ℓ p.1 x = g x
      rw [evalAlgHom_apply, ← TauCeti.evalFuncLinearMap_apply]; exact congrFun hp x⟩

/-- Evaluating `quotientRingEvalAlgEquiv F ℓ` on a quotient class `Ideal.Quotient.mk _ f` gives
`evalAlgHom F ℓ f`. -/
@[simp]
theorem quotientRingEvalAlgEquiv_mk (F : Type*) [Field F] [Fintype F] (ℓ : ℕ)
    (f : MvPolynomial (Fin ℓ) F) :
    quotientRingEvalAlgEquiv F ℓ (Ideal.Quotient.mk (fieldIdeal F ℓ) f) = evalAlgHom F ℓ f := (rfl)

/-- The canonical $F$-linear equivalence between the submodule of reduced multivariate polynomials
`TauCeti.reducedMvPolySubmodule F ℓ` and the quotient ring `QuotientRing F ℓ`. -/
def reducedPolyQuotientLinearEquiv (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) :
    TauCeti.reducedMvPolySubmodule F ℓ ≃ₗ[F] QuotientRing F ℓ :=
  (TauCeti.reducedMvPolyEvalEquiv F ℓ).trans (quotientRingEvalAlgEquiv F ℓ).symm.toLinearEquiv

/-- `reducedPolyQuotientLinearEquiv F ℓ` maps each reduced polynomial `f` to its quotient class
`Ideal.Quotient.mk (fieldIdeal F ℓ) f.1`. -/
@[simp]
theorem reducedPolyQuotientLinearEquiv_apply (F : Type*) [Field F] [Fintype F] (ℓ : ℕ)
    (f : TauCeti.reducedMvPolySubmodule F ℓ) :
    reducedPolyQuotientLinearEquiv F ℓ f = Ideal.Quotient.mk (fieldIdeal F ℓ) f.1 := by
  apply (quotientRingEvalAlgEquiv F ℓ).injective
  change quotientRingEvalAlgEquiv F ℓ
      ((quotientRingEvalAlgEquiv F ℓ).symm (TauCeti.reducedMvPolyEvalEquiv F ℓ f)) =
    quotientRingEvalAlgEquiv F ℓ (Ideal.Quotient.mk (fieldIdeal F ℓ) f.1)
  rw [AlgEquiv.apply_symm_apply, quotientRingEvalAlgEquiv_mk]; ext x; simp

/-- Evaluating the canonical reduced representative of $f \in \mathcal{R}$ at $x \in F^\ell$
agrees with `quotientRingEvalAlgEquiv F ℓ f x`. -/
@[simp]
theorem eval_reducedPolyQuotientLinearEquiv_symm (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (f : QuotientRing F ℓ) (x : Fin ℓ → F) :
    MvPolynomial.eval x ((reducedPolyQuotientLinearEquiv F ℓ).symm f).1 =
      quotientRingEvalAlgEquiv F ℓ f x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective f
  have h1 : (reducedPolyQuotientLinearEquiv F ℓ).symm
      (Ideal.Quotient.mk (fieldIdeal F ℓ) r) =
      (TauCeti.reducedMvPolyEvalEquiv F ℓ).symm (evalAlgHom F ℓ r) := rfl
  rw [h1, TauCeti.eval_reducedMvPolyEvalEquiv_symm, quotientRingEvalAlgEquiv_mk]

/-- **Remark 1 (`\label{remark:ring_of_functions}`, part 1)**: two polynomials $f, g$ represent the
same class in $\mathcal{R}$ if and only if they define the same function on $F^\ell$. -/
theorem quotientRing_mk_eq_iff (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (f g : MvPolynomial (Fin ℓ) F) :
    Ideal.Quotient.mk (fieldIdeal F ℓ) f = Ideal.Quotient.mk (fieldIdeal F ℓ) g ↔
      ∀ x : Fin ℓ → F, MvPolynomial.eval x f = MvPolynomial.eval x g := by
  rw [← (quotientRingEvalAlgEquiv F ℓ).injective.eq_iff]
  simp only [quotientRingEvalAlgEquiv_mk, funext_iff, evalAlgHom_apply]

/-- **Remark 1 (`\label{remark:ring_of_functions}`, part 2)**: for all reduced exponent tuples
$\mathbf{a}, \mathbf{b} \in \mathbb{N}_{<|F|}^\ell$, the monomial product $x^{\mathbf{a}}
x^{\mathbf{b}}$ reduces in $\mathcal{R}$ to $x^{(\mathbf{a} + \mathbf{b})_{|F|}}$. -/
theorem quotientRing_mk_monomial_mul (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    {a b : Fin ℓ → ℕ} (ha : a ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : b ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    Ideal.Quotient.mk (fieldIdeal F ℓ)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : F)) *
      Ideal.Quotient.mk (fieldIdeal F ℓ)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b) (1 : F)) =
      Ideal.Quotient.mk (fieldIdeal F ℓ)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (reduceExpVec (Fintype.card F) (a + b))) (1 : F)) := by
  rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one, quotientRing_mk_eq_iff]
  intro x
  have h1 := congrFun (monomialFun_add_eq_monomialFun_reduceExpVec ha hb) x
  have hev : Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm b =
      Finsupp.equivFunOnFinite.symm (a + b) := by ext j; simp
  rw [hev, ← TauCeti.evalFuncLinearMap_apply F ℓ, TauCeti.evalFuncLinearMap_monomial_one,
    ← TauCeti.evalFuncLinearMap_apply F ℓ, TauCeti.evalFuncLinearMap_monomial_one]
  simpa using h1

/-! ### Part 2. Restricted footprint $\Delta_{q,\prec}(f)$ and $\delta(f)$ -/

/-- The restricted footprint $\Delta_{q,\prec}(f)$ of a multivariate polynomial $f$ with respect
to a monomial ordering `m : MonomialOrder (Fin ℓ)`, consisting of all reduced exponent tuples
$a \in \mathbb{N}_{<q}^\ell$ not divisible by the leading monomial of $f$. -/
def restrictedFootprint (q : ℕ) {ℓ : ℕ} {F : Type*} [CommSemiring F]
    (m : MonomialOrder (Fin ℓ)) (f : MvPolynomial (Fin ℓ) F) : Finset (Fin ℓ → ℕ) :=
  (TauCeti.reducedExponents q ℓ).filter (fun a ↦ ¬ (∀ i : Fin ℓ, m.degree f i ≤ a i))

/-- Definitional formula for `restrictedFootprint`. -/
theorem restrictedFootprint_def (q : ℕ) {ℓ : ℕ} {F : Type*} [CommSemiring F]
    (m : MonomialOrder (Fin ℓ)) (f : MvPolynomial (Fin ℓ) F) : restrictedFootprint q m f =
    (TauCeti.reducedExponents q ℓ).filter (fun a ↦ ¬ (∀ i : Fin ℓ, m.degree f i ≤ a i)) := (rfl)

/-- Membership in `restrictedFootprint q m f`. -/
@[simp, grind =]
theorem mem_restrictedFootprint_iff {q ℓ : ℕ} {F : Type*} [CommSemiring F]
    {m : MonomialOrder (Fin ℓ)} {f : MvPolynomial (Fin ℓ) F} {a : Fin ℓ → ℕ} :
    a ∈ restrictedFootprint q m f ↔
      a ∈ TauCeti.reducedExponents q ℓ ∧ ¬ (∀ i : Fin ℓ, m.degree f i ≤ a i) := by
  simp [restrictedFootprint]

/-- Over a field $F$, for any nonzero polynomial $f \neq 0$, an exponent tuple $a$ belongs to
$\Delta_{q,\prec}(f)$ if and only if $a \in \mathbb{N}_{<q}^\ell$ and $x^a$ does not belong to the
principal ideal $(\mathrm{LT}_\prec(f))$ generated by the leading term of $f$. -/
theorem mem_restrictedFootprint_iff_monomial_notMem_span_leadingTerm {q ℓ : ℕ}
    {F : Type*} [Field F] (m : MonomialOrder (Fin ℓ)) {f : MvPolynomial (Fin ℓ) F} (hf : f ≠ 0)
    {a : Fin ℓ → ℕ} : a ∈ restrictedFootprint q m f ↔ a ∈ TauCeti.reducedExponents q ℓ ∧
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : F) ∉
        Ideal.span {m.leadingTerm f} := by
  rw [mem_restrictedFootprint_iff]; refine and_congr_right' (not_congr ?_)
  let a₀ : Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have hlc : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
  constructor
  · intro hle; rw [Ideal.mem_span_singleton]
    have hdeg_le : m.degree f ≤ a₀ := fun i ↦ hle i
    refine ⟨MvPolynomial.monomial (a₀ - m.degree f) (m.leadingCoeff f)⁻¹, ?_⟩
    rw [MonomialOrder.leadingTerm, MvPolynomial.monomial_mul_monomial,
      add_tsub_cancel_of_le hdeg_le, mul_inv_cancel₀ hlc]
  · intro hmem i; rw [Ideal.mem_span_singleton] at hmem; rcases hmem with ⟨g, hg⟩
    have hcoeff : (m.leadingTerm f * g).coeff a₀ ≠ 0 := by
      rw [← hg, MvPolynomial.coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
    rw [MonomialOrder.leadingTerm, MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨p, hp_antidiag, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hp1_ne : (MvPolynomial.monomial (m.degree f) (m.leadingCoeff f)).coeff p.1 ≠ 0 :=
      left_ne_zero_of_mul hp_ne
    rw [MvPolynomial.coeff_monomial] at hp1_ne; split_ifs at hp1_ne with hp1_eq
    · have hsum : m.degree f + p.2 = a₀ := by
        rw [hp1_eq]; exact Finset.mem_antidiagonal.mp hp_antidiag
      have hi : m.degree f i + p.2 i = a i := DFunLike.congr_fun hsum i; omega
    · exact absurd rfl hp1_ne

/-- The restricted footprint size $\delta(f) = |\Delta_{|F|,\prec}(f)|$ of a polynomial $f$ over
a finite field $F$. -/
def footprintDelta (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (f : MvPolynomial (Fin ℓ) F) : ℕ :=
  #(restrictedFootprint (Fintype.card F) m f)

/-- Definitional formula for `footprintDelta`. -/
theorem footprintDelta_def (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (f : MvPolynomial (Fin ℓ) F) :
    footprintDelta F m f = #(restrictedFootprint (Fintype.card F) m f) := (rfl)

/-- For any reduced polynomial $f \in \mathrm{reducedMvPolySubmodule}\, F\, \ell$, each coordinate
of its leading degree $m.\mathrm{degree}(f)$ is strictly less than $|F|$. -/
theorem degree_lt_card_of_mem_reducedMvPolySubmodule {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (f : TauCeti.reducedMvPolySubmodule F ℓ) (i : Fin ℓ) :
    m.degree f.1 i < Fintype.card F := by
  by_cases hf : f.1 = 0
  · rw [hf, m.degree_zero, Finsupp.zero_apply]; exact Fintype.card_pos
  · exact TauCeti.mem_reducedMvPolySubmodule_iff.mp f.2 (m.degree f.1) (m.degree_mem_support hf) i

/-- For any reduced polynomial $f$, the restricted footprint size equals
$\delta(f) = |F|^\ell - \prod_{i=1}^\ell (|F| - \mathrm{deg}_\prec(f)_i)$. -/
theorem footprintDelta_eq_sub_pointFootprint (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (f : TauCeti.reducedMvPolySubmodule F ℓ) :
    footprintDelta F m f.1 =
      Fintype.card F ^ ℓ - pointFootprint (Fintype.card F) (fun i ↦ m.degree f.1 i) := by
  classical
  let C : Finset (Fin ℓ → ℕ) :=
    (TauCeti.reducedExponents (Fintype.card F) ℓ).filter (fun a ↦ ∀ i : Fin ℓ, m.degree f.1 i ≤ a i)
  have hC_eq : C =
      Fintype.piFinset (fun i : Fin ℓ ↦ Finset.Ico (m.degree f.1 i) (Fintype.card F)) := by
    ext a
    simp only [C, Finset.mem_filter, TauCeti.mem_reducedExponents_iff, Fintype.mem_piFinset,
      Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
  have hC_card : #C = pointFootprint (Fintype.card F) (fun i ↦ m.degree f.1 i) := by
    rw [hC_eq, Fintype.card_piFinset, pointFootprint_def]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hsum : #C + footprintDelta F m f.1 = Fintype.card F ^ ℓ := by
    rw [footprintDelta_def, restrictedFootprint_def,
      Finset.card_filter_add_card_filter_not, TauCeti.card_reducedExponents]
  rw [hC_card] at hsum; omega

/-! ### Part 3. Zero set $Z(f)$ and the Geil–Høholdt Footprint Bound -/

/-- The zero set $Z(f) = \{x \in F^\ell \mid f(x) = 0\}$ of a multivariate polynomial $f$ over a
finite commutative semiring $F$. -/
def zeroSet (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
    (f : MvPolynomial (Fin ℓ) F) : Finset (Fin ℓ → F) :=
  Finset.univ.filter (fun x ↦ MvPolynomial.eval x f = 0)

/-- Definitional formula for `zeroSet`. -/
theorem zeroSet_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
    (f : MvPolynomial (Fin ℓ) F) :
    zeroSet F f = Finset.univ.filter (fun x ↦ MvPolynomial.eval x f = 0) := (rfl)

/-- Membership in `zeroSet F f`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
    {f : MvPolynomial (Fin ℓ) F} {x : Fin ℓ → F} :
    x ∈ zeroSet F f ↔ MvPolynomial.eval x f = 0 := by simp [zeroSet]

private def restrictEvalLinearMap (F : Type*) [CommSemiring F] {ℓ : ℕ}
    (Z : Finset (Fin ℓ → F)) : MvPolynomial (Fin ℓ) F →ₗ[F] (Z → F) where
  toFun p x := MvPolynomial.eval x.1 p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp [MvPolynomial.smul_eval]

@[simp]
private lemma restrictEvalLinearMap_apply (F : Type*) [CommSemiring F] {ℓ : ℕ}
    (Z : Finset (Fin ℓ → F)) (p : MvPolynomial (Fin ℓ) F) (x : Z) :
    restrictEvalLinearMap F Z p x = MvPolynomial.eval x.1 p := (rfl)

private lemma surjective_restrictEvalLinearMap (F : Type*) [Field F] [Finite F]
    {ℓ : ℕ} (Z : Finset (Fin ℓ → F)) : Function.Surjective (restrictEvalLinearMap F Z) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro g
  let g' : (Fin ℓ → F) → F := fun x ↦ if hx : x ∈ Z then g ⟨x, hx⟩ else 0
  obtain ⟨p, hp⟩ := TauCeti.surjective_evalFuncLinearMap_domRestrict F ℓ g'
  refine ⟨p.1, ?_⟩; ext ⟨x, hx⟩
  have hpx := congrFun hp x
  simp only [LinearMap.domRestrict_apply, TauCeti.evalFuncLinearMap_apply, g',
    dite_eq_left hx] at hpx
  exact hpx

private lemma eval_monomial_sub_single_card_sub_one {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {d : Fin ℓ →₀ ℕ} {i : Fin ℓ} (hi : Fintype.card F ≤ d i) (x : Fin ℓ → F) :
    MvPolynomial.eval x (MvPolynomial.monomial (d - Finsupp.single i (Fintype.card F - 1)) 1) =
      MvPolynomial.eval x (MvPolynomial.monomial d 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [← TauCeti.evalFuncLinearMap_apply F ℓ, ← TauCeti.evalFuncLinearMap_apply F ℓ,
    TauCeti.evalFuncLinearMap_monomial_one, TauCeti.evalFuncLinearMap_monomial_one,
    TauCeti.monomialFun_apply, TauCeti.monomialFun_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hsplit : d j = (d j - Fintype.card F) + Fintype.card F := by omega
    have hsub : d j - (Fintype.card F - 1) = (d j - Fintype.card F) + 1 := by omega
    conv_rhs => rw [hsplit, pow_add, FiniteField.pow_card, ← pow_succ]
    rw [hsub]
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]

private lemma restrictEvalLinearMap_mem_span_restrictedFootprint {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {f : MvPolynomial (Fin ℓ) F} (hf : f ≠ 0)
    (p : MvPolynomial (Fin ℓ) F) :
    restrictEvalLinearMap F (zeroSet F f) p ∈
      Submodule.span F (Set.range fun a : {a // a ∈ restrictedFootprint (Fintype.card F) m f} ↦
        restrictEvalLinearMap F (zeroSet F f)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) 1)) := by
  classical
  let Z := zeroSet F f
  let S : Submodule F (Z → F) := Submodule.span F
    (Set.range fun a : {a // a ∈ restrictedFootprint (Fintype.card F) m f} ↦
      restrictEvalLinearMap F Z (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) 1))
  change restrictEvalLinearMap F Z p ∈ S
  suffices hmain : ∀ (w : WithBot m.syn) (p : MvPolynomial (Fin ℓ) F),
      m.toWithBotSyn (m.withBotDegree p) = w → restrictEvalLinearMap F Z p ∈ S from hmain _ p rfl
  intro w; induction w using WellFoundedLT.induction with
  | ind w ih =>
    intro p hw; subst hw
    by_cases hp : p = 0
    · subst hp; rw [map_zero]; exact S.zero_mem
    · let d : Fin ℓ →₀ ℕ := m.degree p
      have hdecomp : p = (p - m.leadingTerm p) +
          m.leadingCoeff p • MvPolynomial.monomial d (1 : F) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact (sub_add_cancel p (m.leadingTerm p)).symm
      have hrem_lt : m.toWithBotSyn (m.withBotDegree (p - m.leadingTerm p)) <
          m.toWithBotSyn (m.withBotDegree p) := by
        refine m.withBotDegree_sub_lt hp (by simp) ?_
        rw [MonomialOrder.leadingTerm, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      rw [hdecomp, map_add, map_smul]
      refine S.add_mem (ih _ hrem_lt _ rfl) (S.smul_mem _ ?_)
      have hdeg_p : m.toWithBotSyn (m.withBotDegree p) = ↑(m.toSyn d) := by
        rw [m.withBotDegree_eq, ite_eq_right hp, m.toWithBotSyn_apply_coe]
      by_cases hred : ∀ i : Fin ℓ, d i < Fintype.card F
      · by_cases hdiv : ∀ i : Fin ℓ, m.degree f i ≤ d i
        · let u : Fin ℓ →₀ ℕ := d - m.degree f
          have hu_add : u + m.degree f = d := tsub_add_cancel_of_le hdiv
          have hlc_f : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
          let g : MvPolynomial (Fin ℓ) F := MvPolynomial.monomial u (m.leadingCoeff f)⁻¹ * f
          have hg_eval : restrictEvalLinearMap F Z g = 0 := by
            ext ⟨x, hx⟩; simp [g, mem_zeroSet_iff.mp hx]
          have hmon_ne : MvPolynomial.monomial u (m.leadingCoeff f)⁻¹ ≠ 0 := by
            rw [Ne, MvPolynomial.monomial_eq_zero, inv_eq_zero]; exact hlc_f
          have hdeg_g : m.degree g = d := by
            rw [m.degree_mul hmon_ne hf, m.degree_monomial, ite_eq_right (inv_ne_zero hlc_f),
              hu_add]
          have hlc_g : m.leadingCoeff g = 1 := by
            rw [m.leadingCoeff_mul, m.leadingCoeff_monomial, inv_mul_cancel₀ hlc_f]
          have hg_ne : g ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (by rw [hlc_g]; exact one_ne_zero)
          have hmon_d_ne : (MvPolynomial.monomial d (1 : F)) ≠ 0 := by
            rw [Ne, MvPolynomial.monomial_eq_zero]; exact one_ne_zero
          have hdeg_mon_d : m.degree (MvPolynomial.monomial d (1 : F)) = d := by
            rw [m.degree_monomial, ite_eq_right one_ne_zero]
          have hw_mon_d : m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : F))) =
              m.toWithBotSyn (m.withBotDegree p) := by
            rw [m.withBotDegree_eq, ite_eq_right hmon_d_ne, hdeg_mon_d, m.toWithBotSyn_apply_coe,
              hdeg_p]
          have hw_g : m.toWithBotSyn (m.withBotDegree g) ≤
              m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : F))) := by
            rw [m.withBotDegree_eq, ite_eq_right hg_ne, hdeg_g, m.toWithBotSyn_apply_coe, hw_mon_d,
              hdeg_p]
          have hsub_lt : m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : F) - g)) <
              m.toWithBotSyn (m.withBotDegree p) := by
            rw [← hw_mon_d]; refine m.withBotDegree_sub_lt hmon_d_ne hw_g ?_
            rw [hdeg_mon_d, ← hdeg_g, ← MonomialOrder.leadingCoeff, hlc_g,
              m.leadingCoeff_monomial]
          have heq_eval : restrictEvalLinearMap F Z (MvPolynomial.monomial d (1 : F)) =
              restrictEvalLinearMap F Z (MvPolynomial.monomial d (1 : F) - g) := by
            rw [map_sub, hg_eval, sub_zero]
          rw [heq_eval]; exact ih _ hsub_lt _ rfl
        · have hd_mem : (d : Fin ℓ → ℕ) ∈ restrictedFootprint (Fintype.card F) m f :=
            mem_restrictedFootprint_iff.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr hred, hdiv⟩
          have hsymm : Finsupp.equivFunOnFinite.symm (d : Fin ℓ → ℕ) = d :=
            Finsupp.equivFunOnFinite.symm_apply_apply d
          refine Submodule.subset_span ⟨⟨d, hd_mem⟩, ?_⟩; simp [hsymm]
      · push Not at hred; rcases hred with ⟨i, hi⟩
        have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
        let d' : Fin ℓ →₀ ℕ := d - Finsupp.single i (Fintype.card F - 1)
        have hd'_lt_d : d' < d := by
          refine lt_of_le_of_ne tsub_le_self fun h ↦ ?_
          have hi' : d' i = d i := DFunLike.congr_fun h i
          simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same] at hi'; omega
        have hmon_d'_ne : (MvPolynomial.monomial d' (1 : F)) ≠ 0 := by
          rw [Ne, MvPolynomial.monomial_eq_zero]; exact one_ne_zero
        have hw_d'_lt : m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d' (1 : F))) <
            m.toWithBotSyn (m.withBotDegree p) := by
          rw [m.withBotDegree_eq, ite_eq_right hmon_d'_ne, m.degree_monomial,
            ite_eq_right one_ne_zero, m.toWithBotSyn_apply_coe, hdeg_p, WithBot.coe_lt_coe]
          exact m.toSyn_strictMono hd'_lt_d
        have heq_eval : restrictEvalLinearMap F Z (MvPolynomial.monomial d (1 : F)) =
            restrictEvalLinearMap F Z (MvPolynomial.monomial d' (1 : F)) := by
          ext ⟨x, _⟩; exact (eval_monomial_sub_single_card_sub_one hi x).symm
        rw [heq_eval]; exact ih _ hw_d'_lt _ rfl

/-- **Geil–Høholdt Footprint Bound** for any nonzero multivariate polynomial $f \neq 0$ over a
finite field $F$: the number of zeros $|Z(f)|$ of $f$ in $F^\ell$ is at most
$\delta(f) = |\Delta_{|F|,\prec}(f)|$. -/
theorem card_zeroSet_le_footprintDelta_of_ne_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {f : MvPolynomial (Fin ℓ) F}
    (hf : f ≠ 0) : #(zeroSet F f) ≤ footprintDelta F m f := by
  let Z := zeroSet F f
  let v : {a // a ∈ restrictedFootprint (Fintype.card F) m f} → (Z → F) :=
    fun a ↦ restrictEvalLinearMap F Z (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) 1)
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro g _
    obtain ⟨p, rfl⟩ := surjective_restrictEvalLinearMap F Z g
    exact restrictEvalLinearMap_mem_span_restrictedFootprint m hf p
  have hle := finrank_le_of_span_eq_top hspan
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hle; exact hle

/-- **Geil–Høholdt Footprint Bound** for any nonzero reduced polynomial
$f \in \mathrm{reducedMvPolySubmodule}\, F\, \ell \setminus \{0\}$: $|Z(f)| \le \delta(f)$. -/
theorem card_zeroSet_le_footprintDelta (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {f : TauCeti.reducedMvPolySubmodule F ℓ} (hf : f ≠ 0) :
    #(zeroSet F f.1) ≤ footprintDelta F m f.1 :=
  card_zeroSet_le_footprintDelta_of_ne_zero F m (fun h ↦ hf (Subtype.ext h))

private instance instFintypeReducedMvPolySubmodule (F : Type*) [Field F] [Fintype F]
    (ℓ : ℕ) : Fintype (TauCeti.reducedMvPolySubmodule F ℓ) := by
  classical
  exact Fintype.ofEquiv ((Fin ℓ → F) → F) (TauCeti.reducedMvPolyEvalEquiv F ℓ).symm.toEquiv

/-- The maximum footprint bound $\delta(\mathcal{V}) = \max \{\delta(f) \mid f \in \mathcal{V}
\setminus \{0\}\}$ of an $F$-linear subspace $\mathcal{V} \subseteq
\mathrm{reducedMvPolySubmodule}\, F\, \ell$ (with $\delta(\{0\}) = 0$). -/
def subspaceFootprintDelta (F : Type*) [Field F] [Fintype F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ))
    (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ)) : ℕ := by
  classical
  exact if h : (Finset.univ.filter (fun f : V ↦ f ≠ 0)).Nonempty then
    (Finset.univ.filter (fun f : V ↦ f ≠ 0)).sup' h (fun f ↦ footprintDelta F m f.1.1) else 0

/-- For every nonzero element $f \in \mathcal{V} \setminus \{0\}$,
$\delta(f) \le \delta(\mathcal{V})$. -/
theorem footprintDelta_le_subspaceFootprintDelta (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    {f : TauCeti.reducedMvPolySubmodule F ℓ} (hfV : f ∈ V) (hf0 : f ≠ 0) :
    footprintDelta F m f.1 ≤ subspaceFootprintDelta F m V := by
  classical
  let fV : V := ⟨f, hfV⟩
  have hfV_ne : fV ≠ 0 := fun h ↦ hf0 (congrArg Subtype.val h)
  have hmem : fV ∈ (Finset.univ : Finset V).filter (fun g : V ↦ g ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ fV, hfV_ne⟩
  have hne : ((Finset.univ : Finset V).filter (fun g : V ↦ g ≠ 0)).Nonempty := ⟨fV, hmem⟩
  unfold subspaceFootprintDelta; rw [dite_eq_left hne]
  exact Finset.le_sup' (fun g : V ↦ footprintDelta F m g.1.1) hmem

/-- **Subspace Footprint Bound**: for every nonzero element $f \in \mathcal{V} \setminus \{0\}$,
$|Z(f)| \le \delta(\mathcal{V})$. -/
theorem card_zeroSet_le_subspaceFootprintDelta (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    {f : TauCeti.reducedMvPolySubmodule F ℓ} (hfV : f ∈ V) (hf0 : f ≠ 0) :
    #(zeroSet F f.1) ≤ subspaceFootprintDelta F m V :=
  (card_zeroSet_le_footprintDelta F m hf0).trans
    (footprintDelta_le_subspaceFootprintDelta F m V hfV hf0)

/-- Restricted footprint bound $\delta(f)$ of an element $f \in \mathcal{R}$ via its canonical
reduced representative. -/
def quotientFootprintDelta (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (f : QuotientRing F ℓ) : ℕ :=
  footprintDelta F m ((reducedPolyQuotientLinearEquiv F ℓ).symm f).1

/-- Zero set $Z(f) = \{x \in F^\ell \mid f(x) = 0\}$ of an element $f \in \mathcal{R}$. -/
def quotientZeroSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
    (f : QuotientRing F ℓ) : Finset (Fin ℓ → F) :=
  zeroSet F ((reducedPolyQuotientLinearEquiv F ℓ).symm f).1

/-- Membership in `quotientZeroSet F f`. -/
@[simp, grind =]
theorem mem_quotientZeroSet_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ : ℕ}
    {f : QuotientRing F ℓ} {x : Fin ℓ → F} :
    x ∈ quotientZeroSet F f ↔ quotientRingEvalAlgEquiv F ℓ f x = 0 := by
  simp [quotientZeroSet, mem_zeroSet_iff]

/-- Subspace footprint bound $\delta(\mathcal{V})$ for an $F$-subspace
$\mathcal{V} \subseteq \mathcal{R}$. -/
def quotientSubspaceFootprintDelta (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (QuotientRing F ℓ)) : ℕ :=
  subspaceFootprintDelta F m (V.map (reducedPolyQuotientLinearEquiv F ℓ).symm.toLinearMap)

/-- **Lemma 1 on $\mathcal{R}$**: for every nonzero
$f \in \mathcal{R} \setminus \{0\}$, $|Z(f)| \le \delta(f)$. -/
theorem card_quotientZeroSet_le_quotientFootprintDelta (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) {f : QuotientRing F ℓ} (hf : f ≠ 0) :
    #(quotientZeroSet F f) ≤ quotientFootprintDelta F m f :=
  card_zeroSet_le_footprintDelta F m (by simpa using hf)

/-- **Lemma 1 on subspaces $\mathcal{V} \subseteq \mathcal{R}$**:
for every nonzero $f \in \mathcal{V} \setminus \{0\}$, $|Z(f)| \le \delta(\mathcal{V})$. -/
theorem card_quotientZeroSet_le_quotientSubspaceFootprintDelta (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ)) (V : Submodule F (QuotientRing F ℓ))
    {f : QuotientRing F ℓ} (hfV : f ∈ V) (hf0 : f ≠ 0) :
    #(quotientZeroSet F f) ≤ quotientSubspaceFootprintDelta F m V :=
  card_zeroSet_le_subspaceFootprintDelta F m _ ⟨f, hfV, rfl⟩ (by simpa using hf0)

/-! ### Part 4. Unique interpolation and right inverse of the interpolation matrix $G$ -/

/-- If $f \in \mathcal{V}$ vanishes on a finite set of points $P \subseteq F^\ell$ of cardinality
$|P| > \delta(\mathcal{V})$, then $f = 0$. -/
theorem eq_zero_of_eval_eq_zero_on_card_gt (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    {f : TauCeti.reducedMvPolySubmodule F ℓ} (hfV : f ∈ V)
    {P : Finset (Fin ℓ → F)} (hP : subspaceFootprintDelta F m V < #P)
    (heval : ∀ x ∈ P, MvPolynomial.eval x f.1 = 0) : f = 0 := by
  classical
  by_contra hf0
  have hsub : P ⊆ zeroSet F f.1 := fun x hx ↦ mem_zeroSet_iff.mpr (heval x hx)
  have hle : #P ≤ subspaceFootprintDelta F m V :=
    (Finset.card_le_card hsub).trans (card_zeroSet_le_subspaceFootprintDelta F m V hfV hf0)
  omega

/-- The evaluation $F$-linear map $\mathrm{ev}_P : \mathcal{V} \to F^N$ sending $f \in \mathcal{V}$
to $(f(P_1), \ldots, f(P_N))$. -/
def subspaceEvalLinearMap (F : Type*) [Field F] [Fintype F] {ℓ N : ℕ}
    (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    (P : Fin N → (Fin ℓ → F)) : V →ₗ[F] (Fin N → F) where
  toFun f j := MvPolynomial.eval (P j) f.1.1
  map_add' f g := by ext j; simp
  map_smul' c f := by ext j; simp [MvPolynomial.smul_eval]

/-- Definitional formula for `subspaceEvalLinearMap`. -/
theorem subspaceEvalLinearMap_def (F : Type*) [Field F] [Fintype F] {ℓ N : ℕ}
    (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ)) (P : Fin N → (Fin ℓ → F)) :
    subspaceEvalLinearMap F V P =
      { toFun := fun f j ↦ MvPolynomial.eval (P j) f.1.1
        map_add' := fun f g ↦ by ext j; simp
        map_smul' := fun c f ↦ by ext j; simp [MvPolynomial.smul_eval] } := (rfl)

/-- Coordinate evaluation of `subspaceEvalLinearMap`. -/
@[simp, grind =]
theorem subspaceEvalLinearMap_apply (F : Type*) [Field F] [Fintype F] {ℓ N : ℕ}
    (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    (P : Fin N → (Fin ℓ → F)) (f : V) (j : Fin N) :
    subspaceEvalLinearMap F V P f j = MvPolynomial.eval (P j) f.1.1 := (rfl)

/-- For any injective family of $N > \delta(\mathcal{V})$ evaluation points
$P : \mathrm{Fin}\, N \to F^\ell$, the evaluation linear map
`subspaceEvalLinearMap F V P` is injective. -/
theorem injective_subspaceEval_of_card_gt (F : Type*) [Field F] [Fintype F] {ℓ N : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    {P : Fin N → (Fin ℓ → F)} (hP : Function.Injective P)
    (hN : subspaceFootprintDelta F m V < N) :
    Function.Injective (subspaceEvalLinearMap F V P) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hf; ext1
  refine eq_zero_of_eval_eq_zero_on_card_gt F m V f.2 (P := Finset.univ.image P) ?_ ?_
  · rw [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]; exact hN
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact congrFun hf j

/-- The $\kappa \times N$ interpolation matrix $G_{i, j} = b_i(P_j)$ associated to a family of
polynomials $b : \mathrm{Fin}\, \kappa \to F[x_1, \ldots, x_\ell]$ and evaluation points
$P : \mathrm{Fin}\, N \to F^\ell$. -/
def interpMatrix {F : Type*} [CommSemiring F] {ℓ κ N : ℕ}
    (b : Fin κ → MvPolynomial (Fin ℓ) F) (P : Fin N → (Fin ℓ → F)) :
    Matrix (Fin κ) (Fin N) F := Matrix.of (fun i j ↦ MvPolynomial.eval (P j) (b i))

/-- Definitional formula for `interpMatrix`. -/
theorem interpMatrix_def {F : Type*} [CommSemiring F] {ℓ κ N : ℕ}
    (b : Fin κ → MvPolynomial (Fin ℓ) F) (P : Fin N → (Fin ℓ → F)) :
    interpMatrix b P = Matrix.of (fun i j ↦ MvPolynomial.eval (P j) (b i)) := (rfl)

/-- Entrywise evaluation of `interpMatrix`. -/
@[simp, grind =]
theorem interpMatrix_apply {F : Type*} [CommSemiring F] {ℓ κ N : ℕ}
    (b : Fin κ → MvPolynomial (Fin ℓ) F) (P : Fin N → (Fin ℓ → F)) (i : Fin κ) (j : Fin N) :
    interpMatrix b P i j = MvPolynomial.eval (P j) (b i) := (rfl)

/-- **Eq. (1) Equivalence**: for any basis $b = (f_1, \ldots,
f_\kappa)$ of $\mathcal{V}$ and points $P : \mathrm{Fin}\, N \to F^\ell$, the interpolation matrix
$G_{i, j} = f_i(P_j)$ has a right inverse $R \in F^{N \times \kappa}$ ($G R = I_\kappa$) if and
only if the evaluation linear map `subspaceEvalLinearMap F V P` is injective. -/
theorem interpMatrix_hasRightInverse_iff_injective_subspaceEval (F : Type*) [Field F] [Fintype F]
    {ℓ κ N : ℕ} (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    (b : Module.Basis (Fin κ) F V) (P : Fin N → (Fin ℓ → F)) :
    (∃ R : Matrix (Fin N) (Fin κ) F, interpMatrix (fun i ↦ (b i).1.1) P * R = 1) ↔
      Function.Injective (subspaceEvalLinearMap F V P) := by
  let ev := subspaceEvalLinearMap F V P
  constructor
  · rintro ⟨R, hR⟩
    rw [injective_iff_map_eq_zero]; intro v hv
    apply b.repr.injective
    ext k
    have hcoeff : ∀ j : Fin N, ∑ i : Fin κ, b.repr v i * MvPolynomial.eval (P j) (b i).1.1 = 0 :=
      fun j ↦ by
      have hvj : ev v j = 0 := congrFun hv j
      conv_lhs at hvj => rw [← b.sum_repr v]
      simp only [ev, subspaceEvalLinearMap_apply, SetLike.val_smul, Submodule.coe_sum,
        MvPolynomial.eval_sum, MvPolynomial.smul_eval] at hvj
      exact hvj
    calc
      b.repr v k = ∑ i : Fin κ, b.repr v i * (1 : Matrix (Fin κ) (Fin κ) F) i k := by
        simp [Matrix.one_apply]
      _ = ∑ i : Fin κ, b.repr v i * (interpMatrix (fun i ↦ (b i).1.1) P * R) i k := by rw [hR]
      _ = ∑ j : Fin N, (∑ i : Fin κ, b.repr v i * MvPolynomial.eval (P j) (b i).1.1) * R j k := by
        simp only [Matrix.mul_apply, interpMatrix_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hcoeff]
      _ = b.repr 0 k := by simp
  · intro hinj
    have hker : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective hker
    have hg_apply : ∀ v : V, g (ev v) = v := fun v ↦ LinearMap.congr_fun hg v
    refine ⟨Matrix.of (fun j k ↦ b.repr (g (Pi.single j 1)) k), ?_⟩; ext i k
    have hsum : ∑ j : Fin N, MvPolynomial.eval (P j) (b i).1.1 • Pi.single j (1 : F) = ev (b i) :=
      by ext j₀; simp [ev, Pi.single_apply]
    calc
      (interpMatrix (fun i ↦ (b i).1.1) P *
          Matrix.of (fun j k ↦ b.repr (g (Pi.single j 1)) k)) i k
        = ∑ j : Fin N, MvPolynomial.eval (P j) (b i).1.1 * b.repr (g (Pi.single j 1)) k := rfl
      _ = b.repr (g (∑ j : Fin N, MvPolynomial.eval (P j) (b i).1.1 • Pi.single j (1 : F))) k := by
        simp [map_sum, map_smul]
      _ = b.repr (b i) k := by rw [hsum, hg_apply]
      _ = (1 : Matrix (Fin κ) (Fin κ) F) i k := by simp [Matrix.one_apply, Finsupp.single_apply]

/-- Given a basis $b = (f_1, \ldots, f_\kappa)$ of an $F$-subspace
$\mathcal{V} \subseteq \mathrm{reducedMvPolySubmodule}\, F\, \ell$ and an injective family of
$N > \delta(\mathcal{V})$ points $P_1, \ldots, P_N \in F^\ell$, the $\kappa \times N$ interpolation
matrix $G_{i, j} = f_i(P_j)$ has a right inverse $R \in F^{N \times \kappa}$ satisfying
$G R = I_\kappa$. -/
theorem exists_rightInverse_interpMatrix (F : Type*) [Field F] [Fintype F] {ℓ κ N : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ))
    (b : Module.Basis (Fin κ) F V) {P : Fin N → (Fin ℓ → F)}
    (hP : Function.Injective P) (hN : subspaceFootprintDelta F m V < N) :
    ∃ R : Matrix (Fin N) (Fin κ) F, interpMatrix (fun i ↦ (b i).1.1) P * R = 1 :=
  (interpMatrix_hasRightInverse_iff_injective_subspaceEval F V b P).mpr
    (injective_subspaceEval_of_card_gt F m V hP hN)

/-- Quotient-ring form of unique interpolation: if $f \in \mathcal{V} \subseteq \mathcal{R}$
vanishes on a finite set $P \subseteq F^\ell$ with $|P| > \delta(\mathcal{V})$, then $f = 0$. -/
theorem eq_zero_of_quotientEval_eq_zero_on_card_gt (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (QuotientRing F ℓ))
    {f : QuotientRing F ℓ} (hfV : f ∈ V) {P : Finset (Fin ℓ → F)}
    (hP : quotientSubspaceFootprintDelta F m V < #P)
    (heval : ∀ x ∈ P, quotientRingEvalAlgEquiv F ℓ f x = 0) : f = 0 := by
  have hzero : (reducedPolyQuotientLinearEquiv F ℓ).symm f = 0 :=
    eq_zero_of_eval_eq_zero_on_card_gt F m
      (V.map (reducedPolyQuotientLinearEquiv F ℓ).symm.toLinearMap) ⟨f, hfV, rfl⟩ hP
      (fun x hx ↦ by simpa using heval x hx)
  simpa using hzero

/-- Right-inverse interpolation matrix existence for a basis $b$ of a subspace
$\mathcal{V} \subseteq \mathcal{R}$ when $N > \delta(\mathcal{V})$. -/
theorem exists_rightInverse_quotientInterpMatrix (F : Type*) [Field F] [Fintype F] {ℓ κ N : ℕ}
    (m : MonomialOrder (Fin ℓ)) (V : Submodule F (QuotientRing F ℓ))
    (b : Module.Basis (Fin κ) F V) {P : Fin N → (Fin ℓ → F)}
    (hP : Function.Injective P) (hN : quotientSubspaceFootprintDelta F m V < N) :
    ∃ R : Matrix (Fin N) (Fin κ) F,
      Matrix.of (fun i j ↦ quotientRingEvalAlgEquiv F ℓ (b i).1 (P j)) * R = 1 := by
  let V' := V.map (reducedPolyQuotientLinearEquiv F ℓ).symm.toLinearMap
  let e : V ≃ₗ[F] V' := (reducedPolyQuotientLinearEquiv F ℓ).symm.submoduleMap V
  let b' : Module.Basis (Fin κ) F V' := b.map e
  obtain ⟨R, hR⟩ := exists_rightInverse_interpMatrix F m V' b' hP hN
  refine ⟨R, ?_⟩
  have he : ∀ v : V, ((e v : V') : TauCeti.reducedMvPolySubmodule F ℓ) =
      (reducedPolyQuotientLinearEquiv F ℓ).symm v.1 := fun _ ↦ rfl
  have hG : Matrix.of (fun i j ↦ quotientRingEvalAlgEquiv F ℓ (b i).1 (P j)) =
      interpMatrix (fun i ↦ (b' i).1.1) P := by
    ext i j
    simp [b', interpMatrix_apply, he]
  rw [hG, hR]

/-! ### Part 5. Exact footprint bound and sharpness for monomial-generated subspaces -/

/-- The $F$-subspace $\mathcal{V} = \langle x^c \mid c \in S \cap \mathbb{N}_{<|F|}^\ell \rangle$
of `TauCeti.reducedMvPolySubmodule F ℓ` spanned by the reduced monomials with exponent tuples in
$S$. -/
def monomialSubspace (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (S : Finset (Fin ℓ → ℕ)) : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ) :=
  Submodule.span F (TauCeti.reducedMvPolyBasis F ℓ ''
    {i : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} | i.1 ∈ S})

/-- Definitional formula for `monomialSubspace`. -/
theorem monomialSubspace_def (F : Type*) [Field F] [Fintype F] {ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) :
    monomialSubspace F S = Submodule.span F (TauCeti.reducedMvPolyBasis F ℓ ''
      {i : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} | i.1 ∈ S}) := (rfl)

/-- Every reduced basis monomial `TauCeti.reducedMvPolyBasis F ℓ i` with exponent tuple `i.1 ∈ S`
belongs to `monomialSubspace F S`. -/
theorem reducedMvPolyBasis_mem_monomialSubspace (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    {S : Finset (Fin ℓ → ℕ)}
    (i : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ}) (hi : i.1 ∈ S) :
    TauCeti.reducedMvPolyBasis F ℓ i ∈ monomialSubspace F S :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The `i`-th coordinate of `f : TauCeti.reducedMvPolySubmodule F ℓ` in
`TauCeti.reducedMvPolyBasis F ℓ` is the coefficient of $x^i$ in $f$. -/
@[simp]
theorem reducedMvPolyBasis_repr_apply (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (f : TauCeti.reducedMvPolySubmodule F ℓ)
    (i : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ}) :
    (TauCeti.reducedMvPolyBasis F ℓ).repr f i = f.1.coeff (Finsupp.equivFunOnFinite.symm i.1) := by
  classical
  conv_rhs => rw [← (TauCeti.reducedMvPolyBasis F ℓ).sum_repr f]
  rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
  simp only [Submodule.coe_smul_of_tower, TauCeti.coe_reducedMvPolyBasis_apply,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single i]; · simp
  · intro j hji
    have hne : Finsupp.equivFunOnFinite.symm j.1 ≠ Finsupp.equivFunOnFinite.symm i.1 :=
      fun h ↦ hji (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
    simp [hne]

/-- A reduced polynomial $f \in \mathrm{reducedMvPolySubmodule}\, F\, \ell$ belongs to
`monomialSubspace F S` if and only if every exponent $d \in \mathrm{support}(f)$ lies in $S$. -/
@[simp, grind =]
theorem mem_monomialSubspace_iff (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    {S : Finset (Fin ℓ → ℕ)} {f : TauCeti.reducedMvPolySubmodule F ℓ} :
    f ∈ monomialSubspace F S ↔ ∀ d ∈ f.1.support, (d : Fin ℓ → ℕ) ∈ S := by
  classical
  let W : Submodule F (TauCeti.reducedMvPolySubmodule F ℓ) :=
    { carrier := {g | ∀ d ∈ g.1.support, (d : Fin ℓ → ℕ) ∈ S}
      zero_mem' := by simp
      add_mem' := fun {g₁ g₂} hg₁ hg₂ d hd ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd₁ | hd₂
        · exact hg₁ d hd₁
        · exact hg₂ d hd₂
      smul_mem' := fun c {g} hg d hd ↦ hg d (MvPolynomial.support_smul hd) }
  constructor
  · intro hf
    have hle : monomialSubspace F S ≤ W := by
      rw [monomialSubspace_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩ d hd
      rw [TauCeti.coe_reducedMvPolyBasis_apply] at hd
      have hd' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hd'; simpa using hi
    exact hle hf
  · intro hf; rw [← (TauCeti.reducedMvPolyBasis F ℓ).sum_repr f]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hcoeff : (TauCeti.reducedMvPolyBasis F ℓ).repr f i = 0
    · rw [hcoeff, zero_smul]; exact (monomialSubspace F S).zero_mem
    · refine Submodule.smul_mem _ _ (reducedMvPolyBasis_mem_monomialSubspace F i ?_)
      rw [reducedMvPolyBasis_repr_apply] at hcoeff
      have hmem_supp : Finsupp.equivFunOnFinite.symm i.1 ∈ f.1.support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      simpa using hf (Finsupp.equivFunOnFinite.symm i.1) hmem_supp

/-- Basis of `monomialSubspace F S` indexed by the elements of $S \subseteq
\mathbb{N}_{<|F|}^\ell$. -/
def monomialSubspaceBasis (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    {S : Finset (Fin ℓ → ℕ)} (hSub : S ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    Module.Basis {c // c ∈ S} F (monomialSubspace F S) := by
  let V := monomialSubspace F S
  let v : {c // c ∈ S} → V := fun c ↦
    ⟨TauCeti.reducedMvPolyBasis F ℓ ⟨c.1, hSub c.2⟩,
      reducedMvPolyBasis_mem_monomialSubspace F ⟨c.1, hSub c.2⟩ c.2⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · have hinj : Function.Injective
        (fun c : {c // c ∈ S} ↦
          (⟨c.1, hSub c.2⟩ : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ})) :=
      fun c₁ c₂ h ↦ Subtype.ext (congrArg
        (fun x : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} ↦ x.1) h)
    exact ((TauCeti.reducedMvPolyBasis F ℓ).linearIndependent.comp _ hinj).of_comp V.subtype
  · have hrange : V.subtype '' Set.range v =
        TauCeti.reducedMvPolyBasis F ℓ ''
          {i : {c // c ∈ TauCeti.reducedExponents (Fintype.card F) ℓ} | i.1 ∈ S} := by
      ext y; constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨⟨c.1, hSub c.2⟩, c.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨v ⟨i.1, hi⟩, ⟨⟨i.1, hi⟩, rfl⟩, rfl⟩
    have hmap : (Submodule.span F (Set.range v)).map V.subtype = V := by
      rw [Submodule.map_span, hrange, ← monomialSubspace_def]
    intro x _
    have hx_map : (x : TauCeti.reducedMvPolySubmodule F ℓ) ∈
        (Submodule.span F (Set.range v)).map V.subtype := by rw [hmap]; exact x.2
    rcases Submodule.mem_map.mp hx_map with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy

/-- Evaluation of `monomialSubspaceBasis F hSub` at `c : {c // c ∈ S}`. -/
@[simp]
theorem monomialSubspaceBasis_apply (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    {S : Finset (Fin ℓ → ℕ)} (hSub : S ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (c : {c // c ∈ S}) :
    ((monomialSubspaceBasis F hSub c : monomialSubspace F S) : TauCeti.reducedMvPolySubmodule F ℓ) =
      TauCeti.reducedMvPolyBasis F ℓ ⟨c.1, hSub c.2⟩ := by
  simp [monomialSubspaceBasis]

/-- For any monomial order `m : MonomialOrder (Fin ℓ)` and any nonempty subset
$S \subseteq \mathbb{N}_{<|F|}^\ell$, the subspace footprint bound of
$\mathcal{V} = \langle x^c \mid c \in S \rangle$ equals
$\delta(\mathcal{V}) = |F|^\ell - \mathrm{FB}(S)$. -/
theorem subspaceFootprintDelta_monomialSubspace_eq (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (m : MonomialOrder (Fin ℓ)) {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty)
    (hSub : S ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    subspaceFootprintDelta F m (monomialSubspace F S) =
      Fintype.card F ^ ℓ - setFootprint (Fintype.card F) S := by
  classical
  let q := Fintype.card F
  let V := monomialSubspace F S
  refine le_antisymm ?_ ?_
  · unfold subspaceFootprintDelta; split_ifs with hne
    · refine Finset.sup'_le hne _ fun f hf ↦ ?_
      have hf0 : f.1 ≠ 0 := fun h ↦ (Finset.mem_filter.mp hf).2 (Subtype.ext h)
      have hf0' : f.1.1 ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
      rw [footprintDelta_eq_sub_pointFootprint F m f.1]
      have hdeg_mem : (fun i ↦ m.degree f.1.1 i) ∈ S :=
        (mem_monomialSubspace_iff F).mp f.2 (m.degree f.1.1) (m.degree_mem_support hf0')
      exact Nat.sub_le_sub_left (setFootprint_le_pointFootprint hdeg_mem) _
    · exact Nat.zero_le _
  · obtain ⟨c, hcS, hmin⟩ := Finset.exists_mem_eq_inf' hS (pointFootprint q)
    have hc_red : c ∈ TauCeti.reducedExponents q ℓ := hSub hcS
    let b := TauCeti.reducedMvPolyBasis F ℓ ⟨c, hc_red⟩
    have hb_mem : b ∈ V := reducedMvPolyBasis_mem_monomialSubspace F ⟨c, hc_red⟩ hcS
    have hb_ne : b ≠ 0 := by
      intro h; have h1 : (b : MvPolynomial (Fin ℓ) F) = 0 := congrArg Subtype.val h
      rw [TauCeti.coe_reducedMvPolyBasis_apply, MvPolynomial.monomial_eq_zero] at h1
      exact one_ne_zero h1
    have hle := footprintDelta_le_subspaceFootprintDelta F m V hb_mem hb_ne
    have hdeg_b : (fun i ↦ m.degree b.1 i) = c := by
      ext i
      rw [TauCeti.coe_reducedMvPolyBasis_apply, m.degree_monomial, ite_eq_right one_ne_zero]; rfl
    rw [footprintDelta_eq_sub_pointFootprint F m b, hdeg_b, ← hmin,
      ← setFootprint_of_nonempty hS] at hle
    exact hle

/-- **Section 2, End-of-Section Remark (strict inequality in Lemma 1)**: over $\mathbb{F}_3$,
the one-variable subspace $\mathcal{V} = \langle x_0^2 + 1 \rangle \subseteq \mathcal{R}$
satisfies $|Z(f)| = 0 < 2 \le \delta(\mathcal{V})$ for every $f \in \mathcal{V} \setminus \{0\}$.
-/
theorem not_card_zeroSet_eq_subspaceFootprintDelta_general (m : MonomialOrder (Fin 1)) :
    let p : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0 ^ 2 + 1
    let hp : p ∈ TauCeti.reducedMvPolySubmodule (ZMod 3) 1 := by
      rw [TauCeti.mem_reducedMvPolySubmodule_iff]
      intro d hd j
      have hsub : p.support ⊆ {Finsupp.single 0 2, 0} := by
        intro u hu
        rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with hu1 | hu2
        · have hu1' : u ∈ (MvPolynomial.monomial
              (Finsupp.single (0 : Fin 1) 2) (1 : ZMod 3)).support := by
            simpa [MvPolynomial.X_pow_eq_monomial] using hu1
          exact Finset.mem_insert.mpr
            (Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu1')))
        · have hu2' : u ∈ (MvPolynomial.monomial (0 : Fin 1 →₀ ℕ) (1 : ZMod 3)).support := by
            simpa using hu2
          have hu0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu2')
          subst hu0; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      rcases Finset.mem_insert.mp (hsub hd) with rfl | h0
      · fin_cases j; simp [ZMod.card]
      · rw [Finset.mem_singleton.mp h0, Finsupp.zero_apply, ZMod.card]; decide
    let V := Submodule.span (ZMod 3) {(⟨p, hp⟩ : TauCeti.reducedMvPolySubmodule (ZMod 3) 1)}
    ∀ f ∈ V, f ≠ 0 → #(zeroSet (ZMod 3) f.1) < subspaceFootprintDelta (ZMod 3) m V := by
  intro p hp V f hf hf0
  let p_sub : TauCeti.reducedMvPolySubmodule (ZMod 3) 1 := ⟨p, hp⟩
  have hfp_ge : 2 ≤ subspaceFootprintDelta (ZMod 3) m V := by
    have hmem : p_sub ∈ V := Submodule.subset_span (Set.mem_singleton _)
    have hp_ne : p_sub ≠ 0 := by
      intro h; have hev := congrArg (fun g ↦ MvPolynomial.eval (fun _ ↦ 0) g.1) h
      simp [p_sub, p] at hev
    have hle := footprintDelta_le_subspaceFootprintDelta (ZMod 3) m V hmem hp_ne
    have hdeg_p : m.degree p 0 = 2 := by
      have hx2 : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 3)) =
          MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
        simp [MvPolynomial.X_pow_eq_monomial]
      have hlt : (0 : m.syn) < m.toSyn (Finsupp.single 0 2) := by
        refine lt_of_le_of_ne (m.zero_le _) fun h ↦ ?_
        have h0 := m.toSyn.injective (h.symm.trans (map_zero m.toSyn).symm)
        have h20 := DFunLike.congr_fun h0 0; simp at h20
      have hdeg := m.degree_add_of_lt (f := MvPolynomial.X 0 ^ 2)
        (g := (1 : MvPolynomial (Fin 1) (ZMod 3)))
        (by
          rw [hx2, m.degree_monomial, ite_eq_right one_ne_zero, m.degree_one, map_zero]
          exact hlt)
      change m.degree (MvPolynomial.X 0 ^ 2 + 1) 0 = 2
      rw [hdeg, hx2, m.degree_monomial, ite_eq_right one_ne_zero]; simp
    have hfd : footprintDelta (ZMod 3) m p_sub.1 = 2 := by
      rw [footprintDelta_eq_sub_pointFootprint (ZMod 3) m p_sub, ZMod.card, pow_one,
        pointFootprint_def, Fin.prod_univ_one]
      change 3 - (3 - m.degree p 0) = 2; rw [hdeg_p]
    omega
  rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := by
    intro hc; subst hc; exact hf0 (by simp)
  have hzero_empty : zeroSet (ZMod 3) (c • p_sub).1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    simp only [mem_zeroSet_iff, SetLike.val_smul, MvPolynomial.smul_eval, mul_eq_zero] at hx
    rcases hx with rfl | hpx
    · exact hc0 rfl
    · have hne : ∀ y : ZMod 3, y ^ 2 + 1 ≠ 0 := by decide
      have hval : MvPolynomial.eval x p_sub.1 = x 0 ^ 2 + 1 := by simp [p_sub, p]
      rw [hval] at hpx; exact hne (x 0) hpx
  change #(zeroSet (ZMod 3) (c • p_sub).1) < subspaceFootprintDelta (ZMod 3) m V
  rw [hzero_empty, Finset.card_empty]; omega

private lemma support_prod_X_sub_C_le {F : Type*} [CommRing F] {ℓ : ℕ} (i : Fin ℓ)
    (A : Finset F) :
    ∀ d ∈ (∏ α ∈ A, (MvPolynomial.X i - MvPolynomial.C α)).support,
      (∀ j ≠ i, d j = 0) ∧ d i ≤ #A := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro d hd; simp only [Finset.prod_empty, Finset.card_empty] at hd ⊢
    have h1 : (1 : MvPolynomial (Fin ℓ) F) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd; have hd0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hd0; simp
  | insert α A hα ih =>
    intro d hd
    rw [Finset.prod_insert hα] at hd
    rw [Finset.card_insert_of_notMem hα]
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨hd₂_ne, hd₂_le⟩ := ih d₂ hd₂
    have hd₁_bound : (∀ j ≠ i, d₁ j = 0) ∧ d₁ i ≤ 1 := by
      rcases Finset.mem_union.mp
          (MvPolynomial.support_sub (Fin ℓ) (MvPolynomial.X i) (MvPolynomial.C α) hd₁) with
          hX | hC
      · change d₁ ∈ (MvPolynomial.monomial (Finsupp.single i 1) (1 : F)).support at hX
        have h0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hX)
        subst h0; exact ⟨fun j hj ↦ Finsupp.single_eq_of_ne hj, by simp⟩
      · change d₁ ∈ (MvPolynomial.monomial (0 : Fin ℓ →₀ ℕ) α).support at hC
        have h0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
        subst h0; exact ⟨fun _ _ ↦ rfl, by simp⟩
    exact ⟨fun j hj ↦ by simp [hd₁_bound.1 j hj, hd₂_ne j hj],
      by simp only [Finsupp.coe_add, Pi.add_apply]; omega⟩

private lemma support_prod_coords_le {F : Type*} [CommRing F] {ℓ : ℕ}
    (p : Fin ℓ → MvPolynomial (Fin ℓ) F) (c : Fin ℓ → ℕ)
    (hp : ∀ i d, d ∈ (p i).support → (∀ j ≠ i, d j = 0) ∧ d i ≤ c i) (t : Finset (Fin ℓ)) :
    ∀ d ∈ (∏ i ∈ t, p i).support, (∀ j ∉ t, d j = 0) ∧ (∀ j ∈ t, d j ≤ c j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro d hd; simp only [Finset.prod_empty] at hd
    have h1 : (1 : MvPolynomial (Fin ℓ) F) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd; have hd0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    subst hd0; simp
  | insert i t hit ih =>
    intro d hd; rw [Finset.prod_insert hit] at hd
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨hd₁_ne, hd₁_le⟩ := hp i d₁ hd₁
    obtain ⟨hd₂_out, hd₂_in⟩ := ih d₂ hd₂
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i t)
      have hjt : j ∉ t := fun h ↦ hj (Finset.mem_insert_of_mem h)
      simp [hd₁_ne j hji, hd₂_out j hjt]
    · rcases Finset.mem_insert.mp hj with rfl | hjt
      · simp [hd₂_out j hit, hd₁_le]
      · have hji : j ≠ i := fun h ↦ hit (h ▸ hjt)
        simp [hd₁_ne j hji, hd₂_in j hjt]

/-- **Section 2, End-of-Section Remark (equality for divisibility-closed monomial subspaces)**:
if $S \subseteq \mathbb{N}_{<|F|}^\ell$ is nonempty and closed under divisibility (coordinatewise
$\le$), then there exists $f \in \mathrm{monomialSubspace}\, F\, S \setminus \{0\}$ achieving
equality $|Z(f)| = \delta(\mathcal{V})$. -/
theorem exists_card_zeroSet_eq_subspaceFootprintDelta_of_downwardClosed (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] {ℓ : ℕ} (m : MonomialOrder (Fin ℓ))
    {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty)
    (hSub : S ⊆ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hClosed : ∀ {a b : Fin ℓ → ℕ}, b ∈ S → (∀ i : Fin ℓ, a i ≤ b i) → a ∈ S) :
    ∃ f ∈ monomialSubspace F S, f ≠ 0 ∧
      #(zeroSet F f.1) = subspaceFootprintDelta F m (monomialSubspace F S) := by
  classical
  let q := Fintype.card F
  obtain ⟨c, hcS, hmin⟩ := Finset.exists_mem_eq_inf' hS (pointFootprint q)
  have hS_fp : setFootprint q S = pointFootprint q c := by
    rw [setFootprint_of_nonempty hS]; exact hmin
  have hci_lt : ∀ i : Fin ℓ, c i < q := fun i ↦ TauCeti.mem_reducedExponents_iff.mp (hSub hcS) i
  have hA_ex : ∀ i : Fin ℓ, ∃ A : Finset F, #A = c i := fun i ↦ by
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
      (by simpa [q] using (hci_lt i).le)
    exact ⟨A, hA⟩
  choose A hA using hA_ex
  let p_coord : Fin ℓ → MvPolynomial (Fin ℓ) F :=
    fun i ↦ ∏ α ∈ A i, (MvPolynomial.X i - MvPolynomial.C α)
  let p : MvPolynomial (Fin ℓ) F := ∏ i : Fin ℓ, p_coord i
  have hp_supp : ∀ d ∈ p.support, ∀ i : Fin ℓ, d i ≤ c i := by
    intro d hd i
    have hres := support_prod_coords_le p_coord c
      (fun j d' hd' ↦ by
        have hsub := support_prod_X_sub_C_le j (A j) d' hd'
        rw [hA j] at hsub; exact hsub) Finset.univ d hd
    exact hres.2 i (Finset.mem_univ i)
  have hp_red : p ∈ TauCeti.reducedMvPolySubmodule F ℓ := by
    rw [TauCeti.mem_reducedMvPolySubmodule_iff]
    intro d hd i; exact (hp_supp d hd i).trans_lt (hci_lt i)
  let f : TauCeti.reducedMvPolySubmodule F ℓ := ⟨p, hp_red⟩
  have hf_mem : f ∈ monomialSubspace F S := by
    rw [mem_monomialSubspace_iff]; intro d hd; exact hClosed hcS (hp_supp d hd)
  have heval_x : ∀ x : Fin ℓ → F,
      MvPolynomial.eval x p = ∏ i : Fin ℓ, ∏ α ∈ A i, (x i - α) := by
    intro x; simp [p, p_coord, map_prod]
  have hp_ne : f ≠ 0 := by
    have hex_pt : ∀ i : Fin ℓ, ∃ y : F, y ∉ A i := fun i ↦ by
      have hcard : #(A i) < #(Finset.univ : Finset F) := by
        rw [hA i, Finset.card_univ]; exact hci_lt i
      rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨y, _, hy⟩
      exact ⟨y, hy⟩
    choose x hx using hex_pt
    intro hf0
    have hev0 : MvPolynomial.eval x p = 0 := by
      have hp0 : p = 0 := congrArg Subtype.val hf0; rw [hp0, map_zero]
    rw [heval_x, Finset.prod_eq_zero_iff] at hev0
    rcases hev0 with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨α, hα, hsub0⟩
    exact hx i (sub_eq_zero.mp hsub0 ▸ hα)
  have hzero_compl :
      zeroSet F p = Finset.univ \ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.univ \ A i) := by
    ext x
    simp only [mem_zeroSet_iff, heval_x, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Fintype.mem_piFinset, sub_eq_zero]
    constructor
    · rintro ⟨i, α, hα, rfl⟩; exact fun h ↦ h i hα
    · intro hnot
      obtain ⟨i, hi⟩ := Classical.not_forall.mp hnot
      exact ⟨i, x i, by simpa using hi, rfl⟩
  have hcard_pi : #(Fintype.piFinset (fun i : Fin ℓ ↦ Finset.univ \ A i)) = pointFootprint q c := by
    rw [Fintype.card_piFinset, pointFootprint_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA i]
  have hcard_zero : #(zeroSet F p) = q ^ ℓ - pointFootprint q c := by
    rw [hzero_compl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hcard_pi]
  refine ⟨f, hf_mem, hp_ne, ?_⟩
  rw [subspaceFootprintDelta_monomialSubspace_eq F m hS hSub, hS_fp, hcard_zero]

/-- Joint non-vacuity witness for Section 2: over $\mathbb{F}_3$ and $\ell = 2$ with
$S = \{(0,0), (1,0), (0,1)\}$, the subspace `monomialSubspace (ZMod 3) S` has footprint bound
$\delta(\mathcal{V}) = 3$, and for $N = 4$ distinct evaluation points, the $3 \times 4$
interpolation matrix possesses a right inverse. -/
theorem section2_nonvacuity_witness :
    let S : Finset (Fin 2 → ℕ) := {![0, 0], ![1, 0], ![0, 1]}
    let hSub : S ⊆ TauCeti.reducedExponents (Fintype.card (ZMod 3)) 2 := by
      intro a ha
      rw [TauCeti.mem_reducedExponents_iff]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · intro j; fin_cases j <;> simp [ZMod.card]
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · intro j; fin_cases j <;> simp [ZMod.card]
        · rw [Finset.mem_singleton.mp ha]; intro j; fin_cases j <;> simp [ZMod.card]
    let V := monomialSubspace (ZMod 3) S
    let P : Fin 4 → (Fin 2 → ZMod 3) := fun k j ↦
      if j = 0 then ((k.1 % 3 : ℕ) : ZMod 3) else ((k.1 / 3 : ℕ) : ZMod 3)
    subspaceFootprintDelta (ZMod 3) MonomialOrder.lex V = 3 ∧
      ∃ (e : Fin 3 ≃ {c // c ∈ S}) (R : Matrix (Fin 4) (Fin 3) (ZMod 3)),
        interpMatrix (fun i ↦ ((monomialSubspaceBasis (ZMod 3) hSub (e i)).1.1)) P * R = 1 := by
  intro S hSub V P
  have hS_ne : S.Nonempty := ⟨![0, 0], Finset.mem_insert_self _ _⟩
  have hS_card : #S = 3 := by
    have h1 : (![0, 0] : Fin 2 → ℕ) ∉ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun (Finset.mem_singleton.mp h) 1) (by decide)
    have h2 : (![1, 0] : Fin 2 → ℕ) ∉ ({![0, 1]} : Finset (Fin 2 → ℕ)) := by
      intro h; exact absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hfp_S : setFootprint (Fintype.card (ZMod 3)) S = 6 := by
    refine le_antisymm ?_ ?_
    · have hmem : (![1, 0] : Fin 2 → ℕ) ∈ S := by simp [S]
      have hle := setFootprint_le_pointFootprint (q := Fintype.card (ZMod 3)) hmem
      have hpf : pointFootprint (Fintype.card (ZMod 3)) (![1, 0] : Fin 2 → ℕ) = 6 := by
        rw [pointFootprint_def, Fin.prod_univ_two, ZMod.card]; decide
      omega
    · rw [le_setFootprint_iff hS_ne]
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [pointFootprint_def, Fin.prod_univ_two, ZMod.card]; decide
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [pointFootprint_def, Fin.prod_univ_two, ZMod.card]; decide
        · rw [Finset.mem_singleton.mp hc, pointFootprint_def, Fin.prod_univ_two, ZMod.card]
          decide
  have hdelta : subspaceFootprintDelta (ZMod 3) MonomialOrder.lex V = 3 := by
    rw [subspaceFootprintDelta_monomialSubspace_eq (ZMod 3) MonomialOrder.lex hS_ne hSub,
      hfp_S, ZMod.card]
    decide
  have hP_inj : Function.Injective P := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b <;> dsimp only [P] at h0 h1 <;>
      first | rfl | exact absurd h0 (by decide) | exact absurd h1 (by decide)
  have hN : subspaceFootprintDelta (ZMod 3) MonomialOrder.lex V < 4 := by rw [hdelta]; omega
  let e : Fin 3 ≃ {c // c ∈ S} := (S.equivFin.trans (finCongr hS_card)).symm
  let b := (monomialSubspaceBasis (ZMod 3) hSub).reindex e.symm
  obtain ⟨R, hR⟩ := exists_rightInverse_interpMatrix (ZMod 3) MonomialOrder.lex V b hP_inj hN
  refine ⟨hdelta, e, R, ?_⟩
  simpa [b] using hR

end Papers.arxiv_2411_19065
