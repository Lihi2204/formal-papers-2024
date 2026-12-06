module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.FieldTheory.Transcendence.DerivationExtension.Transcendence
import PaperLib.RingTheory.Polynomial.ModularResultant
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Elimination Resultant, Curve Coordinates, and Differential Field Setup

Curve, resultant, and derivation foundations from Section 3.2 (`\label{APW}`, covering
`\label{Efact}`--`\label{fxyform}` and `main.tex:371-379`) of David A. Cox, *Notes on Three
Formulas of Abel* (`arXiv:2410.03745v1`), formalized under standard Lean axioms.

## Main declarations

- `bivarMap`, `bivarEvalX`, `abelResultant`, `aeval_abelResultant`, `abelResultant_eq_prod_roots`,
  `aeval_abelResultant_eq_zero_iff`, `aeval_abelResultant_factorization_iff`: bivariate base change
  and $X$-specialization, resultant $r(x, \underline{a}) = \mathrm{Res}_Y(\chi, \theta)$, Poisson
  product formula, common-root characterization, and factorization $r = F_0 F$.
- `derivation_eq_zero_of_isAlgebraic`, `exists_derivation_ne_zero_iff_transcendental`,
  `existsUnique_commuting_derivations_algebraic_extension`: vanishing of $K$-derivations on
  algebraic elements, $dx_0 \neq 0 \iff \mathrm{Transcendental}\, K\, x_0$, and unique
  commutativity-preserving extension of derivations to algebraic extensions (`main.tex:371-379`).
- `discr_ne_zero_of_irreducible_ratFunc`, `unique_y_of_coprime`, `unique_y_coord_and_gcd`,
  `curve_function_eq_div_chi_deriv`: nonvanishing $Y$-discriminant, uniqueness and rationality
  $y_i \in A(x_i)$ of $y$-coordinates, $\gcd(\chi(x_i, Y), \theta(x_i, Y)) = Y - y_i$, distinctness
  of $x_i$, and $f = f_1 / (f_2 \chi'_Y)$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped Polynomial.Bivariate

/-! ### Section 1: Bivariate Base Change, Elimination Resultant, and Transcendence -/

section BivarMapAPI
variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-- Coefficientwise base-change of $P \in R[X][Y]$ along an algebra map $R \to S$. -/
def bivarMap (P : R[X][Y]) : S[X][Y] := P.map (Polynomial.mapRingHom (algebraMap R S))
/-- Explicit `Polynomial.map` formula for `bivarMap`. -/
theorem bivarMap_def (P : R[X][Y]) :
    bivarMap S P = P.map (Polynomial.mapRingHom (algebraMap R S)) := (rfl)
@[simp] theorem bivarMap_zero : bivarMap S (0 : R[X][Y]) = 0 := Polynomial.map_zero _
@[simp] theorem bivarMap_one : bivarMap S (1 : R[X][Y]) = 1 := Polynomial.map_one _
@[simp] theorem bivarMap_add (P Q : R[X][Y]) :
    bivarMap S (P + Q) = bivarMap S P + bivarMap S Q := Polynomial.map_add _
@[simp] theorem bivarMap_sub (P Q : R[X][Y]) :
    bivarMap S (P - Q) = bivarMap S P - bivarMap S Q := Polynomial.map_sub _
@[simp] theorem bivarMap_neg (P : R[X][Y]) : bivarMap S (-P) = -bivarMap S P := Polynomial.map_neg _
@[simp] theorem bivarMap_mul (P Q : R[X][Y]) :
    bivarMap S (P * Q) = bivarMap S P * bivarMap S Q := Polynomial.map_mul _
@[simp] theorem bivarMap_pow (P : R[X][Y]) (n : ℕ) :
    bivarMap S (P ^ n) = (bivarMap S P) ^ n := Polynomial.map_pow _ _
@[simp] theorem bivarMap_C (p : R[X]) :
    bivarMap S (C p : R[X][Y]) = C (p.map (algebraMap R S)) := Polynomial.map_C _
@[simp] theorem bivarMap_Y : bivarMap S (Y : R[X][Y]) = Y := Polynomial.map_X _
@[simp] theorem bivarMap_monomial (n : ℕ) (p : R[X]) :
    bivarMap S (monomial n p) = monomial n (p.map (algebraMap R S)) := Polynomial.map_monomial _
/-- `bivarMap` commutes with $Y$-differentiation. -/
theorem bivarMap_derivative (P : R[X][Y]) : bivarMap S P.derivative = (bivarMap S P).derivative :=
  by rw [bivarMap_def, bivarMap_def, Polynomial.derivative_map]
/-- Monicity in $Y$ is preserved by `bivarMap`. -/
theorem bivarMap_monic {P : R[X][Y]} (hP : P.Monic) : (bivarMap S P).Monic := hP.map _
/-- For $P$ monic in $Y$ over a nontrivial target $S$, `bivarMap S P` preserves $Y$-degree. -/
theorem natDegree_bivarMap_of_monic [Nontrivial S] {P : R[X][Y]} (hP : P.Monic) :
    (bivarMap S P).natDegree = P.natDegree := by rw [bivarMap_def, hP.natDegree_map]
end BivarMapAPI

section BivarEvalXAPI
variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]

/-- Specialization $P(x_0, Y) \in L[X]$ of $P \in R[X][Y]$ at $X = x_0 \in L$. -/
def bivarEvalX (x₀ : L) : R[X][Y] →ₐ[R] L[X] := Polynomial.mapAlgHom (Polynomial.aeval x₀)
/-- Explicit `Polynomial.map` formula for `bivarEvalX`. -/
theorem bivarEvalX_def (x₀ : L) (P : R[X][Y]) :
    bivarEvalX x₀ P = P.map (Polynomial.aeval (R := R) x₀).toRingHom := by
  simp [bivarEvalX, Polynomial.coe_mapAlgHom]
@[simp] theorem bivarEvalX_C (x₀ : L) (p : R[X]) :
    bivarEvalX x₀ (C p : R[X][Y]) = C (Polynomial.aeval x₀ p) := by
  rw [bivarEvalX_def, Polynomial.map_C]; rfl
@[simp] theorem bivarEvalX_Y (x₀ : L) : bivarEvalX x₀ (Y : R[X][Y]) = X := by
  rw [bivarEvalX_def, Polynomial.map_X]
@[simp] theorem eval_bivarEvalX (x₀ y₀ : L) (P : R[X][Y]) :
    (bivarEvalX x₀ P).eval y₀ = P.aevalAeval x₀ y₀ := by
  rw [bivarEvalX_def, Polynomial.eval_map, Polynomial.aevalAeval_eq_eval₂]
/-- `bivarEvalX` commutes with $Y$-differentiation. -/
theorem bivarEvalX_derivative (x₀ : L) (P : R[X][Y]) :
    bivarEvalX x₀ P.derivative = (bivarEvalX x₀ P).derivative := by
  rw [bivarEvalX_def, bivarEvalX_def, Polynomial.derivative_map]
end BivarEvalXAPI

section ResultantAndSetup

@[simp] theorem bivarEvalX_bivarMap {K A L : Type*} [CommRing K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] (x₀ : L) (P : K[X][Y]) :
    bivarEvalX x₀ (bivarMap A P) = bivarEvalX x₀ P := by
  rw [bivarEvalX_def, bivarEvalX_def, bivarMap_def, Polynomial.map_map]
  congr 1; ext <;> simp [IsScalarTower.algebraMap_apply K A L]
/-- Evaluating `bivarMap A P` at $(x_0, y_0) \in L \times L$ agrees with evaluating $P$. -/
theorem aevalAeval_bivarMap {K A L : Type*} [CommRing K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] (x₀ y₀ : L) (P : K[X][Y]) :
    (bivarMap A P).aevalAeval x₀ y₀ = P.aevalAeval x₀ y₀ := by
  rw [← eval_bivarEvalX, bivarEvalX_bivarMap, eval_bivarEvalX]
/-- Elimination resultant $r(x, \underline{a}) = \mathrm{Res}_Y(\chi(X, Y), \theta(X, Y))$ in
`A[X]`. -/
def abelResultant {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (χ : K[X][Y]) (θ : A[X][Y]) : A[X] :=
  Polynomial.resultant (bivarMap A χ) θ

/-- Explicit Sylvester-resultant formula for `abelResultant`. -/
theorem abelResultant_def {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (χ : K[X][Y]) (θ : A[X][Y]) :
    abelResultant χ θ = Polynomial.resultant (bivarMap A χ) θ := (rfl)

/-- Ring homomorphisms into nontrivial commutative rings commute with `Polynomial.resultant`
whenever the left factor is monic. -/
theorem map_resultant_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) (g : R[X]) :
    φ (Polynomial.resultant f g) = Polynomial.resultant (f.map φ) (g.map φ) := by
  have hfm : (f.map φ).Monic := hf.map φ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Polynomial.natDegree_map_le (p := g) (f := φ))
  rw [← Polynomial.resultant_map_map f g f.natDegree g.natDegree φ, ← hf.natDegree_map φ, hk,
    Polynomial.resultant_add_right_deg (f.map φ) (g.map φ) (f.map φ).natDegree
      (g.map φ).natDegree k le_rfl,
    Polynomial.coeff_natDegree, hfm.leadingCoeff, one_pow, one_mul]

/-- Evaluating `abelResultant χ θ` at $x_0 \in L$ equals the resultant of $\chi(x_0, Y)$ and
$\theta(x_0, Y)$ when $\chi$ is monic in $Y$. -/
theorem aeval_abelResultant {K A L : Type*} [CommRing K] [CommRing A] [CommRing L] [Nontrivial L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] {χ : K[X][Y]} (hχ : χ.Monic)
    (θ : A[X][Y]) (x₀ : L) :
    Polynomial.aeval x₀ (abelResultant χ θ) =
      Polynomial.resultant (bivarEvalX x₀ χ) (bivarEvalX x₀ θ) := by
  change (Polynomial.aeval (R := A) x₀).toRingHom (Polynomial.resultant (bivarMap A χ) θ) = _
  rw [map_resultant_of_monic _ (bivarMap_monic A hχ) θ, ← bivarEvalX_def, ← bivarEvalX_def,
    bivarEvalX_bivarMap]

/-- Poisson product formula for `abelResultant`: under any homomorphism $\varphi : A[X] \to M$
into a nontrivial commutative ring $M$ over which $\chi$ splits as $\prod_{i \in s} (Y - y_i)$,
`φ (abelResultant χ θ)` equals $\prod_{i \in s} \theta^\varphi(y_i)$. -/
theorem abelResultant_eq_prod_roots {K A M ι : Type*} [CommRing K] [CommRing A] [CommRing M]
    [Nontrivial M] [Algebra K A] {χ : K[X][Y]} (hχ : χ.Monic) (θ : A[X][Y]) (φ : A[X] →+* M)
    (s : Finset ι) (y : ι → M) (hsplit : (bivarMap A χ).map φ = ∏ i ∈ s, (X - C (y i))) :
    φ (abelResultant χ θ) = ∏ i ∈ s, (θ.map φ).eval (y i) := by
  rw [abelResultant_def, map_resultant_of_monic φ (bivarMap_monic A hχ) θ, hsplit]
  have hlc : ∏ i ∈ s, (X - C (y i) : M[X]).leadingCoeff ≠ 0 := by
    simp [(monic_X_sub_C _).leadingCoeff]
  rw [Polynomial.resultant_prod_left s (fun i ↦ X - C (y i)) (θ.map φ) (θ.map φ).natDegree hlc
    le_rfl]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ (y i) le_rfl]

/-- Over an algebraically closed extension $L$, the roots of `abelResultant χ θ` are precisely the
$x$-coordinates of common solutions of $\chi(x, y) = 0$ and $\theta(x, y) = 0$. -/
theorem aeval_abelResultant_eq_zero_iff {K A L : Type*} [CommRing K] [CommRing A] [Field L]
    [IsAlgClosed L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] {χ : K[X][Y]}
    (hχ : χ.Monic) (θ : A[X][Y]) (x₀ : L) :
    Polynomial.aeval x₀ (abelResultant χ θ) = 0 ↔
      ∃ y₀ : L, χ.aevalAeval x₀ y₀ = 0 ∧ θ.aevalAeval x₀ y₀ = 0 := by
  have hχ0 : bivarEvalX x₀ χ ≠ 0 := by
    rw [bivarEvalX_def]; exact (hχ.map (Polynomial.aeval (R := K) x₀).toRingHom).ne_zero
  rw [aeval_abelResultant hχ θ x₀, Polynomial.resultant_eq_zero_iff_exists_isRoot (Or.inl hχ0)]
  simp only [IsRoot.def, eval_bivarEvalX]

/-- A nonzero polynomial over $K$ cannot vanish at an element $x_0 \in L$ transcendental over
$K$. -/
theorem aeval_ne_zero_of_transcendental {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {x₀ : L} (htr : Transcendental K x₀) {P : K[X]} (hP : P ≠ 0) :
    Polynomial.aeval x₀ P ≠ 0 := fun h0 ↦ htr ⟨P, hP, h0⟩

/-- In characteristic zero, every $K$-derivation on an extension field $L$ vanishes on elements
algebraic over $K$. -/
theorem derivation_eq_zero_of_isAlgebraic {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (D : Derivation K L L) {x₀ : L} (hx₀ : IsAlgebraic K x₀) : D x₀ = 0 := by
  let E := IntermediateField.adjoin K ({x₀} : Set L)
  have : CharZero K :=
    ⟨fun a b h ↦ Nat.cast_injective (R := L) (by simpa using congrArg (algebraMap K L) h)⟩
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hx₀.isIntegral
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have hzero : D.compAlgebraMap E = 0 :=
    Derivation.eq_of_formallyUnramified (S := K) fun c ↦ by simp
  exact DFunLike.congr_fun hzero ⟨x₀, IntermediateField.mem_adjoin_simple_self K x₀⟩

/-- In characteristic zero, an element $x_0 \in L$ admits a $K$-derivation $D$ of $L$ with
$D x_0 \neq 0$ if and only if $x_0$ is transcendental over $K$. -/
theorem exists_derivation_ne_zero_iff_transcendental {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (x₀ : L) :
    (∃ D : Derivation K L L, D x₀ ≠ 0) ↔ Transcendental K x₀ := by
  refine ⟨fun ⟨D, hD⟩ halg ↦ hD (derivation_eq_zero_of_isAlgebraic D halg), fun htr ↦ ?_⟩
  have hind : AlgebraicIndepOn K id ({x₀} : Set L) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff]; intro p hp
    let evX : MvPolynomial ({x₀} : Set L) K →ₐ[K] K[X] := MvPolynomial.aeval (fun _ ↦ X)
    let liftX : K[X] →ₐ[K] MvPolynomial ({x₀} : Set L) K :=
      Polynomial.aeval (MvPolynomial.X ⟨x₀, Set.mem_singleton x₀⟩)
    have hcomp : (Polynomial.aeval x₀).comp evX =
        MvPolynomial.aeval (R := K) (fun i : ({x₀} : Set L) ↦ (i : L)) :=
      MvPolynomial.algHom_ext fun ⟨_, rfl⟩ ↦ by simp [evX]
    have hleft : liftX.comp evX = AlgHom.id K _ :=
      MvPolynomial.algHom_ext fun ⟨_, rfl⟩ ↦ by simp [evX, liftX]
    have hq0 : evX p = 0 := by_contra fun hne ↦
      aeval_ne_zero_of_transcendental htr hne ((DFunLike.congr_fun hcomp p).trans hp)
    exact (DFunLike.congr_fun hleft p).symm.trans (by rw [AlgHom.comp_apply, hq0, map_zero])
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_superset hind
  refine ⟨PaperLib.IsTranscendenceBasis.extendDerivation ht 0 (fun _ ↦ 1), ?_⟩
  rw [show x₀ = ((⟨x₀, hsub (Set.mem_singleton x₀)⟩ : t) : L) from rfl,
    PaperLib.IsTranscendenceBasis.extendDerivation_mem]
  exact one_ne_zero

/-- In characteristic zero, any family of $R$-derivations $(D_i)_{i \in \sigma}$ on a field $F$
extends uniquely to an algebraic field extension $E / F$, and if the $D_i$ pairwise commute on $F$
(`⁅D i, D j⁆ = 0`), their unique extensions pairwise commute on $E$. -/
theorem existsUnique_commuting_derivations_algebraic_extension {R F E σ : Type*} [CommRing R]
    [Field F] [Field E] [CharZero F] [Algebra R F] [Algebra R E] [Algebra F E]
    [IsScalarTower R F E] [Algebra.IsAlgebraic F E] (D : σ → Derivation R F F) :
    (∀ i : σ, ∃! D' : Derivation R E E,
      ∀ a : F, D' (algebraMap F E a) = algebraMap F E (D i a)) ∧
    ((∀ i j : σ, ⁅D i, D j⁆ = 0) →
      ∀ (D' : σ → Derivation R E E),
        (∀ i : σ, ∀ a : F, D' i (algebraMap F E a) = algebraMap F E (D i a)) →
        ∀ i j : σ, ⁅D' i, D' j⁆ = 0) := by
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  refine ⟨fun i ↦ ?_, fun hcomm D' hD' i j ↦ ?_⟩
  · let δF : Derivation R F E := (Algebra.ofId F E).toLinearMap.compDer (D i)
    exact ⟨δF.extendOfFormallyEtale E, fun a ↦ by simp [δF],
      fun _ hδ ↦ δF.eq_extendOfFormallyEtale fun a ↦ hδ a⟩
  · refine Derivation.eq_of_formallyUnramified (S := F) fun a ↦ ?_
    have h0 := DFunLike.congr_fun (hcomm i j) a
    simp only [Derivation.commutator_apply, zero_apply] at h0 ⊢
    rw [hD' j a, hD' i (D j a), hD' i a, hD' j (D i a), ← map_sub, h0, map_zero]

/-- Under $r(x) = F_0(x) F(x)$ with $0 \neq F_0 \in K[X]$ and all roots of $F$ in $L$
transcendental over $K$, the roots of $F$ are the transcendental solution $x$-coordinates of
$\chi(x, y) = \theta(x, y) = 0$ and all roots of $F_0$ are algebraic over $K$. -/
theorem aeval_abelResultant_factorization_iff {K A L : Type*} [Field K] [CommRing A] [Field L]
    [IsAlgClosed L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] {χ : K[X][Y]}
    (hχ : χ.Monic) {θ : A[X][Y]} {F₀ : K[X]} (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀) :
    (∀ β : L, Polynomial.aeval β F₀ = 0 → IsAlgebraic K β) ∧
      ∀ x₀ : L, Polynomial.aeval x₀ F = 0 ↔
        Transcendental K x₀ ∧ ∃ y₀ : L, χ.aevalAeval x₀ y₀ = 0 ∧ θ.aevalAeval x₀ y₀ = 0 := by
  refine ⟨fun β hβ ↦ ⟨F₀, hF₀, hβ⟩, fun x₀ ↦ ⟨fun hxF ↦ ⟨hF_tr x₀ hxF, ?_⟩, fun ⟨htr, hsol⟩ ↦ ?_⟩⟩
  · rw [← aeval_abelResultant_eq_zero_iff hχ θ x₀, hfact, map_mul, hxF, mul_zero]
  · have hr0 := (aeval_abelResultant_eq_zero_iff hχ θ x₀).mpr hsol
    rw [hfact, map_mul, Polynomial.aeval_map_algebraMap, mul_eq_zero] at hr0
    exact hr0.resolve_left (aeval_ne_zero_of_transcendental htr hF₀)
end ResultantAndSetup

/-! ### Section 2: Uniqueness and Rationality of $y_i$ and Curve Function Representation -/

section UniqueYAndCurveRep

/-- A monic polynomial of positive degree over a field with nonzero discriminant is coprime to its
derivative. -/
theorem isCoprime_of_discr_ne_zero {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (hn : 1 ≤ p.natDegree) (hd : p.discr ≠ 0) : IsCoprime p p.derivative := by
  by_contra hncop
  have hres0 : Polynomial.resultant p p.derivative = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp.ne_zero, hncop⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le (p := p))
  have h2 := Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)
  rw [hk, Polynomial.resultant_add_right_deg p p.derivative p.natDegree p.derivative.natDegree k
    le_rfl, show Polynomial.resultant p p.derivative p.natDegree p.derivative.natDegree =
      Polynomial.resultant p p.derivative from rfl,
    hres0, mul_zero, hp.leadingCoeff, mul_one] at h2
  exact hd ((mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- If $p \in F[X]$ is coprime to $p'$, then $p'(z) \neq 0$ at every root $z$ of $p$. -/
theorem deriv_eval_ne_zero_of_isCoprime {F : Type*} [Field F] {p : F[X]}
    (hcop : IsCoprime p p.derivative) {z : F} (hz : p.eval z = 0) : p.derivative.eval z ≠ 0 := by
  intro hd0; obtain ⟨u, v, huv⟩ := hcop
  have hev := congrArg (Polynomial.eval z) huv
  simp only [eval_add, eval_mul, eval_one, hz, hd0, mul_zero, add_zero] at hev
  exact zero_ne_one hev

/-- In characteristic zero, a monic bivariate polynomial $\chi \in K[X][Y]$ that is irreducible over
$K(X)$ has nonzero $Y$-discriminant $\Delta_Y(\chi) \in K[X]$. -/
theorem discr_ne_zero_of_irreducible_ratFunc {K : Type*} [Field K] [CharZero K] {χ : K[X][Y]}
    (hχ : χ.Monic) (hirr : Irreducible (χ.map (algebraMap K[X] (RatFunc K)))) :
    χ.discr ≠ 0 := by
  let φ := algebraMap K[X] (RatFunc K)
  have hχ_deg_pos : 0 < χ.degree := by
    have hdeg_pos : 0 < (χ.map φ).degree := hirr.degree_pos
    rwa [degree_map_eq_of_injective (RatFunc.algebraMap_injective K)] at hdeg_pos
  have hres_ne := Polynomial.resultant_ne_zero _ _ hirr.separable
  intro hd0; apply hres_ne
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le (p := χ.map φ))
  have hmap_res := (Polynomial.resultant_map_map χ χ.derivative χ.natDegree (χ.natDegree - 1)
    φ).symm
  rw [← Polynomial.derivative_map, Polynomial.resultant_deriv hχ_deg_pos, hd0, mul_zero, map_zero,
    ← hχ.natDegree_map φ, hk, Polynomial.resultant_add_right_deg (χ.map φ) (χ.map φ).derivative
      (χ.map φ).natDegree (χ.map φ).derivative.natDegree k le_rfl] at hmap_res
  simpa [(hχ.map φ).coeff_natDegree, (hχ.map φ).leadingCoeff] using hmap_res.symm

/-- Specializing $\chi \in K[X][Y]$ at $X = x_0 \in L$ commutes with taking the $Y$-discriminant
when $\chi$ is monic of positive $Y$-degree. -/
theorem aeval_discr_of_monic {K L : Type*} [CommRing K] [CommRing L] [Nontrivial L]
    [Algebra K L] {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (x₀ : L) :
    Polynomial.aeval x₀ χ.discr = (bivarEvalX x₀ χ).discr := by
  let φ := (Polynomial.aeval (R := K) x₀).toRingHom
  have hχL_monic : (bivarEvalX x₀ χ).Monic := by rw [bivarEvalX_def]; exact hχ.map φ
  have hndeg : (bivarEvalX x₀ χ).natDegree = χ.natDegree := by
    rw [bivarEvalX_def]; exact hχ.natDegree_map φ
  have h1 := (Polynomial.resultant_map_map χ χ.derivative χ.natDegree (χ.natDegree - 1) φ).symm
  rw [← bivarEvalX_def, ← bivarEvalX_def, bivarEvalX_derivative, ← hndeg,
    Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp (hndeg.symm ▸ hn)), hndeg,
    Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hn), hχ.leadingCoeff,
    hχL_monic.leadingCoeff, mul_one, mul_one, map_mul, map_pow, map_neg, map_one] at h1
  have hsign : ((-1 : L) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) *
      ((-1 : L) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc Polynomial.aeval x₀ χ.discr
      = ((-1 : L) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) *
          (((-1 : L) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) * φ χ.discr) := by
        rw [← mul_assoc, hsign, one_mul]; rfl
    _ = (bivarEvalX x₀ χ).discr := by rw [h1, ← mul_assoc, hsign, one_mul]

/-- If $\chi \in K[X][Y]$ is monic of $Y$-degree $\ge 1$ with $\Delta_Y(\chi) \neq 0$ and
$x_0 \in L$ is transcendental over $K$, then $\chi(x_0, Y)$ is coprime to its $Y$-derivative. -/
theorem isCoprime_bivarEvalX_of_transcendental {K L : Type*} [Field K] [Field L] [Algebra K L]
    {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0)
    {x₀ : L} (htr : Transcendental K x₀) :
    IsCoprime (bivarEvalX x₀ χ) (bivarEvalX x₀ χ).derivative := by
  have hp_monic : (bivarEvalX x₀ χ).Monic := by rw [bivarEvalX_def]; exact hχ.map _
  have hp_ndeg : (bivarEvalX x₀ χ).natDegree = χ.natDegree := by
    rw [bivarEvalX_def]; exact hχ.natDegree_map _
  have hp_discr : (bivarEvalX x₀ χ).discr ≠ 0 := by
    rw [← aeval_discr_of_monic hχ hn x₀]; exact aeval_ne_zero_of_transcendental htr hdiscr
  exact isCoprime_of_discr_ne_zero hp_monic (hp_ndeg.symm ▸ hn) hp_discr

private theorem pow_trivSqZeroExt {L : Type*} [CommRing L] (z dz : L) (k : ℕ) :
    (TrivSqZeroExt.inl z + TrivSqZeroExt.inr dz : TrivSqZeroExt L L) ^ k =
      TrivSqZeroExt.inl (z ^ k) + TrivSqZeroExt.inr ((k : L) * z ^ (k - 1) * dz) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    rcases k with _ | k
    · ext <;> simp
    · ext
      · simp [pow_succ]
      · simp only [Nat.add_sub_cancel, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, Nat.cast_add, Nat.cast_one,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        rw [pow_succ]; ring

private theorem aeval_trivSqZeroExt {L : Type*} [CommRing L] (x₀ dx : L) (p : L[X]) :
    Polynomial.aeval (TrivSqZeroExt.inl x₀ + TrivSqZeroExt.inr dx : TrivSqZeroExt L L) p =
      TrivSqZeroExt.inl (p.eval x₀) + TrivSqZeroExt.inr (p.derivative.eval x₀ * dx) := by
  have halg : ∀ c : L, algebraMap L (TrivSqZeroExt L L) c = TrivSqZeroExt.inl c := fun _ ↦ rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq, add_mul]; ext <;> simp
  | monomial m c =>
    rcases m with _ | m
    · simp [halg]
    · simp only [aeval_monomial, eval_monomial, derivative_monomial, Nat.add_sub_cancel,
        pow_trivSqZeroExt x₀ dx (m + 1), halg]
      ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]; ring

private theorem dual_taylor_eval {L : Type*} [CommRing L] (P : L[X][Y]) (x₀ dx y₀ dy : L) :
    (P.map (Polynomial.aeval (R := L) (TrivSqZeroExt.inl x₀ + TrivSqZeroExt.inr dx :
        TrivSqZeroExt L L)).toRingHom).eval
      (TrivSqZeroExt.inl y₀ + TrivSqZeroExt.inr dy) =
      TrivSqZeroExt.inl (P.evalEval x₀ y₀) +
        TrivSqZeroExt.inr
          ((PaperLib.Derivation.mapCoeffsPoly Polynomial.derivative' P).evalEval x₀ y₀ * dx +
            P.derivative.evalEval x₀ y₀ * dy) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.map_add, eval_add, evalEval_add, map_add, hP, hQ]; ext <;> simp; ring
  | monomial n p =>
    rw [Polynomial.map_monomial, eval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_trivSqZeroExt x₀ dx p, pow_trivSqZeroExt y₀ dy n,
      PaperLib.Derivation.mapCoeffsPoly_monomial]
    rcases n with _ | n
    · simp [evalEval]
    · simp only [evalEval, eval_monomial, eval_mul, eval_C, eval_pow, derivative_monomial,
        Nat.add_sub_cancel, Polynomial.derivative'_apply]
      ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]; ring

private theorem snd_prod_trivSqZeroExt {ι L : Type*} [DecidableEq ι] [CommRing L] (s : Finset ι)
    (a b : ι → L) :
    (∏ i ∈ s, (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (b i) : TrivSqZeroExt L L)).snd =
      ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hfst : (∏ i ∈ s, (TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (b i) :
        TrivSqZeroExt L L)).fst = ∏ i ∈ s, a i := by
      change TrivSqZeroExt.fstHom L L L _ = _; rw [map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [TrivSqZeroExt.fst_add]
    rw [Finset.prod_insert hi₀, TrivSqZeroExt.snd_mul, Finset.sum_insert hi₀,
      Finset.erase_insert hi₀]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, ih, hfst,
      Finset.mul_sum, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    rw [add_comm]; congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm,
        Finset.prod_insert (mt Finset.mem_of_mem_erase hi₀)]; ring

private theorem deriv_resultant_eq_zero_of_two_common_roots {K A L : Type*} [Field K] [CommRing A]
    [Field L] [IsAlgClosed L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) {θ : A[X][Y]} {x₀ y₁ y₂ : L}
    (hdiscr : (bivarEvalX x₀ χ).discr ≠ 0) (hne : y₁ ≠ y₂)
    (hχ1 : χ.aevalAeval x₀ y₁ = 0) (hθ1 : θ.aevalAeval x₀ y₁ = 0)
    (hχ2 : χ.aevalAeval x₀ y₂ = 0) (hθ2 : θ.aevalAeval x₀ y₂ = 0) :
    ((abelResultant χ θ).map (algebraMap A L)).derivative.eval x₀ = 0 := by
  classical
  let p := bivarEvalX x₀ χ
  have hp_monic : p.Monic := by dsimp only [p]; rw [bivarEvalX_def]; exact hχ.map _
  have hp_ndeg : p.natDegree = χ.natDegree := by
    dsimp only [p]; rw [bivarEvalX_def]; exact hχ.natDegree_map _
  have hsep := isCoprime_of_discr_ne_zero hp_monic (hp_ndeg.symm ▸ hn) hdiscr
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  let S : Finset L := p.roots.toFinset
  have hp_prod : p = ∏ y ∈ S, (X - C y) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic]; symm
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hy₁S : y₁ ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hp_monic.ne_zero).mpr
    (by rw [IsRoot.def, eval_bivarEvalX]; exact hχ1))
  have hy₂S : y₂ ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hp_monic.ne_zero).mpr
    (by rw [IsRoot.def, eval_bivarEvalX]; exact hχ2))
  let χL : L[X][Y] := bivarMap L χ; let θL : L[X][Y] := bivarMap L θ
  let dy : L → L := fun y ↦
    -((PaperLib.Derivation.mapCoeffsPoly Polynomial.derivative' χL).evalEval x₀ y) /
      (χL.derivative.evalEval x₀ y)
  let xE : TrivSqZeroExt L L := TrivSqZeroExt.inl x₀ + TrivSqZeroExt.inr 1
  let yE : L → TrivSqZeroExt L L := fun y ↦ TrivSqZeroExt.inl y + TrivSqZeroExt.inr (dy y)
  have hχL_eval : ∀ y, χL.evalEval x₀ y = p.eval y := fun y ↦ by
    rw [← coe_aevalAeval_eq_evalEval, aevalAeval_bivarMap, ← eval_bivarEvalX]
  have hχL_der : ∀ y, χL.derivative.evalEval x₀ y = p.derivative.eval y := fun y ↦ by
    rw [← bivarMap_derivative L χ, ← coe_aevalAeval_eq_evalEval, aevalAeval_bivarMap,
      ← eval_bivarEvalX, bivarEvalX_derivative]
  have hrootE : ∀ y ∈ S, (χL.map (Polynomial.aeval (R := L) xE).toRingHom).eval (yE y) = 0 :=
    fun y hy ↦ by
      have hy0 : p.eval y = 0 := (mem_roots hp_monic.ne_zero).mp (Multiset.mem_toFinset.mp hy)
      rw [dual_taylor_eval, hχL_eval, hχL_der, hy0]; dsimp only [dy]
      rw [hχL_der, mul_div_cancel₀ _ (deriv_eval_ne_zero_of_isCoprime hsep hy0)]; ext <;> simp
  have hsplitE : χL.map (Polynomial.aeval (R := L) xE).toRingHom = ∏ y ∈ S, (X - C (yE y)) := by
    let LHS := χL.map (Polynomial.aeval (R := L) xE).toRingHom
    let RHS := ∏ y ∈ S, (X - C (yE y))
    have hmonL : LHS.Monic := (bivarMap_monic L hχ).map _
    have hmonR : RHS.Monic := monic_prod_of_monic S _ fun y _ ↦ monic_X_sub_C _
    have hcardS : S.card = χ.natDegree := by
      have hc := congrArg Polynomial.natDegree hp_prod
      rw [natDegree_prod_of_monic S _ (fun y _ ↦ monic_X_sub_C _), hp_ndeg] at hc
      simp_rw [natDegree_X_sub_C] at hc; rw [Finset.sum_const, smul_eq_mul, mul_one] at hc
      exact hc.symm
    have hdegL' : LHS.natDegree = χ.natDegree := by
      dsimp only [LHS, χL]
      rw [(bivarMap_monic L hχ).natDegree_map, natDegree_bivarMap_of_monic L hχ]
    have hdegR' : RHS.natDegree = χ.natDegree := by
      dsimp only [RHS]; rw [natDegree_prod_of_monic S _ (fun y _ ↦ monic_X_sub_C _)]
      simp_rw [natDegree_X_sub_C]; rw [Finset.sum_const, smul_eq_mul, mul_one, hcardS]
    let diff := LHS - RHS
    have hfst_diff : diff.map (TrivSqZeroExt.fstHom L L L).toRingHom = 0 := by
      dsimp only [diff, LHS, RHS]; rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_prod]
      have hcomp : (TrivSqZeroExt.fstHom L L L).toRingHom.comp
          (Polynomial.aeval (R := L) xE).toRingHom = Polynomial.evalRingHom x₀ := by
        ext c; · simp
        · dsimp only [xE]; simp [TrivSqZeroExt.fst_add]
      have hp_eq : χL.map (Polynomial.evalRingHom x₀) = p := by
        dsimp only [χL, p]; rw [bivarEvalX_def, bivarMap_def, Polynomial.map_map]
        congr 1; ext <;> simp
      rw [hcomp, hp_eq, hp_prod]
      have hyE_fst : ∀ y : L, TrivSqZeroExt.fstHom L L L (yE y) = y := fun y ↦ by
        dsimp only [yE]; simp [TrivSqZeroExt.fst_add]
      simp [hyE_fst]
    have hdeg_diff : diff.degree < (χ.natDegree : WithBot ℕ) :=
      (degree_sub_lt_left (by rw [degree_eq_natDegree hmonL.ne_zero,
        degree_eq_natDegree hmonR.ne_zero, hdegL', hdegR']) hmonL.ne_zero
        (by rw [hmonL.leadingCoeff, hmonR.leadingCoeff])).trans_eq
        (by rw [degree_eq_natDegree hmonL.ne_zero, hdegL'])
    have hdiff_zero_ge : ∀ k, ¬ k < χ.natDegree → diff.coeff k = 0 := fun k hk ↦ by
      rcases eq_or_ne diff 0 with hd0 | hd0; · simp [hd0]
      rw [degree_eq_natDegree hd0, Nat.cast_lt] at hdeg_diff
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    let g : L[X] := ∑ k ∈ Finset.range χ.natDegree, monomial k (diff.coeff k).snd
    have hg_coeff : ∀ k, g.coeff k = (diff.coeff k).snd := fun k ↦ by
      change Polynomial.lcoeff L k g = _; dsimp only [g]; rw [map_sum]
      simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs with hk; · rfl
      · simp [hdiff_zero_ge k hk]
    have hrhs_c : ∀ k, (∑ m ∈ Finset.range χ.natDegree,
        monomial m (TrivSqZeroExt.inr (g.coeff m) : TrivSqZeroExt L L)).coeff k =
        if k < χ.natDegree then TrivSqZeroExt.inr (g.coeff k) else 0 := fun k ↦ by
      change Polynomial.lcoeff (TrivSqZeroExt L L) k _ = _; rw [map_sum]
      simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_range]
    have hdiff_eq : diff = ∑ k ∈ Finset.range χ.natDegree,
        monomial k (TrivSqZeroExt.inr (g.coeff k)) := by
      ext k
      · rw [hrhs_c k, show (diff.coeff k).fst = 0 by
          simpa using congrArg (fun q ↦ q.coeff k) hfst_diff]; split_ifs <;> simp
      · rw [hrhs_c k]; split_ifs with hk <;> simp [hg_coeff, hdiff_zero_ge, hk]
    have hg_roots : ∀ y ∈ S, g.eval y = 0 := fun y hy ↦ by
      have hev0 : diff.eval (yE y) = 0 := by
        dsimp only [diff, RHS]
        rw [eval_sub, hrootE y hy, eval_prod, Finset.prod_eq_zero hy (by simp), sub_zero]
      have hg_sum : g = ∑ k ∈ Finset.range χ.natDegree, monomial k (g.coeff k) := by
        dsimp only [g]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hg_coeff k]
      have hev_inr : diff.eval (yE y) = TrivSqZeroExt.inr (g.eval y) := by
        change Polynomial.evalRingHom (yE y) diff =
          TrivSqZeroExt.inrHom L L (Polynomial.evalRingHom y g)
        conv_lhs => rw [hdiff_eq]
        conv_rhs => rw [hg_sum]
        rw [map_sum, map_sum, map_sum (TrivSqZeroExt.inrHom L L)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [coe_evalRingHom, eval_monomial, TrivSqZeroExt.inrHom_apply]
        ext <;> simp [yE, TrivSqZeroExt.snd_mul, smul_eq_mul]
      exact congrArg TrivSqZeroExt.snd (hev_inr.symm.trans hev0)
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hdeg_g_lt : g.natDegree < χ.natDegree := by
        by_contra hge
        exact mt leadingCoeff_eq_zero.mp hg_ne
          (by rw [leadingCoeff, hg_coeff, hdiff_zero_ge _ hge, TrivSqZeroExt.snd_zero])
      have hcard_le : S.card ≤ g.roots.card := by
        dsimp only [S]; rw [Multiset.toFinset_card_of_nodup hnodup]
        exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr fun y hy ↦
          (mem_roots hg_ne).mpr (hg_roots y (Multiset.mem_toFinset.mpr hy)))
      have := hcard_le.trans (card_roots' g); omega
    exact sub_eq_zero.mp (by change diff = 0; rw [hdiff_eq, hg0]; simp)
  let φE : A[X] →+* TrivSqZeroExt L L :=
    (Polynomial.aeval (R := L) xE).toRingHom.comp (Polynomial.mapRingHom (algebraMap A L))
  have hχ_map_φE : (bivarMap A χ).map φE = χL.map (Polynomial.aeval (R := L) xE).toRingHom := by
    dsimp only [φE, χL]; rw [bivarMap_def, bivarMap_def, Polynomial.map_map, Polynomial.map_map]
    congr 1; ext <;> simp [IsScalarTower.algebraMap_apply K A L]
  have hresE := abelResultant_eq_prod_roots hχ θ φE S yE (hχ_map_φE.trans hsplitE)
  have hθ_map_φE : θ.map φE = θL.map (Polynomial.aeval (R := L) xE).toRingHom := by
    dsimp only [φE, θL]; rw [bivarMap_def, Polynomial.map_map]
  rw [hθ_map_φE] at hresE
  let rL := (abelResultant χ θ).map (algebraMap A L)
  have hlhs_snd : (φE (abelResultant χ θ)).snd = rL.derivative.eval x₀ := by
    change (Polynomial.aeval xE rL).snd = _; rw [aeval_trivSqZeroExt x₀ 1 rL]; simp
  have hrhs : ∏ y ∈ S, (θL.map (Polynomial.aeval (R := L) xE).toRingHom).eval (yE y) =
      ∏ y ∈ S, (TrivSqZeroExt.inl (θ.aevalAeval x₀ y) +
        TrivSqZeroExt.inr
          ((PaperLib.Derivation.mapCoeffsPoly Polynomial.derivative' θL).evalEval x₀ y * 1 +
            θL.derivative.evalEval x₀ y * dy y)) :=
    Finset.prod_congr rfl fun y _ ↦ by
      rw [dual_taylor_eval θL x₀ 1 y (dy y)]
      congr 2; rw [← coe_aevalAeval_eq_evalEval]; exact aevalAeval_bivarMap x₀ y θ
  have hsnd := congrArg TrivSqZeroExt.snd (hresE.trans hrhs)
  rw [hlhs_snd, snd_prod_trivSqZeroExt] at hsnd; rw [hsnd]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  suffices ∏ z ∈ S.erase y, θ.aevalAeval x₀ z = 0 by rw [this, zero_mul]
  by_cases hy1 : y = y₁
  · subst hy1; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hy₂S⟩) hθ2
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hy1, hy₁S⟩) hθ1

/-- When $F$ and $F'$ are coprime over $L$, every root $x_0$ of $F$ in $L$ admits a unique common
root $y_0 \in L$ of $\chi(x_0, Y) = 0$ and $\theta(x_0, Y) = 0$. -/
theorem unique_y_of_coprime {K A L : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} {F₀ : K[X]} (hF₀ : F₀ ≠ 0)
    {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcopL : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {x₀ : L} (hxF : Polynomial.aeval x₀ F = 0) :
    ∃! y₀ : L, χ.aevalAeval x₀ y₀ = 0 ∧ θ.aevalAeval x₀ y₀ = 0 := by
  have htr : Transcendental K x₀ := hF_tr x₀ hxF
  obtain ⟨y₀, hy₀⟩ :=
    ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 x₀).mp hxF |>.2
  refine ⟨y₀, hy₀, fun y' hy' ↦ by_contra fun hne ↦ ?_⟩
  have hd_ne : (bivarEvalX x₀ χ).discr ≠ 0 := by
    rw [← aeval_discr_of_monic hχ hn x₀]; exact aeval_ne_zero_of_transcendental htr hdiscr
  have hr_der0 := deriv_resultant_eq_zero_of_two_common_roots hχ hn hd_ne
    (Ne.symm hne) hy₀.1 hy₀.2 hy'.1 hy'.2
  have hrL : (abelResultant χ θ).map (algebraMap A L) =
      F₀.map (algebraMap K L) * F.map (algebraMap A L) := by
    rw [hfact, Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]
  have hFL0 : (F.map (algebraMap A L)).eval x₀ = 0 := by rwa [Polynomial.eval_map_algebraMap]
  have hF₀0 : (F₀.map (algebraMap K L)).eval x₀ ≠ 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact aeval_ne_zero_of_transcendental htr hF₀
  rw [hrL, derivative_mul, eval_add, eval_mul, eval_mul, hFL0, mul_zero, zero_add] at hr_der0
  exact mul_ne_zero hF₀0 (deriv_eval_ne_zero_of_isCoprime hcopL hFL0) hr_der0

private theorem gcd_map_field {E L : Type*} [Field E] [Field L] [DecidableEq E] [DecidableEq L]
    (φ : E →+* L) {p q : E[X]} (hp : p ≠ 0) :
    (GCDMonoid.gcd p q).map φ = GCDMonoid.gcd (p.map φ) (q.map φ) := by
  let gE := GCDMonoid.gcd p q; let gL := GCDMonoid.gcd (p.map φ) (q.map φ)
  have hpL0 : p.map φ ≠ 0 := Polynomial.map_ne_zero hp
  have hmon1 : (gE.map φ).Monic := by
    have hm : gE.Monic := by
      dsimp only [gE]; rw [← normalize_gcd]; exact Polynomial.monic_normalize (by simp [hp])
    exact hm.map φ
  have hmon2 : gL.Monic := by
    dsimp only [gL]; rw [← normalize_gcd]; exact Polynomial.monic_normalize (by simp [hpL0])
  have hdvd1 : gE.map φ ∣ gL :=
    dvd_gcd (Polynomial.map_dvd φ (gcd_dvd_left p q)) (Polynomial.map_dvd φ (gcd_dvd_right p q))
  obtain ⟨u, hu⟩ : Associated (EuclideanDomain.gcd p q) gE := associated_of_dvd_dvd
    (dvd_gcd (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q))
    (EuclideanDomain.dvd_gcd (gcd_dvd_left p q) (gcd_dvd_right p q))
  have hdvd2 : gL ∣ gE.map φ := by
    rw [show gE = (u : E[X]) * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) by
      rw [← EuclideanDomain.gcd_eq_gcd_ab p q, mul_comm, hu]]
    simp only [Polynomial.map_mul, Polynomial.map_add]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (gcd_dvd_right _ _) _)) _
  exact eq_of_monic_of_associated hmon1 hmon2 (associated_of_dvd_dvd hdvd1 hdvd2)

/-- If $F(x)$ and $F'(x)$ are coprime, every root $x_i$ of $F$ in $L$ has a unique $y_i \in L$
satisfying $\chi(x_i, y_i) = \theta(x_i, y_i) = 0$; the monic gcd of $\chi(x_i, Y)$ and
$\theta(x_i, Y)$ equals $Y - y_i$; any family of distinct transcendental solution pairs has
pairwise distinct $x$-coordinates; and $y_i \in A(x_i)$. -/
theorem unique_y_coord_and_gcd {K A L : Type*} [Field K] [Field A] [Field L] [IsAlgClosed L]
    [DecidableEq L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} {F₀ : K[X]}
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime F F.derivative) :
    (∀ x₀ : L, Polynomial.aeval x₀ F = 0 →
      ∃! y₀ : L, χ.aevalAeval x₀ y₀ = 0 ∧ θ.aevalAeval x₀ y₀ = 0) ∧
    (∀ {x₀ y₀ : L}, Polynomial.aeval x₀ F = 0 → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 →
      GCDMonoid.gcd (bivarEvalX x₀ χ) (bivarEvalX x₀ θ) = X - C y₀ ∧
        y₀ ∈ IntermediateField.adjoin A ({x₀} : Set L)) ∧
    ∀ {ι : Type*} {x y : ι → L}, Function.Injective (fun i ↦ (x i, y i)) →
      (∀ i, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
        θ.aevalAeval (x i) (y i) = 0) → Function.Injective x := by
  have hcopL : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative := by
    rw [Polynomial.derivative_map]; exact (Polynomial.isCoprime_map (algebraMap A L)).mpr hcop
  have huniq := fun x₀ hxF ↦ unique_y_of_coprime hχ hn hdiscr hF₀ hfact hF_tr hcopL (x₀ := x₀) hxF
  refine ⟨huniq, fun {x₀ y₀} hxF hχ0 hθ0 ↦ ?_, fun {ι x y} hinj hsol i j hij ↦ ?_⟩
  · have htr : Transcendental K x₀ := hF_tr x₀ hxF
    let p := bivarEvalX x₀ χ; let q := bivarEvalX x₀ θ; let g := GCDMonoid.gcd p q
    have hp_monic : p.Monic := by dsimp only [p]; rw [bivarEvalX_def]; exact hχ.map _
    have hg0 : g ≠ 0 := by simp [g, hp_monic.ne_zero]
    have hg_monic : g.Monic := by
      rw [show g = normalize g from (normalize_gcd p q).symm]; exact Polynomial.monic_normalize hg0
    obtain ⟨h, hh⟩ : X - C y₀ ∣ g := dvd_gcd
      (dvd_iff_isRoot.mpr (by simpa [p] using hχ0)) (dvd_iff_isRoot.mpr (by simpa [q] using hθ0))
    have hh_monic : h.Monic := (monic_X_sub_C y₀).of_mul_monic_left (hh ▸ hg_monic)
    have hh1 : h = 1 := by
      by_contra hh_ne1
      obtain ⟨y', hy'⟩ := IsAlgClosed.exists_root h fun hd0 ↦ hh_ne1
        (eq_one_of_monic_natDegree_zero hh_monic (natDegree_eq_zero_iff_degree_le_zero.mpr hd0.le))
      have hg_root : g.eval y' = 0 := by rw [hh, eval_mul, hy'.eq_zero, mul_zero]
      have hp_root : χ.aevalAeval x₀ y' = 0 := by
        rw [← eval_bivarEvalX]; exact eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left p q) hg_root
      have hq_root : θ.aevalAeval x₀ y' = 0 := by
        rw [← eval_bivarEvalX]
        exact eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right p q) hg_root
      have hy'_eq : y' = y₀ := (huniq x₀ hxF).unique ⟨hp_root, hq_root⟩ ⟨hχ0, hθ0⟩
      subst hy'_eq
      obtain ⟨w, hw⟩ : (X - C y') ^ 2 ∣ p :=
        dvd_trans (by rw [sq, hh]; exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hy'))
          (show g ∣ p from gcd_dvd_left p q)
      have hp_der0 : p.derivative.eval y' = 0 := by simp [hw, sq, mul_assoc, derivative_mul]
      exact deriv_eval_ne_zero_of_isCoprime
        (isCoprime_bivarEvalX_of_transcendental hχ hn hdiscr htr)
        (by rw [eval_bivarEvalX]; exact hχ0) hp_der0
    have hgcd_eq : g = X - C y₀ := by rw [hh, hh1, mul_one]
    refine ⟨hgcd_eq, ?_⟩
    classical
    let E := IntermediateField.adjoin A ({x₀} : Set L)
    let xE : E := ⟨x₀, IntermediateField.mem_adjoin_simple_self A x₀⟩
    let pE : E[X] := bivarEvalX xE (bivarMap A χ); let qE : E[X] := bivarEvalX xE θ
    have hpE_map : pE.map (algebraMap E L) = p := by
      dsimp only [pE, p]
      rw [bivarEvalX_def, bivarEvalX_def, Polynomial.map_map, bivarMap_def, Polynomial.map_map]
      congr 1; ext <;> simp [xE, IsScalarTower.algebraMap_apply K A L]
    have hqE_map : qE.map (algebraMap E L) = q := by
      dsimp only [qE, q]; rw [bivarEvalX_def, bivarEvalX_def, Polynomial.map_map]
      congr 1; ext <;> simp [xE]
    have hpE_ne : pE ≠ 0 := by
      dsimp only [pE]; rw [bivarEvalX_def]; exact ((bivarMap_monic A hχ).map _).ne_zero
    have hgE_map : (GCDMonoid.gcd pE qE).map (algebraMap E L) = X - C y₀ := by
      rw [gcd_map_field (algebraMap E L) hpE_ne, hpE_map, hqE_map]; exact hgcd_eq
    have hc0 := congrArg (fun r : L[X] ↦ -r.coeff 0) hgE_map
    simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_neg] at hc0
    rw [← hc0]; exact (-(GCDMonoid.gcd pE qE).coeff 0).2
  · have hxi_F : Polynomial.aeval (x i) F = 0 :=
      ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 (x i)).mpr
        ⟨(hsol i).1, y i, (hsol i).2⟩
    exact hinj (Prod.ext hij ((huniq (x i) hxi_F).unique (hsol i).2 (hij ▸ (hsol j).2)))

/-- Every element $f$ of the curve function field $E = K(X)[Y] / (\chi(X, Y))$ for a monic
irreducible $\chi \in K[X][Y]$ in characteristic zero admits a representation
$f = f_1(x, y) / (f_2(x) \chi'_Y(x, y))$ with $f_1 \in K[X][Y]$, $\deg_Y f_1 < \deg_Y \chi$, and
$0 \neq f_2 \in K[X]$. -/
theorem curve_function_eq_div_chi_deriv {K : Type*} [Field K] [CharZero K] {χ : K[X][Y]}
    (hχ : χ.Monic) (hirr : Irreducible (χ.map (algebraMap K[X] (RatFunc K)))) :
    let χK : (RatFunc K)[X] := χ.map (algebraMap K[X] (RatFunc K))
    have : Fact (Irreducible χK) := ⟨hirr⟩
    AdjoinRoot.mk χK (χ.derivative.map (algebraMap K[X] (RatFunc K))) ≠ 0 ∧
      ∀ f : AdjoinRoot χK, ∃ (f₁ : K[X][Y]) (f₂ : K[X]),
        (f₁ = 0 ∨ f₁.natDegree < χ.natDegree) ∧ f₂ ≠ 0 ∧
          algebraMap K[X] (RatFunc K) f₂ ≠ 0 ∧
          f = AdjoinRoot.mk χK (f₁.map (algebraMap K[X] (RatFunc K))) /
            (AdjoinRoot.of χK (algebraMap K[X] (RatFunc K) f₂) *
              AdjoinRoot.mk χK (χ.derivative.map (algebraMap K[X] (RatFunc K)))) := by
  intro χK hfact
  let φ := algebraMap K[X] (RatFunc K)
  have hχK_monic : χK.Monic := hχ.map φ
  have hder_ne : AdjoinRoot.mk χK (χ.derivative.map φ) ≠ 0 := by
    rw [← Polynomial.derivative_map χ φ, Ne, AdjoinRoot.mk_eq_zero]
    intro hdvd; obtain ⟨u, v, huv⟩ := hirr.separable
    exact hirr.not_isUnit (isUnit_of_dvd_one
      (huv ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)))
  refine ⟨hder_ne, fun f ↦ ?_⟩
  let g := AdjoinRoot.mk χK (χ.derivative.map φ) * f
  let P : (RatFunc K)[X] := AdjoinRoot.modByMonicHom hχK_monic g
  have hP_mk : AdjoinRoot.mk χK P = g := AdjoinRoot.mk_leftInverse hχK_monic g
  have hP_deg : P.degree < χK.degree := by
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective g
    dsimp only [P]; rw [← hq, AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt q hχK_monic
  let f₂ : K[X] := ∏ j ∈ Finset.range χ.natDegree, (P.coeff j).denom
  have hf₂_ne : f₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (P.coeff j).denom_ne_zero
  have hφf₂_ne : φ f₂ ≠ 0 := RatFunc.algebraMap_ne_zero hf₂_ne
  let c : ℕ → K[X] := fun j ↦
    (P.coeff j).num * (∏ i ∈ (Finset.range χ.natDegree).erase j, (P.coeff i).denom)
  let f₁ : K[X][Y] := ∑ j ∈ Finset.range χ.natDegree, monomial j (c j)
  have hf₁_deg : f₁ = 0 ∨ f₁.natDegree < χ.natDegree := by
    by_cases hf10 : f₁ = 0; · exact Or.inl hf10
    have hn : 1 ≤ χ.natDegree := by have hd := hirr.natDegree_pos; rwa [hχ.natDegree_map φ] at hd
    have hle : f₁.natDegree ≤ χ.natDegree - 1 := (natDegree_sum_le _ _).trans (Finset.sup_le
      fun j hj ↦ (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
    exact Or.inr (by omega)
  have hf₁_map : f₁.map φ = C (φ f₂) * P := by
    have hP_sum : P = ∑ j ∈ Finset.range χ.natDegree, monomial j (P.coeff j) := by
      rcases eq_or_ne P 0 with hP0 | hP0; · simp [hP0]
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hχK_monic.ne_zero, hχ.natDegree_map φ,
        Nat.cast_lt] at hP_deg
      conv_lhs => rw [← Polynomial.sum_monomial_eq P]
      exact Polynomial.sum_eq_of_subset _ (fun _ ↦ monomial_zero_right _) fun j hj ↦
        Finset.mem_range.mpr ((le_natDegree_of_mem_supp j hj).trans_lt hP_deg)
    conv_rhs => rw [hP_sum]
    dsimp only [f₁]; rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.map_monomial, C_mul_monomial]; congr 1
    have hfac := (Finset.mul_prod_erase (Finset.range χ.natDegree)
      (fun i ↦ (P.coeff i).denom) hj).symm
    dsimp only [c]; rw [map_mul, show f₂ = _ from hfac, map_mul,
      (div_eq_iff (RatFunc.algebraMap_ne_zero (P.coeff j).denom_ne_zero)).mp
        (RatFunc.num_div_denom (P.coeff j))]; ring
  refine ⟨f₁, f₂, hf₁_deg, hf₂_ne, hφf₂_ne, ?_⟩
  have hmk : AdjoinRoot.mk χK (f₁.map φ) =
      (AdjoinRoot.of χK (φ f₂) * AdjoinRoot.mk χK (χ.derivative.map φ)) * f := by
    rw [hf₁_map, map_mul, AdjoinRoot.mk_C, hP_mk, mul_assoc]
  rw [hmk, mul_div_cancel_left₀ f
    (mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr hφf₂_ne) hder_ne)]
end UniqueYAndCurveRep

end Papers.arxiv_2410_03745
