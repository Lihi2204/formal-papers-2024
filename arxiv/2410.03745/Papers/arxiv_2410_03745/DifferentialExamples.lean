module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2410_03745.DifferentialFormula

import PaperLib.FieldTheory.Transcendence.DerivationExtension.Transcendence
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.Polynomial.Bivariate

/-!
# Worked Differential Examples and Multiplicity-$\nu_j$ Residue Calculus

Worked differential examples and Laurent-free multiplicity-$\nu_j$ residue formulas from Section 3
of David A. Cox, *Notes on Three Formulas of Abel* (`arXiv:2410.03745v1`), formalized under
standard Lean axioms. Source discrepancies: None.

## Main declarations

- `ratFuncResAt_abelRatFuncS_eq_iteratedDeriv`: Laurent-free iterated-derivative residue formula at
  a root $\beta$ of $f_2(x) F_0(x)$ of multiplicity $\nu \ge 1$.
- `roweChi`, `roweTheta`, `roweF0`, `roweF`, `rowe_example_3_1`, `rowe_example_3_2`: Rowe's
  quartic resultant factorizations.
- `ellipticExChi`, `ellipticExTheta`, `ellipticExResultant`, `ellipticEx_abelResultant`,
  `ellipticEx_abelOmegaPoly`, `ellipticEx_abelPolyR`: resultant and reduced numerator formulas for
  $y^2 = x^3 + 1$ and $\theta = x^2 + a x + b + c y$.
- `example_3_10_residues_and_exactness`, `example_3_11_residues_and_exactness`,
  `example_3_10_and_3_11_abel_formula_dv`: worked elliptic differential evaluations, exactness, and
  intended-domain `abel_formula_dv`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped Polynomial.Bivariate

/-! ### Section 1: Multiplicity-$\nu_j$ Residue Formula Without Laurent Expansions -/
section IteratedDerivResidue

private theorem mul_pow_abelRatFuncS_eq_div {K A L : Type*} [CommRing K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y])
    (f₁ : K[X][Y]) {f₂ F₀ : K[X]} {F : A[X]} {β : L} {ν : ℕ} {q : L[X]}
    (hfac_β : (f₂ * F₀).map (algebraMap K L) = (X - C β) ^ ν * q) :
    (RatFunc.X - RatFunc.C β) ^ ν * abelRatFuncS D χ θ f₁ f₂ F₀ F =
      algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) /
        algebraMap L[X] (RatFunc L) (q * F.map (algebraMap A L)) := by
  have hpow : algebraMap L[X] (RatFunc L) ((X - C β) ^ ν) = (RatFunc.X - RatFunc.C β) ^ ν := by
    rw [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [abelRatFuncS_def, ← Polynomial.map_mul, hfac_β, mul_assoc, map_mul, hpow, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero ν (TauCeti.RatFunc.X_sub_C_ne_zero β))]

/-- Multiplicity-$\nu$ residue formula for $S_D(x) = R_D(x) / (f_2(x) F_0(x) F(x))$ without
Laurent expansions: if $(f_2 F_0)(x) = (x - \beta)^\nu q(x)$ over $L$ with $\nu \ge 1$,
$q(\beta) \neq 0$, and $F(\beta) \neq 0$, then $(x - \beta)^\nu S_D(x)$ is regular at $\beta$ and
$\mathrm{res}_\beta(S_D) = \frac{1}{(\nu - 1)!}
\frac{d^{\nu - 1}}{dx^{\nu - 1}}\big((x - \beta)^\nu S_D(x)\big)\big|_{x = \beta}$. -/
theorem ratFuncResAt_abelRatFuncS_eq_iteratedDeriv {K A L : Type*} [Field K] [CommRing A]
    [Field L] [CharZero L] [Algebra K A] [Algebra K L] [Algebra A L]
    (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) {f₂ F₀ : K[X]} {F : A[X]}
    {β : L} {ν : ℕ} (hν : 1 ≤ ν) {q : L[X]}
    (hfac_β : (f₂ * F₀).map (algebraMap K L) = (X - C β) ^ ν * q)
    (hqβ : q.eval β ≠ 0) (hFβ : Polynomial.aeval β F ≠ 0) :
    (RatFunc.X - RatFunc.C β) ^ ν * abelRatFuncS D χ θ f₁ f₂ F₀ F ∈ (ratFuncPlaceAt β).integers ∧
      ratFuncResAt β (abelRatFuncS D χ θ f₁ f₂ F₀ F) =
        (((ν - 1).factorial : L)⁻¹) * ratFuncEvalAt β ((ratFuncDeriv^[ν - 1])
          ((RatFunc.X - RatFunc.C β) ^ ν * abelRatFuncS D χ θ f₁ f₂ F₀ F)) := by
  have hmem : (RatFunc.X - RatFunc.C β) ^ ν * abelRatFuncS D χ θ f₁ f₂ F₀ F ∈
      (ratFuncPlaceAt β).integers := by
    rw [mul_pow_abelRatFuncS_eq_div D χ θ f₁ hfac_β, mem_integers_adicOfIrreducible_X_sub_C_iff]
    intro h0; have hev := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h0
    rw [eval_mul, Polynomial.eval_map_algebraMap] at hev; exact mul_ne_zero hqβ hFβ hev
  exact ⟨hmem, ratFuncResAt_eq_iteratedDeriv hν hmem⟩

end IteratedDerivResidue

/-! ### Section 2: Quadratic Elimination Helpers and Derivation Extensions -/

section QuadraticHelpers

private theorem monic_X_sq_sub_C {S : Type*} [CommRing S] (P : S) : (X ^ 2 - C P : S[X]).Monic := by
  nontriviality S; exact (monic_X_pow 2).sub_of_left
    (degree_C_le.trans_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : 0 < 2)))

private theorem natDegree_X_sq_sub_C {S : Type*} [CommRing S] [Nontrivial S] (P : S) :
    (X ^ 2 - C P : S[X]).natDegree = 2 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt
    (natDegree_C P ▸ (by rw [natDegree_X_pow]; omega)), natDegree_X_pow]

private theorem resultant_X_sq_sub_C {S : Type*} [CommRing S] (P u Q : S) :
    Polynomial.resultant (X ^ 2 - C P) (C u * X + C Q) = Q ^ 2 - u ^ 2 * P := by
  nontriviality S; let h : S[X] := X ^ 2 - C P
  have hh_mon : h.Monic := monic_X_sq_sub_C P
  have hh_deg : h.natDegree = 2 := natDegree_X_sq_sub_C P
  let M := AdjoinRoot h; let φ : S →+* M := AdjoinRoot.of h
  have hφ_inj : Function.Injective φ := fun s₁ s₂ hs ↦ by
    have hdvd : h ∣ C (s₁ - s₂) := AdjoinRoot.mk_eq_zero.mp
      (by rw [C_sub, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_C, hs, sub_self])
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hh_mon).mpr hdvd
    rw [(Polynomial.modByMonic_eq_self_iff hh_mon).mpr (degree_C_le.trans_lt
      (by rw [degree_eq_natDegree hh_mon.ne_zero, hh_deg]; decide))] at hmod
    exact sub_eq_zero.mp (C_eq_zero.mp hmod)
  have : Nontrivial M := hφ_inj.nontrivial
  let g : S[X] := C u * X + C Q; let r : M := AdjoinRoot.root h
  have hr2 : r ^ 2 = φ P := by
    have hroot : AdjoinRoot.mk h h = 0 := AdjoinRoot.mk_self; dsimp only [h] at hroot
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hroot; exact sub_eq_zero.mp hroot
  have hsplit : h.map φ = ∏ i ∈ ({0, 1} : Finset (Fin 2)), (X - C (if i = 0 then r else -r)) := by
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]; dsimp only [h]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hr2,
      C_pow, C_neg]; ring
  have hres := map_resultant_of_monic φ hh_mon g
  have hlc : (∏ i ∈ ({0, 1} : Finset (Fin 2)),
      (X - C (if i = 0 then r else -r) : M[X]).leadingCoeff) ≠ 0 := by
    simp [(monic_X_sub_C _).leadingCoeff]
  rw [hsplit, Polynomial.resultant_prod_left ({0, 1} : Finset (Fin 2))
    (fun i ↦ X - C (if i = 0 then r else -r)) (g.map φ) (g.map φ).natDegree hlc le_rfl,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hres
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, natDegree_X_sub_C,
    Polynomial.resultant_X_sub_C_left _ _ _ le_rfl] at hres
  have hev1 : (g.map φ).eval r = φ u * r + φ Q := by dsimp only [g]; simp
  have hev2 : (g.map φ).eval (-r) = -(φ u * r) + φ Q := by dsimp only [g]; simp
  rw [hev1, hev2] at hres; apply hφ_inj; rw [hres, map_sub, map_pow, map_mul, map_pow, ← hr2]; ring

private theorem cofactorPoly_Y_sq_sub_C {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (P : K[X]) (u Q : A[X]) :
    cofactorPoly (Y ^ 2 - C P : K[X][Y]) (C u * Y + C Q : A[X][Y]) = C Q - C u * Y := by
  nontriviality A; rw [cofactorPoly_def]
  have hdiv : ((Y ^ 2 - C P : K[X][Y]).map C - C (Y ^ 2 - C P : K[X][Y])) /ₘ
      (Polynomial.X - C (Y : K[X][Y])) = Polynomial.X + C (Y : K[X][Y]) := by
    have hmul : (Y ^ 2 - C P : K[X][Y]).map C - C (Y ^ 2 - C P : K[X][Y]) =
        (Polynomial.X - C (Y : K[X][Y])) * (Polynomial.X + C (Y : K[X][Y])) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, C_sub, C_pow]
      ring
    rw [hmul, mul_divByMonic_cancel_left _ (monic_X_sub_C (Y : K[X][Y]))]
  have hbY : (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A))) (Y : K[X][Y]) =
      (Y : A[X][Y]) := Polynomial.map_X _
  rw [hdiv, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hbY]
  change Polynomial.resultant (Polynomial.X + C (Y : A[X][Y])) ((C u * Y + C Q : A[X][Y]).map C)
    (Polynomial.X + C (Y : A[X][Y])).natDegree ((C u * Y + C Q : A[X][Y]).map C).natDegree = _
  rw [natDegree_X_add_C, Polynomial.resultant_X_add_C_left _ _ (Y : A[X][Y]) le_rfl]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_add, eval_mul, eval_C, eval_X]; ring

private theorem charZero_of_algebra_rat {L : Type*} [Field L] [Algebra ℚ L] : CharZero L :=
  ⟨fun a b h ↦ Nat.cast_injective (R := ℚ)
    ((RingHom.injective (algebraMap ℚ L)).eq_iff.mp (by simpa using h))⟩

private theorem derivation_map_ofNat {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (D : Derivation K L L) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : L) = 0 := by
  change D (n : L) = 0; rw [← map_natCast (algebraMap K L), D.map_algebraMap]

private theorem exists_derivation_mvPolynomial {n : ℕ} {L : Type*} [Field L]
    [Algebra ℚ L] [Algebra (MvPolynomial (Fin n) ℚ) L]
    [IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) L]
    [FaithfulSMul (MvPolynomial (Fin n) ℚ) L] (u : Fin n → L) :
    ∃ D : Derivation ℚ L L,
      ∀ i : Fin n, D (algebraMap (MvPolynomial (Fin n) ℚ) L (MvPolynomial.X i)) = u i := by
  classical
  have : CharZero L := charZero_of_algebra_rat
  let A := MvPolynomial (Fin n) ℚ; let v : Fin n → L := fun i ↦ algebraMap A L (MvPolynomial.X i)
  have haeval_eq : MvPolynomial.aeval v = IsScalarTower.toAlgHom ℚ A L :=
    MvPolynomial.algHom_ext fun i ↦ by simp [v]; rfl
  have hv_ind : AlgebraicIndependent ℚ v := by
    rw [AlgebraicIndependent, haeval_eq]; exact FaithfulSMul.algebraMap_injective A L
  have hv_inj : Function.Injective v := fun i j hij ↦
    MvPolynomial.X_injective (FaithfulSMul.algebraMap_injective A L hij)
  let e : Fin n ≃ Set.range v := Equiv.ofInjective v hv_inj
  have hind_set : AlgebraicIndepOn ℚ id (Set.range v) := by
    change AlgebraicIndependent ℚ ((↑) : Set.range v → L)
    rw [show ((↑) : Set.range v → L) = v ∘ e.symm from
      funext fun x ↦ (Equiv.apply_ofInjective_symm hv_inj x).symm]
    exact hv_ind.comp e.symm e.symm.injective
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_superset hind_set
  let u' : t → L := fun x ↦ if hx : (x : L) ∈ Set.range v then u (e.symm ⟨x.1, hx⟩) else 0
  exact ⟨PaperLib.IsTranscendenceBasis.extendDerivation ht 0 u', fun i ↦ by
    simpa [u', e] using
      PaperLib.IsTranscendenceBasis.extendDerivation_mem ht (R := ℚ) (0 : Derivation ℚ ℚ L) u'
      ⟨v i, hsub ⟨i, rfl⟩⟩⟩
end QuadraticHelpers

/-! ### Section 3: Rowe's Examples 3.1 and 3.2 -/
section RoweExamples

/-- Quartic curve polynomial $\chi(x, y) = y^2 - (1 + x^4)$. -/
def roweChi (K : Type*) [Field K] : K[X][Y] := Y ^ 2 - C (1 + X ^ 4)
/-- Explicit formula for `roweChi`. -/
theorem roweChi_def (K : Type*) [Field K] : roweChi K = Y ^ 2 - C (1 + X ^ 4) := (rfl)
/-- Quadratic auxiliary family $\theta(x, y, a_1, a_2) = y - (1 + a_1 x + a_2 x^2)$. -/
def roweTheta {R : Type*} [CommRing R] (a₁ a₂ : R) : R[X][Y] := Y - C (1 + C a₁ * X + C a₂ * X ^ 2)
/-- Explicit formula for `roweTheta`. -/
theorem roweTheta_def {R : Type*} [CommRing R] (a₁ a₂ : R) :
    roweTheta a₁ a₂ = Y - C (1 + C a₁ * X + C a₂ * X ^ 2) := (rfl)
/-- Fixed algebraic resultant factor $F_0(x) = x$ for `roweChi` and `roweTheta`. -/
def roweF0 (K : Type*) [Field K] : K[X] := X
/-- Explicit formula for `roweF0`. -/
theorem roweF0_def (K : Type*) [Field K] : roweF0 K = X := (rfl)
/-- Moving transcendental resultant factor
$F(x, a_1, a_2) = (a_2^2 - 1) x^3 + 2 a_1 a_2 x^2 + (a_1^2 + 2 a_2) x + 2 a_1$. -/
def roweF {R : Type*} [CommRing R] (a₁ a₂ : R) : R[X] :=
  C (a₂ ^ 2 - 1) * X ^ 3 + C (2 * a₁ * a₂) * X ^ 2 + C (a₁ ^ 2 + 2 * a₂) * X + C (2 * a₁)
/-- Explicit formula for `roweF`. -/
theorem roweF_def {R : Type*} [CommRing R] (a₁ a₂ : R) :
    roweF a₁ a₂ = C (a₂ ^ 2 - 1) * X ^ 3 + C (2 * a₁ * a₂) * X ^ 2 +
      C (a₁ ^ 2 + 2 * a₂) * X + C (2 * a₁) := (rfl)

/-- Over $A = \mathbb{Q}[a_1, a_2]$ (`MvPolynomial (Fin 2) ℚ`), the resultant of `roweChi ℚ` and
`roweTheta a₁ a₂` equals $(1 + a_1 x + a_2 x^2)^2 - (1 + x^4) = F_0(x) F(x, a_1, a_2)$, every root
of $F_0$ is algebraic over $\mathbb{Q}$, $F(x, a_1, a_2)$ has roots in any algebraically closed
extension $L$ containing $A$, and every root of $F(x, a_1, a_2)$ in $L$ is transcendental over
$\mathbb{Q}$. -/
theorem rowe_example_3_1 {L : Type*} [Field L] [IsAlgClosed L] [Algebra ℚ L]
    [Algebra (MvPolynomial (Fin 2) ℚ) L] [IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) L]
    [FaithfulSMul (MvPolynomial (Fin 2) ℚ) L] :
    let a₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let a₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    abelResultant (roweChi ℚ) (roweTheta a₁ a₂) =
        (1 + C a₁ * X + C a₂ * X ^ 2) ^ 2 - (1 + X ^ 4) ∧
      abelResultant (roweChi ℚ) (roweTheta a₁ a₂) =
        (roweF0 ℚ).map (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) * roweF a₁ a₂ ∧
      (∀ x₀ : L, Polynomial.aeval x₀ (roweF0 ℚ) = 0 → IsAlgebraic ℚ x₀) ∧
      (∃ x₀ : L, Polynomial.aeval x₀ (roweF a₁ a₂) = 0) ∧
      (∀ x₀ : L, Polynomial.aeval x₀ (roweF a₁ a₂) = 0 → Transcendental ℚ x₀) := by
  intro a₁ a₂; let A := MvPolynomial (Fin 2) ℚ
  have hθ_rw : (Y - C (1 + C a₁ * X + C a₂ * X ^ 2) : A[X][Y]) =
      C 1 * Y + C (-(1 + C a₁ * X + C a₂ * X ^ 2)) := by rw [C_1, C_neg]; ring
  have hres : abelResultant (roweChi ℚ) (roweTheta a₁ a₂) =
      (1 + C a₁ * X + C a₂ * X ^ 2) ^ 2 - (1 + X ^ 4) := by
    rw [abelResultant_def, roweChi_def, roweTheta_def, bivarMap_sub, bivarMap_pow, bivarMap_Y,
      bivarMap_C, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      hθ_rw, resultant_X_sq_sub_C]; ring
  have hfac : abelResultant (roweChi ℚ) (roweTheta a₁ a₂) =
      (roweF0 ℚ).map (algebraMap ℚ A) * roweF a₁ a₂ := by
    rw [hres, roweF0_def, roweF_def, Polynomial.map_X]
    simp only [C_sub, C_add, C_mul, C_pow, C_1, C_ofNat]; ring
  let FL : L[X] := (roweF a₁ a₂).map (algebraMap A L)
  have hc3_ne : algebraMap A L (a₂ ^ 2 - 1) ≠ 0 := fun h0 ↦ by
    have ha2 : a₂ ^ 2 - 1 = 0 := FaithfulSMul.algebraMap_injective A L (by simpa using h0)
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) ha2; norm_num [a₂] at hev
  have hex_root : ∃ x₀ : L, Polynomial.aeval x₀ (roweF a₁ a₂) = 0 := by
    have hdeg3 : FL.natDegree = 3 := by
      dsimp only [FL]; rw [roweF_def]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]; compute_degree!; simpa using hc3_ne
    have hFL_ne : FL ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg3; omega
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root FL
      (by rw [degree_eq_natDegree hFL_ne, hdeg3]; decide)
    exact ⟨x₀, by rwa [← Polynomial.eval_map_algebraMap]⟩
  refine ⟨hres, hfac, fun x₀ hx₀ ↦ ⟨roweF0 ℚ, X_ne_zero, hx₀⟩, hex_root, fun x₀ hx₀ halg ↦ ?_⟩
  have : CharZero L := charZero_of_algebra_rat
  have hx0_ne : x₀ ≠ 0 := by
    rintro rfl; rw [roweF_def] at hx₀
    simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, zero_pow (by omega : 3 ≠ 0),
      zero_pow (by omega : 2 ≠ 0), mul_zero, zero_add] at hx₀
    have ha1 : 2 * a₁ = 0 := FaithfulSMul.algebraMap_injective A L (by simpa using hx₀)
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) ha1; norm_num [a₁] at hev
  have hrel : (1 + algebraMap A L a₁ * x₀ + algebraMap A L a₂ * x₀ ^ 2) ^ 2 - (1 + x₀ ^ 4) = 0 := by
    simpa [roweF0_def, Polynomial.aeval_map_algebraMap, hx₀] using
      congrArg (Polynomial.aeval x₀) (hres.symm.trans hfac)
  obtain ⟨D, hD⟩ := exists_derivation_mvPolynomial (L := L) ![1, 0]
  have hDa1 : D (algebraMap A L a₁) = 1 := by simpa [a₁] using hD 0
  have hDa2 : D (algebraMap A L a₂) = 0 := by simpa [a₂] using hD 1
  have hDx0 : D x₀ = 0 := derivation_eq_zero_of_isAlgebraic D halg
  have hd1 := congrArg D hrel
  simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow,
    Derivation.map_one_eq_zero, map_zero, hDa1, hDa2, hDx0] at hd1
  have hd2 := congrArg D (show 2 * (1 + algebraMap A L a₁ * x₀ + algebraMap A L a₂ * x₀ ^ 2) *
      x₀ = 0 by linear_combination hd1)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, Derivation.leibniz_pow,
    Derivation.map_one_eq_zero, derivation_map_ofNat, map_zero, hDa1, hDa2, hDx0] at hd2
  exact hx0_ne ((pow_eq_zero_iff (by omega : 2 ≠ 0)).mp
    ((mul_eq_zero.mp (by linear_combination hd2 : 2 * x₀ ^ 2 = 0)).resolve_left two_ne_zero))

/-- If $s \in K$ satisfies $s^2 = 2$, then $(1, s)$ lies on $\chi(x, y) = 0$; $(1, s)$ also lies
on $\theta(x, y, a_1, a_2) = 0$ if and only if $a_1 + a_2 = s - 1$; and under this linear relation
the resultant acquires the extra algebraic factor $x - 1$, factoring as
$x(x - 1)\big((a_2^2 - 1) x^2 + (2 a_1 a_2 + a_2^2 - 1) x - 2 a_1\big)$. -/
theorem rowe_example_3_2 {K A : Type*} [Field K] [CommRing A] [Algebra K A] {s : K}
    (hs : s ^ 2 = 2) (a₁ a₂ : A) :
    (roweChi K).aevalAeval (1 : A) (algebraMap K A s) = 0 ∧
      ((roweTheta a₁ a₂).aevalAeval (1 : A) (algebraMap K A s) = 0 ↔
        a₁ + a₂ = algebraMap K A s - 1) ∧
      (a₁ + a₂ = algebraMap K A s - 1 →
        abelResultant (roweChi K) (roweTheta a₁ a₂) =
          (X * (X - 1) : K[X]).map (algebraMap K A) *
            (C (a₂ ^ 2 - 1) * X ^ 2 + C (2 * a₁ * a₂ + a₂ ^ 2 - 1) * X - C (2 * a₁))) := by
  have hsA : (algebraMap K A s) ^ 2 = 2 := by rw [← map_pow, hs, map_ofNat]
  refine ⟨by rw [← eval_bivarEvalX, roweChi_def]; simp [hsA]; ring, ?_, fun hrel ↦ ?_⟩
  · rw [← eval_bivarEvalX, roweTheta_def, map_sub, bivarEvalX_Y, bivarEvalX_C, eval_sub, eval_X,
      eval_C, show Polynomial.aeval (1 : A) (1 + C a₁ * X + C a₂ * X ^ 2) = 1 + a₁ + a₂ by
        simp [add_assoc]]
    constructor <;> intro h <;> linear_combination -h
  · have hθ_rw : (Y - C (1 + C a₁ * X + C a₂ * X ^ 2) : A[X][Y]) =
        C 1 * Y + C (-(1 + C a₁ * X + C a₂ * X ^ 2)) := by rw [C_1, C_neg]; ring
    rw [abelResultant_def, roweChi_def, roweTheta_def, bivarMap_sub, bivarMap_pow, bivarMap_Y,
      bivarMap_C, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      hθ_rw, resultant_X_sq_sub_C, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one]
    have hsq : (C a₁ + C a₂ + 1 : A[X]) ^ 2 = 2 := by
      simpa [C_pow, C_add, C_1, C_ofNat] using congrArg (C : A →+* A[X])
        (show (a₁ + a₂ + 1) ^ 2 = 2 by
          rw [show a₁ + a₂ + 1 = algebraMap K A s by linear_combination hrel, hsA])
    simp only [C_sub, C_add, C_mul, C_pow, C_1, C_ofNat]; linear_combination hsq * X ^ 2

end RoweExamples

/-! ### Section 4: Elliptic Examples 3.10 and 3.11 -/

section EllipticExamples

/-- Elliptic curve polynomial $\chi(x, y) = y^2 - (x^3 + 1)$. -/
def ellipticExChi (K : Type*) [Field K] : K[X][Y] := Y ^ 2 - C (X ^ 3 + 1)
/-- Explicit formula for `ellipticExChi`. -/
theorem ellipticExChi_def (K : Type*) [Field K] : ellipticExChi K = Y ^ 2 - C (X ^ 3 + 1) := (rfl)

/-- Auxiliary curve $\theta(x, y, a, b, c) = c y + (x^2 + a x + b)$. -/
def ellipticExTheta {R : Type*} [CommRing R] (a b c : R) : R[X][Y] :=
  C (C c) * Y + C (X ^ 2 + C a * X + C b)
/-- Explicit formula for `ellipticExTheta`. -/
theorem ellipticExTheta_def {R : Type*} [CommRing R] (a b c : R) :
    ellipticExTheta a b c = C (C c) * Y + C (X ^ 2 + C a * X + C b) := (rfl)

/-- Elimination resultant $r(x) = (x^2 + a x + b)^2 - c^2 (x^3 + 1)$. -/
def ellipticExResultant {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  (X ^ 2 + C a * X + C b) ^ 2 - C (c ^ 2) * (X ^ 3 + 1)
/-- Explicit formula for `ellipticExResultant`. -/
theorem ellipticExResultant_def {R : Type*} [CommRing R] (a b c : R) :
    ellipticExResultant a b c = (X ^ 2 + C a * X + C b) ^ 2 - C (c ^ 2) * (X ^ 3 + 1) := (rfl)

/-- Elimination resultant identity
$\mathrm{Res}_Y(\chi, \theta) = (x^2 + a x + b)^2 - c^2(x^3 + 1)$. -/
theorem ellipticEx_abelResultant {K A : Type*} [Field K] [CommRing A] [Algebra K A] (a b c : A) :
    abelResultant (ellipticExChi K) (ellipticExTheta a b c) = ellipticExResultant a b c := by
  rw [abelResultant_def, ellipticExChi_def, ellipticExTheta_def, ellipticExResultant_def,
    bivarMap_sub, bivarMap_pow, bivarMap_Y, bivarMap_C, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, resultant_X_sq_sub_C, C_pow]

/-- Explicit calculation of $\Omega_D = 2 \theta(x, -\tilde{y}) \delta_D\theta(x, \tilde{y}) \bmod
(y^2 - x^3 - 1)$. -/
theorem ellipticEx_abelOmegaPoly {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A) :
    let aL := algebraMap A L a; let bL := algebraMap A L b; let cL := algebraMap A L c
    abelOmegaPoly D (ellipticExChi K) (ellipticExTheta a b c) 2 =
      C (2 * (-C cL * C (D aL) * X - C cL * C (D bL) +
          (X ^ 2 + C aL * X + C bL) * C (D cL))) * Y +
        C (2 * (X ^ 2 + C aL * X + C bL) * (C (D aL) * X + C (D bL)) -
          2 * C cL * C (D cL) * (X ^ 3 + 1)) := by
  intro aL bL cL; nontriviality L
  rw [abelOmegaPoly_def, ellipticExChi_def, ellipticExTheta_def, cofactorPoly_Y_sq_sub_C]
  have hδ : deltaBivariate D (C (C c) * Y + C (X ^ 2 + C a * X + C b) : A[X][Y]) =
      C (C (D cL)) * Y + C (C (D aL) * X + C (D bL)) := by
    rw [C_mul_X_eq_monomial, deltaBivariate_add, deltaBivariate_monomial, deltaBivariate_C]
    have hp1 :
        PaperLib.Derivation.mapCoeffsPoly D ((C c : A[X]).map (algebraMap A L)) = C (D cL) := by
      rw [Polynomial.map_C, ← monomial_zero_left, PaperLib.Derivation.mapCoeffsPoly_monomial,
        monomial_zero_left]
    have hp2 : PaperLib.Derivation.mapCoeffsPoly D
        ((X ^ 2 + C a * X + C b : A[X]).map (algebraMap A L)) =
        C (D aL) * X + C (D bL) := by
      have hm2 : (X ^ 2 : L[X]) = monomial 2 1 := by rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
      have hm0 : (C (algebraMap A L b) : L[X]) = monomial 0 (algebraMap A L b) := by
        rw [monomial_zero_left]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C]
      rw [hm2, C_mul_X_eq_monomial, hm0, map_add, map_add,
        PaperLib.Derivation.mapCoeffsPoly_monomial, PaperLib.Derivation.mapCoeffsPoly_monomial,
        PaperLib.Derivation.mapCoeffsPoly_monomial, Derivation.map_one_eq_zero,
        monomial_zero_right, zero_add, ← C_mul_X_eq_monomial, monomial_zero_left]
    rw [hp1, hp2, ← C_mul_X_eq_monomial]
  have hbχ : bivarMap L (Y ^ 2 - C (X ^ 3 + 1) : K[X][Y]) = Y ^ 2 - C (X ^ 3 + 1 : L[X]) := by simp
  have hb2 : bivarMap L (2 : K[X][Y]) = 2 := by rw [bivarMap_def, Polynomial.map_ofNat]
  have hbCof : bivarMap L (C (X ^ 2 + C a * X + C b) - C (C c) * Y : A[X][Y]) =
      C (X ^ 2 + C aL * X + C bL) - C (C cL) * Y := by simp [aL, bL, cL]
  rw [hδ, hbχ, hb2, hbCof]
  let B : L[X][Y] := Y ^ 2 - C (X ^ 3 + 1)
  let R₁ := 2 * (-C cL * C (D aL) * X - C cL * C (D bL) + (X ^ 2 + C aL * X + C bL) * C (D cL))
  let R₀ := 2 * (X ^ 2 + C aL * X + C bL) * (C (D aL) * X + C (D bL)) -
    2 * C cL * C (D cL) * (X ^ 3 + 1)
  have hB_mon : B.Monic := monic_X_sq_sub_C _
  refine (div_modByMonic_unique (C (-2 * C cL * C (D cL))) (C R₁ * Y + C R₀) hB_mon ⟨?_, ?_⟩).2
  · dsimp only [B, R₁, R₀]; simp only [C_sub, C_add, C_mul, C_neg, C_ofNat]; ring
  · rw [degree_eq_natDegree hB_mon.ne_zero, show B.natDegree = 2 from natDegree_X_sq_sub_C _]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_le R₁).trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))

/-- Explicit formula for Abel's numerator
$R_D(x) = 2\big(-c x\,D a - c\,D b + (x^2 + a x + b)\,D c\big)$. -/
theorem ellipticEx_abelPolyR {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A) :
    let aL := algebraMap A L a; let bL := algebraMap A L b; let cL := algebraMap A L c
    abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2 =
      2 * (-C cL * C (D aL) * X - C cL * C (D bL) + (X ^ 2 + C aL * X + C bL) * C (D cL)) := by
  intro aL bL cL
  have hdeg : (ellipticExChi K).natDegree = 2 := ellipticExChi_def K ▸ natDegree_X_sq_sub_C _
  rw [abelPolyR_def, hdeg, show 2 - 1 = 1 from rfl, ellipticEx_abelOmegaPoly, coeff_add,
    coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]

private theorem ellipticExResultant_map_eq {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (a b c : A) :
    (ellipticExResultant a b c).map (algebraMap A L) =
      X ^ 4 + C (2 * algebraMap A L a - algebraMap A L c ^ 2) * X ^ 3 +
        C (algebraMap A L a ^ 2 + 2 * algebraMap A L b) * X ^ 2 +
        C (2 * algebraMap A L a * algebraMap A L b) * X +
        C (algebraMap A L b ^ 2 - algebraMap A L c ^ 2) := by
  rw [ellipticExResultant_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, C_sub, C_add, C_mul, C_pow, C_ofNat]
  ring

private theorem ellipticExResultant_monic_and_natDegree {A L : Type*} [CommRing A] [CommRing L]
    [Nontrivial L] [Algebra A L] (a b c : A) :
    ((ellipticExResultant a b c).map (algebraMap A L)).Monic ∧
      ((ellipticExResultant a b c).map (algebraMap A L)).natDegree = 4 := by
  have hd : ((ellipticExResultant a b c).map (algebraMap A L)).natDegree = 4 := by
    rw [ellipticExResultant_map_eq]; compute_degree!
  refine ⟨?_, hd⟩; rw [Monic.def, leadingCoeff, hd, ellipticExResultant_map_eq]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num

private theorem abelPolyR_ellipticEx_expand {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A) :
    abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2 =
      C (2 * D (algebraMap A L c)) * X ^ 2 +
        C (2 * (algebraMap A L a * D (algebraMap A L c) -
          algebraMap A L c * D (algebraMap A L a))) * X +
        C (2 * (algebraMap A L b * D (algebraMap A L c) -
          algebraMap A L c * D (algebraMap A L b))) := by
  rw [ellipticEx_abelPolyR]; simp only [C_mul, C_sub, C_ofNat]; ring

private theorem degree_add_two_le_of_ellipticEx {K A L : Type*} [Field K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A) {Q : L[X]}
    (hQ : Q ≠ 0) (hQd : 4 ≤ Q.natDegree) :
    (abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2).degree + 2 ≤ Q.degree := by
  have hR : (abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2).degree ≤ 2 := by
    rw [abelPolyR_ellipticEx_expand]
    refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
    exact (degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le 2 _)
      ((degree_C_mul_X_le _).trans (by decide)))
  rw [degree_eq_natDegree hQ]
  rcases eq_or_ne (abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2) 0 with h0 | h0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hR ⊢
    have hR2 : (abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2).natDegree ≤ 2 :=
      by exact_mod_cast hR
    exact_mod_cast (by omega :
      (abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2).natDegree + 2 ≤ Q.natDegree)

private theorem aevalAeval_ellipticEx {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K L] [Algebra A L] (a b c : A) (x₀ y₀ : L) :
    (ellipticExChi K).aevalAeval x₀ y₀ = y₀ ^ 2 - (x₀ ^ 3 + 1) ∧
      (ellipticExTheta a b c).aevalAeval x₀ y₀ =
        algebraMap A L c * y₀ + (x₀ ^ 2 + algebraMap A L a * x₀ + algebraMap A L b) ∧
      (ellipticExChi K).derivative.aevalAeval x₀ y₀ = 2 * y₀ ∧
      (2 : K[X][Y]).aevalAeval x₀ y₀ = 2 := by
  refine ⟨?_, ?_, ?_, by rw [← eval_bivarEvalX, map_ofNat, eval_ofNat]⟩
  · rw [← eval_bivarEvalX, ellipticExChi_def, map_sub, map_pow, bivarEvalX_Y, bivarEvalX_C,
      eval_sub, eval_pow, eval_X, eval_C]; simp
  · rw [← eval_bivarEvalX, ellipticExTheta_def, map_add, map_mul, bivarEvalX_C, bivarEvalX_Y,
      bivarEvalX_C, eval_add, eval_mul, eval_C, eval_X, eval_C]; simp
  · rw [← eval_bivarEvalX, bivarEvalX_derivative, ellipticExChi_def, map_sub, map_pow,
      bivarEvalX_Y, bivarEvalX_C, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- For $f(x, y) = 1 / (x y) = 2 / (x \cdot 2y)$ (`f₁ = 2`, `f₂ = X`, `F₀ = 1`) and
$b^2 - c^2 \neq 0$, the finite residue at $0$ is $(-2 c\,D b + 2 b\,D c) / (b^2 - c^2)$, the $\Pi$
term at $\infty$ vanishes, and the differential equals the logarithmic derivative
$\frac{D(b + c)}{b + c} - \frac{D(b - c)}{b - c} =
\frac{D((b + c) / (b - c))}{(b + c) / (b - c)}$. -/
theorem example_3_10_residues_and_exactness {K A L : Type*} [Field K] [CommRing A] [Field L]
    [CharZero L] [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A)
    (hbc : algebraMap A L b ^ 2 - algebraMap A L c ^ 2 ≠ 0) :
    let bL := algebraMap A L b; let cL := algebraMap A L c
    let S := abelRatFuncS D (ellipticExChi K) (ellipticExTheta a b c) 2 X 1
      (ellipticExResultant a b c)
    ratFuncResAt 0 S = (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2) ∧ ratFuncPi S = 0 ∧
      (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2) =
        D (bL + cL) / (bL + cL) - D (bL - cL) / (bL - cL) ∧
      (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2) =
        D ((bL + cL) / (bL - cL)) / ((bL + cL) / (bL - cL)) := by
  intro bL cL S; let FL := (ellipticExResultant a b c).map (algebraMap A L)
  have hFL_ev0 : FL.eval 0 = bL ^ 2 - cL ^ 2 := by
    dsimp only [FL]; rw [ellipticExResultant_map_eq]; simp [bL, cL]
  have hF0 : Polynomial.aeval (0 : L) (ellipticExResultant a b c) ≠ 0 := by
    rw [← Polynomial.eval_map_algebraMap]; exact hFL_ev0 ▸ hbc
  have hfac0 : (X * 1 : K[X]).map (algebraMap K L) = (X - C (0 : L)) ^ 1 * 1 := by simp
  have hres_iter := (ratFuncResAt_abelRatFuncS_eq_iteratedDeriv D (ellipticExChi K)
    (ellipticExTheta a b c) 2 (le_rfl : 1 ≤ 1) hfac0 (by simp : (1 : L[X]).eval 0 ≠ 0) hF0).2
  have hres0 : ratFuncResAt 0 S = (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2) := by
    dsimp only [S]
    rw [hres_iter, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Function.iterate_zero_apply, mul_pow_abelRatFuncS_eq_div D _ _ _ hfac0, one_mul,
      ratFuncEvalAt_div _ (hFL_ev0 ▸ hbc), hFL_ev0, ellipticEx_abelPolyR]; simp [bL, cL]; ring
  have hpi0 : ratFuncPi S = 0 := by
    dsimp only [S]; rw [abelRatFuncS_def, Polynomial.map_X, Polynomial.map_one, mul_one]
    obtain ⟨hFL_mon, hFL_deg⟩ := ellipticExResultant_monic_and_natDegree (L := L) a b c
    exact ratFuncPi_div_eq_zero (degree_add_two_le_of_ellipticEx D a b c
      (mul_ne_zero X_ne_zero hFL_mon.ne_zero)
      (by rw [natDegree_mul X_ne_zero hFL_mon.ne_zero, natDegree_X, hFL_deg]; omega))
  have hbc_prod : (bL + cL) * (bL - cL) ≠ 0 := by
    rwa [show (bL + cL) * (bL - cL) = bL ^ 2 - cL ^ 2 by ring]
  have hbp : bL + cL ≠ 0 := left_ne_zero_of_mul hbc_prod
  have hbm : bL - cL ≠ 0 := right_ne_zero_of_mul hbc_prod
  refine ⟨hres0, hpi0, ?_, ?_⟩
  · rw [map_add, map_sub, div_sub_div _ _ hbp hbm, div_eq_div_iff hbc (mul_ne_zero hbp hbm)]; ring
  · rw [D.leibniz_div, map_add, map_sub]; simp only [smul_eq_mul, inv_pow, inv_mul_eq_div]
    rw [div_div_div_eq, div_eq_div_iff hbc (mul_ne_zero (pow_ne_zero 2 hbm) hbp)]; ring

/-- For $f(x, y) = 1 / (x^2 y) = 2 / (x^2 \cdot 2y)$ (`f₁ = 2`, `f₂ = X ^ 2`, `F₀ = 1`) and
$b^2 - c^2 \neq 0$, the $\Pi$ term at $\infty$ vanishes, the double-pole residue at $0$ equals
$\frac{-2 c(b^2 - c^2)\,D a + 4 a b c\,D b - 2 a(b^2 + c^2)\,D c}{(b^2 - c^2)^2}$, and this
differential equals the exact rational differential $D\!\left(-\frac{2 a c}{b^2 - c^2}\right)$. -/
theorem example_3_11_residues_and_exactness {K A L : Type*} [Field K] [CommRing A] [Field L]
    [CharZero L] [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (a b c : A)
    (hbc : algebraMap A L b ^ 2 - algebraMap A L c ^ 2 ≠ 0) :
    let aL := algebraMap A L a; let bL := algebraMap A L b; let cL := algebraMap A L c
    let S := abelRatFuncS D (ellipticExChi K) (ellipticExTheta a b c) 2 (X ^ 2) 1
      (ellipticExResultant a b c)
    ratFuncPi S = 0 ∧
      ratFuncResAt 0 S = (-2 * cL * (bL ^ 2 - cL ^ 2) * D aL + 4 * aL * bL * cL * D bL -
        2 * aL * (bL ^ 2 + cL ^ 2) * D cL) / (bL ^ 2 - cL ^ 2) ^ 2 ∧
      D (-(2 * aL * cL) / (bL ^ 2 - cL ^ 2)) = ratFuncResAt 0 S := by
  intro aL bL cL S; let FL := (ellipticExResultant a b c).map (algebraMap A L)
  have hFL_ev0 : FL.eval 0 = bL ^ 2 - cL ^ 2 := by
    dsimp only [FL]; rw [ellipticExResultant_map_eq]; simp [bL, cL]
  have hFL_der0 : FL.derivative.eval 0 = 2 * aL * bL := by
    dsimp only [FL]; rw [ellipticExResultant_map_eq]
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    dsimp only [aL, bL]; norm_num
  have hF0 : Polynomial.aeval (0 : L) (ellipticExResultant a b c) ≠ 0 := by
    rw [← Polynomial.eval_map_algebraMap]; exact hFL_ev0 ▸ hbc
  have hpi0 : ratFuncPi S = 0 := by
    dsimp only [S]; rw [abelRatFuncS_def, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      mul_one]
    obtain ⟨hFL_mon, hFL_deg⟩ := ellipticExResultant_monic_and_natDegree (L := L) a b c
    have hX2_ne : (X ^ 2 : L[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
    exact ratFuncPi_div_eq_zero (degree_add_two_le_of_ellipticEx D a b c
      (mul_ne_zero hX2_ne hFL_mon.ne_zero)
      (by rw [natDegree_mul hX2_ne hFL_mon.ne_zero, natDegree_X_pow, hFL_deg]; omega))
  have hfac0 : (X ^ 2 * 1 : K[X]).map (algebraMap K L) = (X - C (0 : L)) ^ 2 * 1 := by simp
  have hres_iter := (ratFuncResAt_abelRatFuncS_eq_iteratedDeriv D (ellipticExChi K)
    (ellipticExTheta a b c) 2 (by omega : 1 ≤ 2) hfac0 (by simp : (1 : L[X]).eval 0 ≠ 0) hF0).2
  let R := abelPolyR D (ellipticExChi K) (ellipticExTheta a b c) 2
  have hR_ev0 : R.eval 0 = 2 * (-cL * D bL + bL * D cL) := by
    dsimp only [R]; rw [ellipticEx_abelPolyR]; simp [bL, cL]
  have hR_der0 : R.derivative.eval 0 = 2 * (-cL * D aL + aL * D cL) := by
    dsimp only [R]; rw [abelPolyR_ellipticEx_expand]; simp [aL, cL]; ring
  have hres0 : ratFuncResAt 0 S = (-2 * cL * (bL ^ 2 - cL ^ 2) * D aL + 4 * aL * bL * cL * D bL -
      2 * aL * (bL ^ 2 + cL ^ 2) * D cL) / (bL ^ 2 - cL ^ 2) ^ 2 := by
    dsimp only [S]
    rw [hres_iter, show 2 - 1 = 1 from rfl, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Function.iterate_one, mul_pow_abelRatFuncS_eq_div D _ _ _ hfac0, one_mul, ratFuncDeriv_div,
      ratFuncDeriv_algebraMap_polynomial, ratFuncDeriv_algebraMap_polynomial, ← map_mul,
      ← map_mul, ← map_sub, ← map_pow,
      ratFuncEvalAt_div _ (by rw [eval_pow, hFL_ev0]; exact pow_ne_zero 2 hbc)]
    simp only [eval_sub, eval_mul, eval_pow]
    change (R.derivative.eval 0 * FL.eval 0 - R.eval 0 * FL.derivative.eval 0) / FL.eval 0 ^ 2 = _
    rw [hR_der0, hFL_ev0, hR_ev0, hFL_der0]; ring
  refine ⟨hpi0, hres0, ?_⟩
  rw [hres0, D.leibniz_div, map_neg, Derivation.leibniz, Derivation.leibniz, map_sub,
    Derivation.leibniz_pow, Derivation.leibniz_pow, derivation_map_ofNat]
  simp only [smul_eq_mul, nsmul_eq_mul, inv_pow, inv_mul_eq_div]
  rw [div_eq_div_iff (pow_ne_zero 2 hbc) (pow_ne_zero 2 hbc)]; ring

private theorem ellipticExChi_discr_ne_zero : (ellipticExChi ℚ).discr ≠ 0 := fun hd0 ↦ by
  have hχ_mon : (ellipticExChi ℚ).Monic := ellipticExChi_def ℚ ▸ monic_X_sq_sub_C _
  have hχ_ge1 : 1 ≤ (ellipticExChi ℚ).natDegree := by
    rw [ellipticExChi_def, natDegree_X_sq_sub_C]; omega
  have hev0 := aeval_discr_of_monic hχ_mon hχ_ge1 (0 : ℚ)
  rw [hd0, map_zero, show bivarEvalX (0 : ℚ) (ellipticExChi ℚ) = X ^ 2 - 1 by
    rw [ellipticExChi_def]; simp] at hev0
  let p : ℚ[X] := X ^ 2 - 1
  have hp_mon : p.Monic := by simpa [p] using monic_X_sq_sub_C (1 : ℚ)
  have hp_deg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp <| by
    have hd : p.natDegree = 2 := by simpa [p] using natDegree_X_sq_sub_C (1 : ℚ)
    omega
  have hcop0 : IsCoprime p p.derivative := ⟨-1, C (2⁻¹ : ℚ) * X, by
    have hc2 : (C (2⁻¹ : ℚ) : ℚ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
    dsimp only [p]; rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      Nat.cast_ofNat, C_ofNat]; linear_combination X ^ 2 * hc2⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le (p := p))
  have hres0 := Polynomial.resultant_deriv hp_deg
  rw [hk, Polynomial.resultant_add_right_deg p p.derivative p.natDegree p.derivative.natDegree k
    le_rfl, show Polynomial.resultant p p.derivative p.natDegree p.derivative.natDegree =
      Polynomial.resultant p p.derivative from rfl,
    ← hev0, mul_zero, coeff_natDegree, hp_mon.leadingCoeff, one_pow, one_mul] at hres0
  exact (Polynomial.resultant_eq_zero_iff.mp hres0).2 hcop0

/-- Unconditional instantiation on $K = \mathbb{Q}$, $A = \mathbb{Q}[a, b, c]$
(`MvPolynomial (Fin 3) ℚ`), and $L = \overline{\mathrm{Frac}(A)}$: all hypotheses of
`abel_formula_dv` hold for $\chi = y^2 - (x^3 + 1)$ and $\theta = x^2 + a x + b + c y$; the
resultant $F = r(x)$ has $4$ distinct roots $X_{\mathrm{set}} \subset L$, all transcendental over
$\mathbb{Q}$ and nonzero with nonzero $y(x_0) = -(x_0^2 + a x_0 + b) / c$; and for every
$\mathbb{Q}$-derivation $D$ of $L$, both differential sums $\sum_{x_0} \frac{D x_0}{x_0 y(x_0)}$ and
$\sum_{x_0} \frac{D x_0}{x_0^2 y(x_0)}$ evaluate to their closed rational forms. -/
theorem example_3_10_and_3_11_abel_formula_dv :
    let A := MvPolynomial (Fin 3) ℚ; let L := AlgebraicClosure (FractionRing A)
    let _ : DecidableEq L := Classical.decEq L
    let a : A := MvPolynomial.X 0; let b : A := MvPolynomial.X 1; let c : A := MvPolynomial.X 2
    let aL : L := algebraMap A L a; let bL : L := algebraMap A L b; let cL : L := algebraMap A L c
    let F : A[X] := ellipticExResultant a b c; let FL : L[X] := F.map (algebraMap A L)
    let Xset : Finset L := FL.roots.toFinset
    let y : L → L := fun x₀ ↦ -(x₀ ^ 2 + aL * x₀ + bL) / cL
    (ellipticExChi ℚ).Monic ∧ 1 ≤ (ellipticExChi ℚ).natDegree ∧ (ellipticExChi ℚ).discr ≠ 0 ∧
      (∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental ℚ x₀) ∧
      IsCoprime FL FL.derivative ∧ Xset.card = 4 ∧
      (∀ x₀ ∈ Xset, x₀ ≠ 0 ∧ y x₀ ≠ 0 ∧ (ellipticExChi ℚ).aevalAeval x₀ (y x₀) = 0 ∧
        (ellipticExTheta a b c).aevalAeval x₀ (y x₀) = 0) ∧
      (∀ D : Derivation ℚ L L,
        (∑ x₀ ∈ Xset, (1 / (x₀ * y x₀)) * D x₀ =
            (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2)) ∧
          (∑ x₀ ∈ Xset, (1 / (x₀ ^ 2 * y x₀)) * D x₀ =
              (-2 * cL * (bL ^ 2 - cL ^ 2) * D aL + 4 * aL * bL * cL * D bL -
                  2 * aL * (bL ^ 2 + cL ^ 2) * D cL) / (bL ^ 2 - cL ^ 2) ^ 2) ∧
          (∑ x₀ ∈ Xset, (1 / (x₀ ^ 2 * y x₀)) * D x₀ =
              D (-(2 * aL * cL) / (bL ^ 2 - cL ^ 2)))) := by
  intro A L _ a b c aL bL cL F FL Xset y
  have : CharZero L := charZero_of_algebra_rat
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr <| by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (RingHom.injective (algebraMap (FractionRing A) L)).comp
      (IsFractionRing.injective A (FractionRing A))
  have hχ_mon : (ellipticExChi ℚ).Monic := ellipticExChi_def ℚ ▸ monic_X_sq_sub_C _
  have hχ_ge1 : 1 ≤ (ellipticExChi ℚ).natDegree := by
    rw [ellipticExChi_def, natDegree_X_sq_sub_C]; omega
  have hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental ℚ x₀ := fun x₀ hx₀ halg ↦ by
    obtain ⟨D, hD⟩ := exists_derivation_mvPolynomial (L := L) ![0, 1, 0]
    have hDa : D aL = 0 := by simpa [aL, a] using hD 0
    have hDb : D bL = 1 := by simpa [bL, b] using hD 1
    have hDc : D cL = 0 := by simpa [cL, c] using hD 2
    have hDx : D x₀ = 0 := derivation_eq_zero_of_isAlgebraic D halg
    have hrel : (x₀ ^ 2 + aL * x₀ + bL) ^ 2 - cL ^ 2 * (x₀ ^ 3 + 1) = 0 := by
      dsimp only [F] at hx₀; rw [ellipticExResultant_def] at hx₀; simpa [aL, bL, cL] using hx₀
    have hd1 := congrArg D hrel
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow,
      Derivation.map_one_eq_zero, map_zero, hDa, hDb, hDc, hDx] at hd1
    have hd2 := congrArg D (by linear_combination hd1 : 2 * (x₀ ^ 2 + aL * x₀ + bL) = 0)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, Derivation.leibniz_pow,
      derivation_map_ofNat, map_zero, hDa, hDb, hDx] at hd2
    exact two_ne_zero (by linear_combination hd2 : (2 : L) = 0)
  obtain ⟨hF_monA, _⟩ := ellipticExResultant_monic_and_natDegree (L := A) a b c
  have hF_mon : F.Monic := by simpa [F] using hF_monA
  obtain ⟨hFL_mon, hFL_deg⟩ := ellipticExResultant_monic_and_natDegree (L := L) a b c
  have hcop : IsCoprime FL FL.derivative := by
    let ev : A →+* ℚ := MvPolynomial.eval ![0, 0, 1]; let p : ℚ[X] := X ^ 4 - X ^ 3 - 1
    have ha0 : ev a = 0 := by dsimp only [ev, a]; rw [MvPolynomial.eval_X]; rfl
    have hb0 : ev b = 0 := by dsimp only [ev, b]; rw [MvPolynomial.eval_X]; rfl
    have hc1 : ev c = 1 := by dsimp only [ev, c]; rw [MvPolynomial.eval_X]; rfl
    have hp_eq : F.map ev = p := by
      dsimp only [F, p]; rw [ellipticExResultant_def]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, map_pow, ha0, hb0, hc1]; simp; ring
    have hcop_p : IsCoprime p p.derivative := ⟨C (283⁻¹ : ℚ) * (48 * X ^ 2 - 283),
      C (283⁻¹ : ℚ) * (-12 * X ^ 3 + 3 * X ^ 2 + 73 * X - 16), by
        have hc283 : (C (283⁻¹ : ℚ) : ℚ[X]) * 283 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
        dsimp only [p]; rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X_pow,
          derivative_one, sub_zero, Nat.cast_ofNat, Nat.cast_ofNat, C_ofNat, C_ofNat]
        linear_combination hc283⟩
    have hres_F_ne : Polynomial.resultant F F.derivative ≠ 0 := fun h0 ↦
      (Polynomial.resultant_eq_zero_iff.mp (show Polynomial.resultant p p.derivative = 0 by
        rw [← hp_eq, Polynomial.derivative_map, ← map_resultant_of_monic ev hF_mon F.derivative,
          h0, map_zero])).2 hcop_p
    have hres_FL_ne : Polynomial.resultant FL FL.derivative ≠ 0 := by
      dsimp only [FL]
      rw [Polynomial.derivative_map, ← map_resultant_of_monic (algebraMap A L) hF_mon F.derivative]
      exact fun h0 ↦ hres_F_ne (FaithfulSMul.algebraMap_injective A L (by simpa using h0))
    exact by_contra fun hncop ↦
      hres_FL_ne (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hFL_mon.ne_zero, hncop⟩)
  have hcard : Xset.card = 4 := by
    dsimp only [Xset]; rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hcop),
      (IsAlgClosed.splits FL).natDegree_eq_card_roots.symm, hFL_deg]
  have hcL_ne : cL ≠ 0 := fun h0 ↦ by
    have hc0 : c = 0 := FaithfulSMul.algebraMap_injective A L (by simpa [cL] using h0)
    have hev := congrArg (MvPolynomial.eval ![0, 0, 1]) hc0; norm_num [c] at hev
  have hbc_ne : bL ^ 2 - cL ^ 2 ≠ 0 := fun h0 ↦ by
    have hbc0 : b ^ 2 - c ^ 2 = 0 :=
      FaithfulSMul.algebraMap_injective A L (by simpa [bL, cL] using h0)
    have hev := congrArg (MvPolynomial.eval ![0, 0, 1]) hbc0; norm_num [b, c] at hev
  have hsol_X : ∀ x₀ ∈ Xset, x₀ ≠ 0 ∧ y x₀ ≠ 0 ∧ (ellipticExChi ℚ).aevalAeval x₀ (y x₀) = 0 ∧
      (ellipticExTheta a b c).aevalAeval x₀ (y x₀) = 0 := fun x₀ hx₀ ↦ by
    have hFL0 : FL.eval x₀ = 0 := (mem_roots hFL_mon.ne_zero).mp (Multiset.mem_toFinset.mp hx₀)
    have hxF : Polynomial.aeval x₀ F = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    have htr : Transcendental ℚ x₀ := hF_tr x₀ hxF
    have hx0_ne : x₀ ≠ 0 := by
      simpa using aeval_ne_zero_of_transcendental htr (X_ne_zero : (X : ℚ[X]) ≠ 0)
    have hx3_ne : x₀ ^ 3 + 1 ≠ 0 := by
      rw [show x₀ ^ 3 + 1 = Polynomial.aeval x₀ (X ^ 3 + 1 : ℚ[X]) by simp]
      exact aeval_ne_zero_of_transcendental htr fun h0 ↦ by
        have hc := congrArg (fun q : ℚ[X] ↦ q.coeff 0) h0; simp at hc
    obtain ⟨hχ_ev, hθ_ev, _, _⟩ := aevalAeval_ellipticEx (K := ℚ) a b c x₀ (y x₀)
    have hθ0 : (ellipticExTheta a b c).aevalAeval x₀ (y x₀) = 0 := by
      rw [hθ_ev]; dsimp only [y, aL, bL, cL]; rw [mul_div_cancel₀ _ hcL_ne]; ring
    have hχ0 : (ellipticExChi ℚ).aevalAeval x₀ (y x₀) = 0 := by
      rw [hχ_ev]; dsimp only [F] at hxF; rw [ellipticExResultant_def] at hxF
      dsimp only [y]; rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hcL_ne)]
      linear_combination (by simpa [aL, bL, cL] using hxF :
        (x₀ ^ 2 + aL * x₀ + bL) ^ 2 - cL ^ 2 * (x₀ ^ 3 + 1) = 0)
    exact ⟨hx0_ne, fun hy0 ↦ by rw [hχ_ev, hy0] at hχ0; exact hx3_ne (by linear_combination -hχ0),
      hχ0, hθ0⟩
  have hfact : abelResultant (ellipticExChi ℚ) (ellipticExTheta a b c) =
      (1 : ℚ[X]).map (algebraMap ℚ A) * F := by
    rw [Polynomial.map_one, one_mul, ellipticEx_abelResultant]
  have hinj_I : Set.InjOn (fun x₀ ↦ (x₀, y x₀)) (Xset : Set L) :=
    fun _ _ _ _ h ↦ congrArg Prod.fst h
  have hsol_I : ∀ x₀ ∈ Xset, Transcendental ℚ x₀ ∧ (ellipticExChi ℚ).aevalAeval x₀ (y x₀) = 0 ∧
      (ellipticExTheta a b c).aevalAeval x₀ (y x₀) = 0 := fun x₀ hx₀ ↦ by
    have hFL0 : FL.eval x₀ = 0 := (mem_roots hFL_mon.ne_zero).mp (Multiset.mem_toFinset.mp hx₀)
    exact ⟨hF_tr x₀ (by rwa [← Polynomial.eval_map_algebraMap]), (hsol_X x₀ hx₀).2.2⟩
  have hfull_I : ∀ x₀ y₀ : L, Transcendental ℚ x₀ → (ellipticExChi ℚ).aevalAeval x₀ y₀ = 0 →
      (ellipticExTheta a b c).aevalAeval x₀ y₀ = 0 → ∃ z ∈ Xset, z = x₀ ∧ y z = y₀ :=
    fun x₀ y₀ htr hχ0 hθ0 ↦ by
      have hxF := ((aeval_abelResultant_factorization_iff hχ_mon one_ne_zero hfact hF_tr).2 x₀).mpr
        ⟨htr, y₀, hχ0, hθ0⟩
      have hxX : x₀ ∈ Xset := Multiset.mem_toFinset.mpr ((mem_roots hFL_mon.ne_zero).mpr
        (by rwa [IsRoot.def, Polynomial.eval_map_algebraMap]))
      rw [(aevalAeval_ellipticEx (K := ℚ) a b c x₀ y₀).2.1] at hθ0
      exact ⟨x₀, hxX, rfl, by rw [div_eq_iff hcL_ne]; linear_combination -hθ0⟩
  refine ⟨hχ_mon, hχ_ge1, ellipticExChi_discr_ne_zero, hF_tr, hcop, hcard, hsol_X, fun D ↦ ?_⟩
  have hdv1 := abel_formula_dv D hχ_mon hχ_ge1 ellipticExChi_discr_ne_zero 2
    (X_ne_zero : (X : ℚ[X]) ≠ 0) one_ne_zero hfact hF_tr hcop Xset id y hinj_I hsol_I hfull_I
  obtain ⟨hres1, hpi1, _, _⟩ := example_3_10_residues_and_exactness (K := ℚ) D a b c hbc_ne
  rw [show (((X : ℚ[X]) * 1).map (algebraMap ℚ L)).roots.toFinset = {0} by
    rw [mul_one, Polynomial.map_X, roots_X, Multiset.toFinset_singleton],
    Finset.sum_singleton, hres1, hpi1, sub_zero] at hdv1
  have hsum1 : ∑ x₀ ∈ Xset, (1 / (x₀ * y x₀)) * D x₀ =
      (-2 * cL * D bL + 2 * bL * D cL) / (bL ^ 2 - cL ^ 2) := by
    rw [← hdv1]; refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
    obtain ⟨hx0_ne, hy_ne, _, _⟩ := hsol_X x₀ hx₀
    obtain ⟨_, _, hχd, h2ev⟩ := aevalAeval_ellipticEx (K := ℚ) a b c x₀ (y x₀)
    dsimp only [id]; rw [h2ev, hχd, aeval_X]; field_simp
  have hdv2 := abel_formula_dv D hχ_mon hχ_ge1 ellipticExChi_discr_ne_zero 2
    (pow_ne_zero 2 X_ne_zero : (X ^ 2 : ℚ[X]) ≠ 0)
    one_ne_zero hfact hF_tr hcop Xset id y hinj_I hsol_I hfull_I
  obtain ⟨hpi2, hres2, hexact2⟩ := example_3_11_residues_and_exactness (K := ℚ) D a b c hbc_ne
  rw [show (((X ^ 2 : ℚ[X]) * 1).map (algebraMap ℚ L)).roots.toFinset = {0} by
    rw [mul_one, Polynomial.map_pow, Polynomial.map_X, roots_pow, roots_X]; ext z; simp,
    Finset.sum_singleton, hpi2, sub_zero] at hdv2
  have hsum2 : ∑ x₀ ∈ Xset, (1 / (x₀ ^ 2 * y x₀)) * D x₀ =
      ratFuncResAt 0 (abelRatFuncS D (ellipticExChi ℚ) (ellipticExTheta a b c) 2 (X ^ 2) 1 F) := by
    rw [← hdv2]; refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
    obtain ⟨hx0_ne, hy_ne, _, _⟩ := hsol_X x₀ hx₀
    obtain ⟨_, _, hχd, h2ev⟩ := aevalAeval_ellipticEx (K := ℚ) a b c x₀ (y x₀)
    dsimp only [id]; rw [h2ev, hχd, map_pow, aeval_X]; field_simp
  exact ⟨hsum1, hsum2.trans hres2, hsum2.trans hexact2.symm⟩

end EllipticExamples

end Papers.arxiv_2410_03745
