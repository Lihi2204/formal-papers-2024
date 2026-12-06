module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Polynomial
public import Mathlib.RingTheory.Kaehler.Basic
public import Papers.arxiv_2410_03745.Residues
public import Papers.arxiv_2410_03745.ResultantCurve

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.Algebra.Polynomial.Bivariate

/-!
# Abel's Modern Differential Formula for $dv$

Core Section 3 differential theory (`\label{Abeldv}`, `\label{ATModern}`--`\label{AThmdv}`) and
Section 6.2 specialization for David A. Cox, *Notes on Three Formulas of Abel*
(`arXiv:2410.03745v1`), formalized under standard Lean axioms. Curve/resultant preliminaries live
in `Papers/arxiv_2410_03745/ResultantCurve.lean`, Appendix A.2--A.4 formulas in
`Papers/arxiv_2410_03745/AppendixDifferential.lean`, and worked examples in
`Papers/arxiv_2410_03745/DifferentialExamples.lean`.

## Main declarations

- `deltaBivariate`, `cofactorPoly`, `abelOmegaPoly`, `abelPolyR`, `abelPolyR1`, `abelRatFuncS`:
  parameter differential $\delta_D \theta$, cofactor polynomial $\Psi_{\chi, \theta}$, reduced
  numerator polynomials $\Omega_D, R_D, R_D^{(1)}$, and $S_D = R_D / (f_2 F_0 F)$.
- `sum_omega_div_chi_deriv_eq_abelPolyR`, `abel_rational_S_lemma`: symmetric root-sum identities
  for $R_D(x)$ and $S_D(x)$.
- `dx_eq_neg_delta_resultant_div`, `term_eq_neg_residue_S`: implicit differentiation formula for
  $D x_i$ and residue identity $f(x_i, y_i) D x_i = -\mathrm{res}_{x_i} S_D$.
- `abel_formula_dv`, `abel_formula_dv_finsupp`, `abel_formula_dv_kaehler`,
  `abel_relations_dv_specialization`: modern residue formula for $dv$ and the
  independent/dependent partition specialization.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped Polynomial.Bivariate

section DeltaBivariate
variable {K A L : Type*} [CommRing K] [CommRing A] [CommRing L] [Algebra K L] [Algebra A L]

/-- Parameter differential $\delta_D \theta \in L[X][Y]$ obtained by applying a $K$-derivation
$D : L \to L$ to the coefficients of $\theta \in A[X][Y]$ while holding $X$ and $Y$ constant. -/
def deltaBivariate (D : Derivation K L L) (θ : A[X][Y]) : L[X][Y] :=
  PaperLib.Derivation.mapCoeffsPoly (PaperLib.Derivation.mapCoeffsPoly D) (bivarMap L θ)
/-- Explicit coefficientwise-derivation formula for `deltaBivariate`. -/
theorem deltaBivariate_def (D : Derivation K L L) (θ : A[X][Y]) :
    deltaBivariate D θ =
      PaperLib.Derivation.mapCoeffsPoly (PaperLib.Derivation.mapCoeffsPoly D) (bivarMap L θ) :=
  (rfl)
@[simp] theorem deltaBivariate_zero (D : Derivation K L L) :
    deltaBivariate D (0 : A[X][Y]) = 0 := by simp [deltaBivariate]
@[simp] theorem deltaBivariate_add (D : Derivation K L L) (θ₁ θ₂ : A[X][Y]) :
    deltaBivariate D (θ₁ + θ₂) = deltaBivariate D θ₁ + deltaBivariate D θ₂ := by
  simp [deltaBivariate]
@[simp] theorem deltaBivariate_sub (D : Derivation K L L) (θ₁ θ₂ : A[X][Y]) :
    deltaBivariate D (θ₁ - θ₂) = deltaBivariate D θ₁ - deltaBivariate D θ₂ := by
  simp [deltaBivariate]
@[simp] theorem deltaBivariate_neg (D : Derivation K L L) (θ : A[X][Y]) :
    deltaBivariate D (-θ) = -deltaBivariate D θ := by simp [deltaBivariate]
@[simp] theorem deltaBivariate_C (D : Derivation K L L) (p : A[X]) :
    deltaBivariate D (C p : A[X][Y]) =
      C (PaperLib.Derivation.mapCoeffsPoly D (p.map (algebraMap A L))) := by
  simp [deltaBivariate]
@[simp] theorem deltaBivariate_Y (D : Derivation K L L) :
    deltaBivariate D (Y : A[X][Y]) = 0 := by simp [deltaBivariate]
@[simp] theorem deltaBivariate_monomial (D : Derivation K L L) (n : ℕ) (p : A[X]) :
    deltaBivariate D (monomial n p) =
      monomial n (PaperLib.Derivation.mapCoeffsPoly D (p.map (algebraMap A L))) := by
  rw [deltaBivariate_def, bivarMap_monomial, PaperLib.Derivation.mapCoeffsPoly_monomial]
end DeltaBivariate

section PolyDefs
variable {K A L : Type*} [CommRing K] [CommRing A] [CommRing L]
  [Algebra K A] [Algebra K L] [Algebra A L]

/-- Canonical cofactor polynomial $\Psi_{\chi, \theta}(X, Y) \in A[X][Y]$ evaluating at every root
$y_\ell$ of $\chi(X, Y)$ to $\prod_{k \neq \ell} \theta(X, y_k)$. -/
def cofactorPoly (χ : K[X][Y]) (θ : A[X][Y]) : A[X][Y] :=
  Polynomial.resultant (((χ.map C - C χ) /ₘ (X - C Y)).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)))) (θ.map C)

omit [CommRing L] [Algebra K L] [Algebra A L] in
/-- Explicit resultant definition of `cofactorPoly`. -/
theorem cofactorPoly_def (χ : K[X][Y]) (θ : A[X][Y]) :
    cofactorPoly χ θ = Polynomial.resultant (((χ.map C - C χ) /ₘ (X - C Y)).map
      (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)))) (θ.map C) := (rfl)

/-- Reduced bivariate polynomial $\Omega_D(X, Y) \in L[X][Y]$ of $Y$-degree $< \deg_Y \chi$
representing $f_1(X, Y) \big(\prod_{k \neq \ell} \theta(X, y_k)\big) (\delta_D \theta)(X, Y)$
modulo $\chi(X, Y)$. -/
def abelOmegaPoly (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) : L[X][Y] :=
  (bivarMap L f₁ * bivarMap L (cofactorPoly χ θ) * deltaBivariate D θ) %ₘ bivarMap L χ
/-- Explicit remainder formula for `abelOmegaPoly`. -/
theorem abelOmegaPoly_def (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) :
    abelOmegaPoly D χ θ f₁ =
      (bivarMap L f₁ * bivarMap L (cofactorPoly χ θ) * deltaBivariate D θ) %ₘ bivarMap L χ := (rfl)

/-- Abel's numerator polynomial $R_D(X) \in L[X]$, extracted as the $Y^{n - 1}$-coefficient of
`abelOmegaPoly D χ θ f₁`. -/
def abelPolyR (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) : L[X] :=
  (abelOmegaPoly D χ θ f₁).coeff (χ.natDegree - 1)
/-- Explicit definition of `abelPolyR`. -/
theorem abelPolyR_def (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) :
    abelPolyR D χ θ f₁ = (abelOmegaPoly D χ θ f₁).coeff (χ.natDegree - 1) := (rfl)

/-- Remainder bivariate polynomial $R_D^{(1)}(X, Y) \in L[X][Y]$ of $Y$-degree
$\le \deg_Y \chi - 2$ satisfying $\Omega_D = R_D(X) Y^{n - 1} + R_D^{(1)}$. -/
def abelPolyR1 (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) : L[X][Y] :=
  abelOmegaPoly D χ θ f₁ - monomial (χ.natDegree - 1) (abelPolyR D χ θ f₁)
/-- Explicit definition of `abelPolyR1`. -/
theorem abelPolyR1_def (D : Derivation K L L) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) :
    abelPolyR1 D χ θ f₁ =
      abelOmegaPoly D χ θ f₁ - monomial (χ.natDegree - 1) (abelPolyR D χ θ f₁) := (rfl)
end PolyDefs

/-- Abel's rational function $S_D(x) = R_D(x) / (f_2(x) F_0(x) F(x))$ in `RatFunc L`. -/
def abelRatFuncS {K A L : Type*} [CommRing K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (χ : K[X][Y])
    (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ F₀ : K[X]) (F : A[X]) : RatFunc L :=
  algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) /
    algebraMap L[X] (RatFunc L)
      (f₂.map (algebraMap K L) * F₀.map (algebraMap K L) * F.map (algebraMap A L))
/-- Explicit quotient formula for `abelRatFuncS`. -/
theorem abelRatFuncS_def {K A L : Type*} [CommRing K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] (D : Derivation K L L) (χ : K[X][Y])
    (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ F₀ : K[X]) (F : A[X]) :
    abelRatFuncS D χ θ f₁ f₂ F₀ F =
      algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) /
        algebraMap L[X] (RatFunc L)
          (f₂.map (algebraMap K L) * F₀.map (algebraMap K L) * F.map (algebraMap A L)) := (rfl)

section ModernDifferentialFormula

private theorem mul_chiShiftQuot {K : Type*} [CommRing K] (χ : K[X][Y]) :
    (X - C Y) * ((χ.map C - C χ) /ₘ (X - C Y)) = χ.map C - C χ :=
  Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
    (by rw [IsRoot.def, eval_sub, eval_map, eval_C, eval₂_C_X, sub_self])

private theorem monic_chiShiftQuot {K : Type*} [CommRing K] {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) : ((χ.map C - C χ) /ₘ (X - C Y)).Monic := by
  nontriviality K
  have hmap_monic : (χ.map (C : K[X] →+* K[X][Y])).Monic := hχ.map C
  have hlt : (C χ : (K[X][Y])[X]).degree < (χ.map C).degree :=
    degree_C_le.trans_lt
      (by rw [degree_eq_natDegree hmap_monic.ne_zero, hχ.natDegree_map C]; exact_mod_cast hn)
  exact (monic_X_sub_C (Y : K[X][Y])).of_mul_monic_left
    (by rw [mul_chiShiftQuot]; exact hmap_monic.sub_of_left hlt)

private theorem eval_cofactorPoly_eq_prod_erase {K A M ι : Type*} [CommRing K] [CommRing A]
    [CommRing M] [IsDomain M] [DecidableEq ι] [Algebra K A] {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (θ : A[X][Y]) (φ : A[X] →+* M) (s : Finset ι) (y : ι → M)
    (hsplit : (bivarMap A χ).map φ = ∏ i ∈ s, (X - C (y i))) {ℓ : ι} (hℓ : ℓ ∈ s) :
    ((cofactorPoly χ θ).map φ).eval (y ℓ) = ∏ k ∈ s.erase ℓ, (θ.map φ).eval (y k) := by
  let ψ : A[X][Y] →+* M := (Polynomial.evalRingHom (y ℓ)).comp (Polynomial.mapRingHom φ)
  change ψ (cofactorPoly χ θ) = _
  let bMapA : K[X][Y] →+* A[X][Y] := Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A))
  rw [cofactorPoly_def, map_resultant_of_monic ψ ((monic_chiShiftQuot hχ hn).map bMapA) (θ.map C)]
  have hθ_map : (θ.map C).map ψ = θ.map φ := by
    rw [Polynomial.map_map]; congr 1; ext p <;> simp [ψ]
  have hQ_eq : (((χ.map C - C χ) /ₘ (X - C Y)).map bMapA).map ψ =
      ∏ k ∈ s.erase ℓ, (X - C (y k)) := by
    have hmul := congrArg (Polynomial.map (ψ.comp bMapA)) (mul_chiShiftQuot χ)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C] at hmul
    have hψY : (ψ.comp bMapA) Y = y ℓ := by simp [ψ, bMapA]
    have hψC : (ψ.comp bMapA).comp C = φ.comp (Polynomial.mapRingHom (algebraMap K A)) := by
      ext <;> simp [ψ, bMapA]
    have hψχ : (ψ.comp bMapA) χ = 0 := by
      have h1 : (ψ.comp bMapA) χ = ((bivarMap A χ).map φ).eval (y ℓ) := by
        simp [ψ, bMapA, bivarMap_def, Polynomial.map_map]
      rw [h1, hsplit, eval_prod]; exact Finset.prod_eq_zero hℓ (by simp)
    have hχZ : χ.map ((ψ.comp bMapA).comp C) = (bivarMap A χ).map φ := by
      rw [hψC, bivarMap_def, Polynomial.map_map]
    rw [hψY, hψχ, C_0, sub_zero, hχZ, hsplit, ← Finset.mul_prod_erase s _ hℓ,
      ← Polynomial.map_map] at hmul
    exact mul_left_cancel₀ (X_sub_C_ne_zero (y ℓ)) hmul
  rw [hQ_eq, hθ_map]
  have hlc : ∏ k ∈ s.erase ℓ, (X - C (y k) : M[X]).leadingCoeff ≠ 0 := by
    simp [(monic_X_sub_C _).leadingCoeff]
  rw [Polynomial.resultant_prod_left (s.erase ℓ) (fun k ↦ X - C (y k)) (θ.map φ)
    (θ.map φ).natDegree hlc le_rfl]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ (y k) le_rfl]

/-- Under any ring homomorphism $\varphi : L[X] \to M$ into a field $M$ over which $\chi(X, Y)$
splits into pairwise distinct roots $(y_i)_{i \in s}$, the Boole--Euler Lagrange sum of
$f_1(y_i) (\prod_{k \neq i} \theta(y_k)) \delta_D \theta(y_i) / \chi'_Y(y_i)$ equals
$\varphi(R_D)$. -/
theorem sum_omega_div_chi_deriv_eq_abelPolyR {K A L M ι : Type*} [CommRing K] [CommRing A]
    [Field L] [Field M] [DecidableEq ι] [Algebra K A] [Algebra K L] [Algebra A L]
    [IsScalarTower K A L] (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (θ : A[X][Y]) (f₁ : K[X][Y]) (φ : L[X] →+* M) (s : Finset ι)
    (y : ι → M) (hinj : Set.InjOn y (s : Set ι))
    (hsplit : (bivarMap L χ).map φ = ∏ i ∈ s, (X - C (y i))) :
    let φA : A[X] →+* M := φ.comp (Polynomial.mapRingHom (algebraMap A L))
    ∑ i ∈ s,
        (((bivarMap L f₁).map φ).eval (y i) *
          (∏ k ∈ s.erase i, (θ.map φA).eval (y k)) *
          ((deltaBivariate D θ).map φ).eval (y i)) /
        ((bivarMap L χ.derivative).map φ).eval (y i) =
      φ (abelPolyR D χ θ f₁) := by
  classical
  intro φA
  let H : M[X] := (bivarMap L χ).map φ
  let T : Finset M := s.image y
  have hH_monic : H.Monic := (bivarMap_monic L hχ).map φ
  have hH_prod : H = C H.leadingCoeff * ∏ z ∈ T, (X - C z) := by
    rw [hH_monic.leadingCoeff, C_1, one_mul, Finset.prod_image hinj]; exact hsplit
  have hH_ndeg : H.natDegree = χ.natDegree := by
    dsimp only [H]; rw [(bivarMap_monic L hχ).natDegree_map φ, natDegree_bivarMap_of_monic L hχ]
  have hm : 1 ≤ H.natDegree := hH_ndeg.symm ▸ hn
  have hder_H : (bivarMap L χ.derivative).map φ = H.derivative := by
    dsimp only [H]; rw [bivarMap_def, bivarMap_def, ← derivative_map, ← derivative_map]
  let Ω := abelOmegaPoly D χ θ f₁
  let R := abelPolyR D χ θ f₁
  let R₁ := abelPolyR1 D χ θ f₁
  have hΩ_decomp : Ω = monomial (χ.natDegree - 1) R + R₁ := by
    dsimp only [Ω, R, R₁]; rw [abelPolyR1_def]; abel
  have hχA_map : (bivarMap A χ).map φA = ∏ i ∈ s, (X - C (y i)) := by
    rw [← hsplit, bivarMap_def, bivarMap_def, Polynomial.map_map, Polynomial.map_map]
    congr 1; ext <;> simp [φA, IsScalarTower.algebraMap_apply K A L]
  have hΩ_eval : ∀ i ∈ s, (Ω.map φ).eval (y i) =
      ((bivarMap L f₁).map φ).eval (y i) * (∏ k ∈ s.erase i, (θ.map φA).eval (y k)) *
        ((deltaBivariate D θ).map φ).eval (y i) := fun i hi ↦ by
    let P := bivarMap L f₁ * bivarMap L (cofactorPoly χ θ) * deltaBivariate D θ
    have hmap := congrArg (fun Q : L[X][Y] ↦ (Q.map φ).eval (y i))
      (Polynomial.modByMonic_add_div P (bivarMap L χ))
    have hHi0 : H.eval (y i) = 0 := by
      dsimp only [H]; rw [hsplit, eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at hmap
    change (Ω.map φ).eval (y i) + H.eval (y i) * _ = _ at hmap
    rw [hHi0, zero_mul, add_zero] at hmap
    have hcof_map : (bivarMap L (cofactorPoly χ θ)).map φ = (cofactorPoly χ θ).map φA := by
      rw [bivarMap_def, Polynomial.map_map]
    rw [hmap]; dsimp only [P]; simp only [Polynomial.map_mul, eval_mul]
    congr 2; rw [hcof_map]; exact eval_cofactorPoly_eq_prod_erase hχ hn θ φA s y hχA_map hi
  have hR₁_deg : (R₁.map φ).degree + 2 ≤ H.degree := by
    have hR₁_coeff : ∀ k ≥ χ.natDegree - 1, R₁.coeff k = 0 := fun k hk ↦ by
      dsimp only [R₁]
      rw [abelPolyR1_def, abelPolyR_def, coeff_sub, coeff_monomial, Finsupp.single_apply]
      rcases eq_or_ne k (χ.natDegree - 1) with rfl | hne
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hne), sub_zero]
        have hlt_deg := Polynomial.degree_modByMonic_lt
          (bivarMap L f₁ * bivarMap L (cofactorPoly χ θ) * deltaBivariate D θ)
          (bivarMap_monic L hχ)
        rw [← abelOmegaPoly_def, degree_eq_natDegree (bivarMap_monic L hχ).ne_zero,
          natDegree_bivarMap_of_monic L hχ] at hlt_deg
        by_cases hΩ0 : abelOmegaPoly D χ θ f₁ = 0; · simp [hΩ0]
        rw [degree_eq_natDegree hΩ0, Nat.cast_lt] at hlt_deg
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rcases eq_or_ne (R₁.map φ) 0 with h0 | hne0; · simp [h0]
    have hn2 : 2 ≤ χ.natDegree := by
      by_contra hlt2; apply hne0
      ext k; rw [coeff_zero, coeff_map, hR₁_coeff k (by omega), map_zero]
    have hndeg_le : (R₁.map φ).natDegree ≤ χ.natDegree - 2 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [coeff_map, hR₁_coeff k (by omega), map_zero]
    rw [degree_eq_natDegree hne0, degree_eq_natDegree hH_monic.ne_zero, hH_ndeg]
    exact_mod_cast (by omega : (R₁.map φ).natDegree + 2 ≤ χ.natDegree)
  have hsum_eq : ∑ i ∈ s,
      (((bivarMap L f₁).map φ).eval (y i) * (∏ k ∈ s.erase i, (θ.map φA).eval (y k)) *
        ((deltaBivariate D θ).map φ).eval (y i)) /
      ((bivarMap L χ.derivative).map φ).eval (y i) =
      ∑ z ∈ T, ((Ω.map φ).eval z) / H.derivative.eval z := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← hΩ_eval i hi, hder_H]
  have hsplit_sum : ∑ z ∈ T, ((Ω.map φ).eval z) / H.derivative.eval z =
      φ R * (∑ z ∈ T, z ^ (H.natDegree - 1) / H.derivative.eval z) +
        ∑ z ∈ T, (R₁.map φ).eval z / H.derivative.eval z := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [hΩ_decomp, Polynomial.map_add, Polynomial.map_monomial, eval_add, eval_monomial,
        ← hH_ndeg, add_div, mul_div_assoc]
  rw [hsum_eq, hsplit_sum, boole_corollary_pow hm hH_prod,
    boole_corollary_deg_le hm hH_prod hR₁_deg, hH_monic.leadingCoeff, inv_one, mul_one, add_zero]

/-- In any extension field $M$ of `RatFunc L` in which $\chi(X, Y)$ splits into pairwise distinct
roots $y_1, \dots, y_n \in M$, the symmetric root sum
$\sum_\ell f(x, y_\ell) \frac{\delta_D \theta(x, y_\ell)}{\theta(x, y_\ell)}$ equals the
base-changed rational function `abelRatFuncS D χ θ f₁ f₂ F₀ F` (and such an extension $M$ exists
whenever $\Delta_Y(\chi) \neq 0$). -/
theorem abel_rational_S_lemma.{u₁, u₂, u} {K : Type u₁} {A : Type u₂} {L : Type u}
    [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L] [Algebra A L]
    [IsScalarTower K A L] (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0)
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) :
    (∀ (M : Type*) [Field M] [Algebra (RatFunc L) M] {ι : Type*} (s : Finset ι) (y : ι → M),
      Set.InjOn y (s : Set ι) →
      (bivarMap L χ).map ((algebraMap (RatFunc L) M).comp (algebraMap L[X] (RatFunc L))) =
        ∏ i ∈ s, (X - C (y i)) →
      let φL : L[X] →+* M := (algebraMap (RatFunc L) M).comp (algebraMap L[X] (RatFunc L))
      let φK : K[X] →+* M := φL.comp (Polynomial.mapRingHom (algebraMap K L))
      let φA : A[X] →+* M := φL.comp (Polynomial.mapRingHom (algebraMap A L))
      (∑ i ∈ s,
          ((f₁.map φK).eval (y i) / (φK f₂ * (χ.derivative.map φK).eval (y i))) *
            (((deltaBivariate D θ).map φL).eval (y i) / (θ.map φA).eval (y i)) =
        algebraMap (RatFunc L) M (abelRatFuncS D χ θ f₁ f₂ F₀ F)) ∧
      φL (abelPolyR D χ θ f₁) =
        φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) *
          ∑ i ∈ s,
            ((f₁.map φK).eval (y i) / (χ.derivative.map φK).eval (y i)) *
              (((deltaBivariate D θ).map φL).eval (y i) / (θ.map φA).eval (y i))) ∧
    (χ.discr ≠ 0 →
      ∃ (M : Type u) (_ : Field M) (_ : Algebra (RatFunc L) M) (s : Finset M),
        Set.InjOn (id : M → M) (s : Set M) ∧
        (bivarMap L χ).map ((algebraMap (RatFunc L) M).comp (algebraMap L[X] (RatFunc L))) =
          ∏ y ∈ s, (X - C y)) := by
  refine ⟨fun M _ _ ι s y hinj hsplit ↦ ?_, fun hdiscr ↦ ?_⟩
  · classical
    intro φL φK φA
    have hχA_map : (bivarMap A χ).map φA = ∏ i ∈ s, (X - C (y i)) := by
      rw [← hsplit, bivarMap_def, bivarMap_def, Polynomial.map_map, Polynomial.map_map]
      congr 1; ext <;> simp [φA, φL, ← IsScalarTower.algebraMap_apply K A L]
    have hprod_θ : ∏ i ∈ s, (θ.map φA).eval (y i) =
        φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) := by
      rw [← abelResultant_eq_prod_roots hχ θ φA s y hχA_map, hfact]
      simp [φA, φL, Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]
    have hden_ne : φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) ≠ 0 := by
      have hF₀L : F₀.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hF₀
      exact (map_ne_zero_iff _ (algebraMap (RatFunc L) M).injective).mpr
        (RatFunc.algebraMap_ne_zero (mul_ne_zero hF₀L hF))
    have hf₂_ne_M : φK f₂ ≠ 0 := by
      have hf₂L : f₂.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hf₂
      exact (map_ne_zero_iff _ (algebraMap (RatFunc L) M).injective).mpr
        (RatFunc.algebraMap_ne_zero hf₂L)
    have hθ_ne : ∀ i ∈ s, (θ.map φA).eval (y i) ≠ 0 := fun i hi h0 ↦
      hden_ne (hprod_θ ▸ Finset.prod_eq_zero hi h0)
    have hmaster := sum_omega_div_chi_deriv_eq_abelPolyR D hχ hn θ f₁ φL s y hinj hsplit
    have hf₁_eq : (bivarMap L f₁).map φL = f₁.map φK := by rw [bivarMap_def, Polynomial.map_map]
    have hder_eq : (bivarMap L χ.derivative).map φL = χ.derivative.map φK := by
      rw [bivarMap_def, Polynomial.map_map]
    have hn81 : φL (abelPolyR D χ θ f₁) =
        φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) *
          ∑ i ∈ s,
            ((f₁.map φK).eval (y i) / (χ.derivative.map φK).eval (y i)) *
              (((deltaBivariate D θ).map φL).eval (y i) / (θ.map φA).eval (y i)) := by
      rw [← hmaster, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfac_i : φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) =
          (θ.map φA).eval (y i) * ∏ k ∈ s.erase i, (θ.map φA).eval (y k) := by
        rw [← hprod_θ, ← Finset.mul_prod_erase s _ hi]
      have hθi := hθ_ne i hi
      rw [hf₁_eq, hder_eq, hfac_i]; dsimp only [φA] at hθi ⊢; field_simp
    refine ⟨?_, hn81⟩
    rw [abelRatFuncS_def, map_div₀]
    change _ = φL (abelPolyR D χ θ f₁) /
      φL (f₂.map (algebraMap K L) * F₀.map (algebraMap K L) * F.map (algebraMap A L))
    have hφK_f₂ : φL (f₂.map (algebraMap K L)) = φK f₂ := rfl
    rw [hn81, mul_assoc (f₂.map (algebraMap K L)), map_mul φL (f₂.map (algebraMap K L)), hφK_f₂,
      eq_div_iff (mul_ne_zero hf₂_ne_M hden_ne), Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  · classical
    let χR : (RatFunc L)[X] := (bivarMap L χ).map (algebraMap L[X] (RatFunc L))
    let M := χR.SplittingField
    let φM : L[X] →+* M := (algebraMap (RatFunc L) M).comp (algebraMap L[X] (RatFunc L))
    let pM : M[X] := (bivarMap L χ).map φM
    have hpM_eq : pM = χR.map (algebraMap (RatFunc L) M) := by
      dsimp only [pM, χR, φM]; rw [Polynomial.map_map]
    have hpM_monic : pM.Monic := (bivarMap_monic L hχ).map φM
    have hpM_splits : pM.Splits := hpM_eq ▸ SplittingField.splits χR
    let ψKM : K[X] →+* M := φM.comp (Polynomial.mapRingHom (algebraMap K L))
    have hinjKL : Function.Injective ψKM :=
      ((algebraMap (RatFunc L) M).injective.comp (RatFunc.algebraMap_injective L)).comp
        (Polynomial.map_injective _ (algebraMap K L).injective)
    have hpM_map : pM = χ.map ψKM := by dsimp only [pM, ψKM]; rw [bivarMap_def, Polynomial.map_map]
    have hpM_ndeg : pM.natDegree = χ.natDegree := by rw [hpM_map]; exact hχ.natDegree_map ψKM
    have hpM_discr : pM.discr ≠ 0 := by
      have hd_pos : 0 < χ.degree := natDegree_pos_iff_degree_pos.mp hn
      have hdM_pos : 0 < pM.degree := by
        rw [hpM_map, degree_map_eq_of_injective hinjKL]; exact hd_pos
      have hm := Polynomial.resultant_map_map χ χ.derivative χ.natDegree (χ.natDegree - 1) ψKM
      rw [← derivative_map, ← hpM_map, ← hpM_ndeg, Polynomial.resultant_deriv hdM_pos, hpM_ndeg,
        Polynomial.resultant_deriv hd_pos, hχ.leadingCoeff, hpM_monic.leadingCoeff, mul_one,
        mul_one, map_mul] at hm
      intro h0; rw [h0, mul_zero] at hm
      have hsign : ψKM ((-1 : K[X]) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) ≠ 0 := by
        rw [map_pow, map_neg, map_one]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact hdiscr (hinjKL (by rw [map_zero]; exact (mul_eq_zero.mp hm.symm).resolve_left hsign))
    have hpM_sep := isCoprime_of_discr_ne_zero hpM_monic (hpM_ndeg.symm ▸ hn) hpM_discr
    have hnodup : pM.roots.Nodup := Polynomial.nodup_roots hpM_sep
    refine ⟨M, inferInstance, inferInstance, pM.roots.toFinset, fun _ _ _ _ h ↦ h, ?_⟩
    dsimp only [pM] at hpM_splits hpM_monic hnodup ⊢
    conv_lhs => rw [hpM_splits.eq_prod_roots_of_monic hpM_monic]
    symm
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

private theorem snd_prod_trivSqZeroExt' {ι L : Type*} [DecidableEq ι] [CommRing L] (s : Finset ι)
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

private theorem delta_abelResultant_eval {K A L : Type*} [CommRing K] [CommRing A] [CommRing L]
    [Nontrivial L] [DecidableEq L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic) (θ : A[X][Y]) (x₀ : L)
    {S : Finset L} (hsplit : bivarEvalX x₀ χ = ∏ y ∈ S, (X - C y)) :
    (PaperLib.Derivation.mapCoeffsPoly D ((abelResultant χ θ).map (algebraMap A L))).eval x₀ =
      ∑ y ∈ S, (∏ z ∈ S.erase y, θ.aevalAeval x₀ z) * (deltaBivariate D θ).evalEval x₀ y := by
  let ψ : L →+* TrivSqZeroExt L L :=
    { toFun := fun a ↦ TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        ext <;> simp [TrivSqZeroExt.snd_mul, D.leibniz, smul_eq_mul]; ring
      map_zero' := by simp
      map_add' := fun a b ↦ by ext <;> simp }
  let φ : A[X] →+* TrivSqZeroExt L L :=
    (Polynomial.evalRingHom (TrivSqZeroExt.inl x₀)).comp
      (Polynomial.mapRingHom (ψ.comp (algebraMap A L)))
  have hφ_apply : ∀ P : A[X], φ P =
      TrivSqZeroExt.inl ((P.map (algebraMap A L)).eval x₀) +
        TrivSqZeroExt.inr
          ((PaperLib.Derivation.mapCoeffsPoly D (P.map (algebraMap A L))).eval x₀) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h1 h2 =>
      simp only [map_add, Polynomial.map_add, eval_add, h1, h2]; ext <;> simp
    | monomial m a =>
      simp only [φ, RingHom.comp_apply, coe_evalRingHom, Polynomial.map_monomial, eval_monomial,
        PaperLib.Derivation.mapCoeffsPoly_monomial]
      ext <;> simp [ψ, TrivSqZeroExt.snd_mul, smul_eq_mul]
  have hθ_apply : ∀ y : L, (θ.map φ).eval (TrivSqZeroExt.inl y) =
      TrivSqZeroExt.inl (θ.aevalAeval x₀ y) +
        TrivSqZeroExt.inr ((deltaBivariate D θ).evalEval x₀ y) := fun y ↦ by
    induction θ using Polynomial.induction_on' with
    | add θ₁ θ₂ h1 h2 =>
      simp only [Polynomial.map_add, eval_add, map_add, deltaBivariate_add, evalEval_add, h1, h2]
      ext <;> simp
    | monomial n p =>
      rw [Polynomial.map_monomial, eval_monomial, hφ_apply p]
      have h1 : (monomial n p : A[X][Y]).aevalAeval x₀ y =
          (p.map (algebraMap A L)).eval x₀ * y ^ n := by
        rw [← eval_bivarEvalX, bivarEvalX_def, Polynomial.map_monomial, eval_monomial,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.eval_map_algebraMap]
      have h2 : (deltaBivariate D (monomial n p)).evalEval x₀ y =
          (PaperLib.Derivation.mapCoeffsPoly D (p.map (algebraMap A L))).eval x₀ * y ^ n := by
        rw [deltaBivariate_monomial]; simp [evalEval]
      rw [h1, h2]; ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  have hχ_split : (bivarMap A χ).map φ = ∏ y ∈ S, (X - C (TrivSqZeroExt.inl y)) := by
    have hcomp : φ.comp (Polynomial.mapRingHom (algebraMap K A)) =
        (TrivSqZeroExt.inlHom L L).comp (Polynomial.aeval (R := K) x₀).toRingHom := by
      ext c <;> simp [φ, ψ, ← IsScalarTower.algebraMap_apply K A L]
    rw [bivarMap_def, Polynomial.map_map, hcomp, ← Polynomial.map_map, ← bivarEvalX_def, hsplit,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun y _ ↦ by simp
  have hres_snd := congrArg TrivSqZeroExt.snd
    (abelResultant_eq_prod_roots hχ θ φ S (fun y ↦ TrivSqZeroExt.inl y) hχ_split)
  rw [hφ_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr]
    at hres_snd
  rw [hres_snd, Finset.prod_congr rfl (fun y _ ↦ hθ_apply y), snd_prod_trivSqZeroExt']

/-- Implicit differentiation of $r(x_i) = F_0(x_i) F(x_i) = 0$ at a root $x_i$ of $F$:
$D x_i = - (\delta_D r)(x_i) / (F_0(x_i) F'(x_i))$. -/
theorem dx_eq_neg_delta_resultant_div {K A L : Type*} [Field K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (D : Derivation K L L) {χ : K[X][Y]} {θ : A[X][Y]} {F₀ : K[X]} {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) {x₀ : L}
    (hxF : Polynomial.aeval x₀ F = 0) (hF₀x : Polynomial.aeval x₀ F₀ ≠ 0)
    (hF'x : (F.map (algebraMap A L)).derivative.eval x₀ ≠ 0) :
    D x₀ =
      -((PaperLib.Derivation.mapCoeffsPoly D ((abelResultant χ θ).map (algebraMap A L))).eval x₀) /
        (Polynomial.aeval x₀ F₀ * (F.map (algebraMap A L)).derivative.eval x₀) := by
  let FL := F.map (algebraMap A L)
  let F₀L := F₀.map (algebraMap K L)
  have hFL_ev : FL.eval x₀ = 0 := by dsimp only [FL]; rwa [Polynomial.eval_map_algebraMap]
  have hkuczma := PaperLib.Derivation.apply_eval_eq_mapCoeffsPoly_add_mul_derivative D x₀ FL
  rw [hFL_ev, map_zero] at hkuczma
  have hF₀_const : PaperLib.Derivation.mapCoeffsPoly D F₀L = 0 := by
    ext k; simp [F₀L, D.map_algebraMap]
  have hdr :
      (PaperLib.Derivation.mapCoeffsPoly D ((abelResultant χ θ).map (algebraMap A L))).eval x₀ =
        Polynomial.aeval x₀ F₀ * (PaperLib.Derivation.mapCoeffsPoly D FL).eval x₀ := by
    rw [hfact, Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]
    change (PaperLib.Derivation.mapCoeffsPoly D (F₀L * FL)).eval x₀ = _
    rw [(PaperLib.Derivation.mapCoeffsPoly D).leibniz, hF₀_const, smul_zero, add_zero,
      smul_eq_mul, eval_mul]
    dsimp only [F₀L]; rw [Polynomial.eval_map_algebraMap]
  refine (eq_div_iff (mul_ne_zero hF₀x hF'x)).mpr ?_
  rw [hdr]; dsimp only [FL] at hkuczma; linear_combination -Polynomial.aeval x₀ F₀ * hkuczma

/-- At every solution $(x_i, y_i)$ of $\chi(x_i, y_i) = \theta(x_i, y_i) = 0$ with $x_i$
transcendental over $K$ and $F$ separable over $L$,
$f(x_i, y_i) \cdot D x_i = -\mathrm{res}_{x_i}(S_D)$ (with $f_2(x_i), F_0(x_i), \chi'_Y(x_i, y_i)$
automatically nonzero). -/
theorem term_eq_neg_residue_S {K A L : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0)
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {x₀ y₀ : L} (htr : Transcendental K x₀) (hχ0 : χ.aevalAeval x₀ y₀ = 0)
    (hθ0 : θ.aevalAeval x₀ y₀ = 0) :
    Polynomial.aeval x₀ f₂ ≠ 0 ∧
      Polynomial.aeval x₀ F₀ ≠ 0 ∧
      χ.derivative.aevalAeval x₀ y₀ ≠ 0 ∧
      (f₁.aevalAeval x₀ y₀ / (Polynomial.aeval x₀ f₂ * χ.derivative.aevalAeval x₀ y₀)) * D x₀ =
        -ratFuncResAt x₀ (abelRatFuncS D χ θ f₁ f₂ F₀ F) := by
  classical
  have hf₂x : Polynomial.aeval x₀ f₂ ≠ 0 := aeval_ne_zero_of_transcendental htr hf₂
  have hF₀x : Polynomial.aeval x₀ F₀ ≠ 0 := aeval_ne_zero_of_transcendental htr hF₀
  have hr0 := (aeval_abelResultant_eq_zero_iff hχ θ x₀).mpr ⟨y₀, hχ0, hθ0⟩
  have hxF : Polynomial.aeval x₀ F = 0 := by
    rw [hfact, map_mul, Polynomial.aeval_map_algebraMap, mul_eq_zero] at hr0
    exact hr0.resolve_left hF₀x
  let FL := F.map (algebraMap A L)
  have hFL0 : FL.eval x₀ = 0 := by dsimp only [FL]; rwa [Polynomial.eval_map_algebraMap]
  have hF'x := deriv_eval_ne_zero_of_isCoprime hcop hFL0
  let p := bivarEvalX x₀ χ
  have hp_monic : p.Monic := by dsimp only [p]; rw [bivarEvalX_def]; exact hχ.map _
  have hp_sep : IsCoprime p p.derivative := isCoprime_bivarEvalX_of_transcendental hχ hn hdiscr htr
  have hχ'0 : χ.derivative.aevalAeval x₀ y₀ ≠ 0 := by
    rw [← eval_bivarEvalX, bivarEvalX_derivative]
    exact deriv_eval_ne_zero_of_isCoprime hp_sep
      (by dsimp only [p]; rw [eval_bivarEvalX]; exact hχ0)
  refine ⟨hf₂x, hF₀x, hχ'0, ?_⟩
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
  let S : Finset L := p.roots.toFinset
  have hp_split : p = ∏ y ∈ S, (X - C y) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic]; symm
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hy₀S : y₀ ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hp_monic.ne_zero).mpr
    (by dsimp only [p]; rw [IsRoot.def, eval_bivarEvalX]; exact hχ0))
  have hErase0 : ∀ y ∈ S, y ≠ y₀ → ∏ z ∈ S.erase y, θ.aevalAeval x₀ z = 0 := fun y _ hne ↦
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hy₀S⟩) hθ0
  have hdr_eval :
      (PaperLib.Derivation.mapCoeffsPoly D ((abelResultant χ θ).map (algebraMap A L))).eval x₀ =
      (∏ z ∈ S.erase y₀, θ.aevalAeval x₀ z) * (deltaBivariate D θ).evalEval x₀ y₀ := by
    rw [delta_abelResultant_eval D hχ θ x₀ hp_split]
    exact Finset.sum_eq_single_of_mem y₀ hy₀S fun y hy hne ↦ by rw [hErase0 y hy hne, zero_mul]
  have hsplit_eval : (bivarMap L χ).map (Polynomial.evalRingHom x₀) = ∏ y ∈ S, (X - C y) := by
    rw [← hp_split]; dsimp only [p]
    rw [bivarMap_def, Polynomial.map_map, bivarEvalX_def]; congr 1; ext <;> simp
  have hR_eval := sum_omega_div_chi_deriv_eq_abelPolyR D hχ hn θ f₁ (Polynomial.evalRingHom x₀) S
    id (fun _ _ _ _ h ↦ h) hsplit_eval
  have hθ_ev : ∀ z, (θ.map ((Polynomial.evalRingHom x₀).comp
      (Polynomial.mapRingHom (algebraMap A L)))).eval z = θ.aevalAeval x₀ z := fun z ↦ by
    rw [← eval_bivarEvalX, bivarEvalX_def]; congr 2; ext <;> simp
  have hK_ev : ∀ Q : K[X][Y], ((bivarMap L Q).map (Polynomial.evalRingHom x₀)).eval y₀ =
      Q.aevalAeval x₀ y₀ := fun Q ↦ by
    rw [bivarMap_def, Polynomial.map_map, ← eval_bivarEvalX, bivarEvalX_def]; congr 2; ext <;> simp
  have hR_single : (abelPolyR D χ θ f₁).eval x₀ =
      (f₁.aevalAeval x₀ y₀ / χ.derivative.aevalAeval x₀ y₀) *
        ((PaperLib.Derivation.mapCoeffsPoly D
          ((abelResultant χ θ).map (algebraMap A L))).eval x₀) := by
    change (Polynomial.evalRingHom x₀) (abelPolyR D χ θ f₁) = _
    rw [← hR_eval]; dsimp only [id]
    rw [Finset.sum_eq_single_of_mem y₀ hy₀S fun y hy hne ↦ by
      simp_rw [hθ_ev]; rw [hErase0 y hy hne, mul_zero, zero_mul, zero_div]]
    have hδ_ev : ((deltaBivariate D θ).map (Polynomial.evalRingHom x₀)).eval y₀ =
        (deltaBivariate D θ).evalEval x₀ y₀ := by
      rw [← coe_aevalAeval_eq_evalEval, ← eval_bivarEvalX, bivarEvalX_def]; congr 2
    simp_rw [hθ_ev]; rw [hdr_eval, hK_ev f₁, hK_ev χ.derivative, hδ_ev]; ring
  let denL := f₂.map (algebraMap K L) * F₀.map (algebraMap K L) * FL
  have hden_ev0 : denL.eval x₀ = 0 := by simp [denL, hFL0]
  have hden_der : denL.derivative.eval x₀ =
      Polynomial.aeval x₀ f₂ * Polynomial.aeval x₀ F₀ * FL.derivative.eval x₀ := by
    dsimp only [denL]
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hFL0, mul_zero, zero_add, eval_mul,
      Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap]
  rw [abelRatFuncS_def, ratFuncResAt_polynomial_div_of_simple_root _ hden_ev0
    (hden_der ▸ mul_ne_zero (mul_ne_zero hf₂x hF₀x) hF'x), hden_der, hR_single,
    dx_eq_neg_delta_resultant_div D hfact hxF hF₀x hF'x]
  dsimp only [FL] at hF'x ⊢; field_simp

/-- **Abel's Modern Differential Formula for $dv$**: when $F$ and $F'$ have no common factors, the
differential sum $\sum_{i \in I} f(x_i, y_i) \, D x_i$ over all transcendental solutions of
$\chi(x, y) = \theta(x, y) = 0$ equals $\sum_{\beta \in B} \mathrm{res}_\beta(S_D) - \Pi(S_D)$,
where $B$ is the root set of $f_2(x) F_0(x)$. -/
theorem abel_formula_dv {K A L : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [DecidableEq L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0)
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {ι : Type*} (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      (∑ β ∈ ((f₂ * F₀).map (algebraMap K L)).roots.toFinset,
        ratFuncResAt β (abelRatFuncS D χ θ f₁ f₂ F₀ F)) -
      ratFuncPi (abelRatFuncS D χ θ f₁ f₂ F₀ F) := by
  let FL := F.map (algebraMap A L); let θ₁L := (f₂ * F₀).map (algebraMap K L)
  have hFL_ne : FL ≠ 0 := fun h0 ↦
    not_isCoprime_zero_zero (by dsimp only [FL] at h0; simpa [h0] using hcop)
  have hθ₁L_ne : θ₁L ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)
  let B := θ₁L.roots.toFinset; let Xset := FL.roots.toFinset
  have hdisj : Disjoint B Xset := Finset.disjoint_left.mpr fun β hβB hβX ↦ by
    have hβ_root : Polynomial.aeval β (f₂ * F₀) = 0 := by
      have h1 := (mem_roots hθ₁L_ne).mp (Multiset.mem_toFinset.mp hβB)
      dsimp only [θ₁L, IsRoot] at h1; rwa [Polynomial.eval_map_algebraMap] at h1
    have hβ_F : Polynomial.aeval β F = 0 := by
      have h2 := (mem_roots hFL_ne).mp (Multiset.mem_toFinset.mp hβX)
      dsimp only [FL, IsRoot] at h2; rwa [Polynomial.eval_map_algebraMap] at h2
    exact aeval_ne_zero_of_transcendental (hF_tr β hβ_F) (mul_ne_zero hf₂ hF₀) hβ_root
  have hsum_I : ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      -∑ x₀ ∈ Xset, ratFuncResAt x₀ (abelRatFuncS D χ θ f₁ f₂ F₀ F) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ ↦ x i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hx_eq ↦ ?_)
      (fun x₀ hx₀ ↦ ?_) (fun i hi ↦ ?_)
    · have hxF := ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 (x i)).mpr
        ⟨(hsolI i hi).1, y i, (hsolI i hi).2⟩
      exact Multiset.mem_toFinset.mpr ((mem_roots hFL_ne).mpr
        (by dsimp only [FL, IsRoot]; rwa [Polynomial.eval_map_algebraMap]))
    · have hxF := ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 (x i₁)).mpr
        ⟨(hsolI i₁ hi₁).1, y i₁, (hsolI i₁ hi₁).2⟩
      have huniq := unique_y_of_coprime hχ hn hdiscr hF₀ hfact hF_tr hcop hxF
      exact hinjI hi₁ hi₂ (Prod.ext hx_eq
        (huniq.unique (hsolI i₁ hi₁).2 ⟨hx_eq ▸ (hsolI i₂ hi₂).2.1, hx_eq ▸ (hsolI i₂ hi₂).2.2⟩))
    · have hxF : Polynomial.aeval x₀ F = 0 := by
        have h2 := (mem_roots hFL_ne).mp (Multiset.mem_toFinset.mp hx₀)
        dsimp only [FL, IsRoot] at h2; rwa [Polynomial.eval_map_algebraMap] at h2
      obtain ⟨htr, y₀, hyχ, hyθ⟩ :=
        ((aeval_abelResultant_factorization_iff hχ hF₀ hfact hF_tr).2 x₀).mp hxF
      obtain ⟨i, hi, hxi, _⟩ := hfullI x₀ y₀ htr hyχ hyθ; exact ⟨i, hi, hxi⟩
    · exact (term_eq_neg_residue_S D hχ hn hdiscr f₁ hf₂ hF₀ hfact hcop (hsolI i hi).1
        (hsolI i hi).2.1 (hsolI i hi).2.2).2.2.2
  have hS_eq : abelRatFuncS D χ θ f₁ f₂ F₀ F =
      algebraMap L[X] (RatFunc L) (abelPolyR D χ θ f₁) /
        algebraMap L[X] (RatFunc L) (θ₁L * FL) := by
    rw [abelRatFuncS_def]; dsimp only [θ₁L, FL]; rw [Polynomial.map_mul]
  have hroots_union : ∀ z : L, (θ₁L * FL).IsRoot z → z ∈ B ∪ Xset := fun z hz ↦ by
    rw [IsRoot.def, eval_mul, mul_eq_zero] at hz
    exact hz.elim
      (fun h1 ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hθ₁L_ne).mpr h1)))
      (fun h2 ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hFL_ne).mpr h2)))
  have hgrt := sum_ratFuncResAt_div_eq_ratFuncPi_of_splits (abelPolyR D χ θ f₁)
    (mul_ne_zero hθ₁L_ne hFL_ne) (IsAlgClosed.splits _) hroots_union
  rw [← hS_eq, Finset.sum_union hdisj] at hgrt; rw [hsum_I]; linear_combination -hgrt

/-- Bundled differential $1$-form version of `abel_formula_dv` in `σ →₀ L` for a finite family of
$K$-derivations $(D_s)_{s \in \sigma}$. -/
theorem abel_formula_dv_finsupp {K A L σ : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [DecidableEq L] [Finite σ] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (D : σ → Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0)
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {ι : Type*} (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) •
      Finsupp.equivFunOnFinite.symm (fun s ↦ D s (x i)) =
      Finsupp.equivFunOnFinite.symm fun s ↦
        (∑ β ∈ ((f₂ * F₀).map (algebraMap K L)).roots.toFinset,
          ratFuncResAt β (abelRatFuncS (D s) χ θ f₁ f₂ F₀ F)) -
        ratFuncPi (abelRatFuncS (D s) χ θ f₁ f₂ F₀ F) := by
  ext s
  rw [← Finsupp.lapply_apply (R := L) s, ← Finsupp.lapply_apply (R := L) s, map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul]
  exact abel_formula_dv (D s) hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI

/-- Universal Kähler-differential $1$-form version of `abel_formula_dv` in `Ω[L⁄K]` relative to an
$L$-basis $b$ of `KaehlerDifferential K L`. -/
theorem abel_formula_dv_kaehler {K A L σ : Type*} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [DecidableEq L] [Fintype σ] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    (b : Module.Basis σ L (KaehlerDifferential K L)) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    {ι : Type*} (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    ∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) •
      KaehlerDifferential.D K L (x i) =
      ∑ s : σ, ((∑ β ∈ ((f₂ * F₀).map (algebraMap K L)).roots.toFinset,
          ratFuncResAt β
            (abelRatFuncS ((b.coord s).compDer (KaehlerDifferential.D K L)) χ θ f₁ f₂ F₀ F)) -
        ratFuncPi
          (abelRatFuncS ((b.coord s).compDer (KaehlerDifferential.D K L)) χ θ f₁ f₂ F₀ F)) •
        b s := by
  classical
  refine b.ext_elem fun s ↦ ?_
  rw [← b.coord_apply, ← b.coord_apply, map_sum, map_sum]
  conv_rhs =>
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [map_smul, smul_eq_mul]
  exact abel_formula_dv ((b.coord s).compDer (KaehlerDifferential.D K L)) hχ hn hdiscr f₁ hf₂ hF₀
    hfact hF_tr hcop I x y hinjI hsolI hfullI

/-- Partitioning the transcendental solution index set $I$ into disjoint subsets
$I_{\mathrm{indep}}$ and $I_{\mathrm{dep}}$ rewrites Abel's differential sum as
$\sum_{i \in I_{\mathrm{indep}}} f(x_i, y_i) D x_i = dv - \sum_{i \in I_{\mathrm{dep}}}
f(x_i, y_i) D x_i$, which reduces to $dv$ when $D x_i = 0$ for all $i \in I_{\mathrm{dep}}$. -/
theorem abel_relations_dv_specialization {K A L ι : Type*} [Field K] [CommRing A] [Field L]
    [IsAlgClosed L] [DecidableEq L] [DecidableEq ι] [Algebra K A] [Algebra K L] [Algebra A L]
    [IsScalarTower K A L] (D : Derivation K L L) {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]}
    (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
    (hF_tr : ∀ x₀ : L, Polynomial.aeval x₀ F = 0 → Transcendental K x₀)
    (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
    (I I_indep I_dep : Finset ι) (hpart : I = I_indep ∪ I_dep) (hdisj : Disjoint I_indep I_dep)
    (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
    (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
      θ.aevalAeval (x i) (y i) = 0)
    (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
      θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀) :
    let dv := (∑ β ∈ ((f₂ * F₀).map (algebraMap K L)).roots.toFinset,
        ratFuncResAt β (abelRatFuncS D χ θ f₁ f₂ F₀ F)) -
      ratFuncPi (abelRatFuncS D χ θ f₁ f₂ F₀ F)
    (∑ i ∈ I_indep, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      dv - ∑ i ∈ I_dep, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i)) ∧
    ((∀ i ∈ I_dep, D (x i) = 0) →
      ∑ i ∈ I_indep, (f₁.aevalAeval (x i) (y i) /
          (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) = dv) := by
  intro dv
  have hmain := abel_formula_dv D hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI
  change _ = dv at hmain; rw [hpart, Finset.sum_union hdisj] at hmain
  have hsplit : ∑ i ∈ I_indep, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) =
      dv - ∑ i ∈ I_dep, (f₁.aevalAeval (x i) (y i) /
        (Polynomial.aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D (x i) := by
    linear_combination hmain
  refine ⟨hsplit, fun hconst ↦ ?_⟩
  rw [hsplit, Finset.sum_eq_zero (fun i hi ↦ by rw [hconst i hi, mul_zero]), sub_zero]

end ModernDifferentialFormula

end Papers.arxiv_2410_03745
