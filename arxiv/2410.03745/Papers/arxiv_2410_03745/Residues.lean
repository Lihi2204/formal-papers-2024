module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Residue
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler

/-!
# Rational Function Residues, the Operator `Π`, and Partial Fraction Formulas

Residue calculus on `RatFunc K` and `K[X]` for David A. Cox, *Notes on Three Formulas of Abel*
(`arXiv:2410.03745v1`), covering Section 3.2 (`\label{resbetadef}`–`\label{BooleCor}`) and
Appendix A. Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped nonZeroDivisors

/-! ### Section 1: Finite Residues, Operator `Π`, and Residue at Infinity -/

section BasicResidues
variable {K : Type*} [Field K]

/-- The $(X - C \beta)$-adic place of `RatFunc K`. -/
abbrev ratFuncPlaceAt (β : K) : TauCeti.Place K (RatFunc K) :=
  TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C β)
private abbrev ιP {F : Type*} [Field F] : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
/-- $K$-linear finite residue map $g \mapsto \mathrm{res}_\beta(g)$ at $x = \beta$. -/
def ratFuncResAtLinear (β : K) : RatFunc K →ₗ[K] K :=
  (ratFuncPlaceAt β).residue (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
    (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β)
/-- Finite residue $\mathrm{res}_\beta(g)$ of $g \in K(x)$ at $x = \beta$. -/
def ratFuncResAt (β : K) (g : RatFunc K) : K := ratFuncResAtLinear β g
@[simp] theorem ratFuncResAtLinear_apply (β : K) (g : RatFunc K) :
    ratFuncResAtLinear β g = ratFuncResAt β g := (rfl)
/-- $\mathrm{res}_\beta(g)$ is the $(-1)$-st Laurent coefficient at $x = \beta$ in $x - \beta$. -/
theorem ratFuncResAt_def (β : K) (g : RatFunc K) :
    ratFuncResAt β g = (ratFuncPlaceAt β).laurentCoeff
      (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
      (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β) (-1) g := by
  rw [ratFuncResAt, ratFuncResAtLinear, TauCeti.Place.residue_apply,
    TauCeti.Place.laurentCoeff_apply]
@[simp] theorem ratFuncResAt_zero (β : K) : ratFuncResAt β 0 = 0 := (ratFuncResAtLinear β).map_zero
@[simp] theorem ratFuncResAt_add (β : K) (f g : RatFunc K) :
    ratFuncResAt β (f + g) = ratFuncResAt β f + ratFuncResAt β g := map_add _ f g
@[simp] theorem ratFuncResAt_neg (β : K) (g : RatFunc K) :
    ratFuncResAt β (-g) = -ratFuncResAt β g := map_neg (ratFuncResAtLinear β) g
@[simp] theorem ratFuncResAt_sub (β : K) (f g : RatFunc K) :
    ratFuncResAt β (f - g) = ratFuncResAt β f - ratFuncResAt β g := map_sub _ f g
@[simp] theorem ratFuncResAt_C_mul (β c : K) (g : RatFunc K) :
    ratFuncResAt β (RatFunc.C c * g) = c * ratFuncResAt β g := by
  rw [← RatFunc.smul_eq_C_mul, ratFuncResAt, (ratFuncResAtLinear β).map_smul, smul_eq_mul]; rfl
/-- Finite residue commutes with finite sums. -/
theorem ratFuncResAt_sum {ι : Type*} (β : K) (s : Finset ι) (f : ι → RatFunc K) :
    ratFuncResAt β (∑ i ∈ s, f i) = ∑ i ∈ s, ratFuncResAt β (f i) := map_sum _ f s
/-- Residue of an integer power $(x - \beta)^n$ at $x = \beta$. -/
theorem ratFuncResAt_zpow_X_sub_C (β : K) (n : ℤ) :
    ratFuncResAt β ((RatFunc.X - RatFunc.C β) ^ n) = if n = -1 then 1 else 0 :=
  TauCeti.Place.residue_zpow_uniformizer _ _ _ n
@[simp] theorem ratFuncResAt_inv_X_sub_C (β : K) :
    ratFuncResAt β (RatFunc.X - RatFunc.C β)⁻¹ = 1 := TauCeti.Place.residue_inv_uniformizer _ _ _
/-- Regularity at $x = \beta$ is equivalent to `g.denom.eval β ≠ 0`. -/
theorem mem_integers_adicOfIrreducible_X_sub_C_iff {β : K} {g : RatFunc K} :
    g ∈ (ratFuncPlaceAt β).integers ↔ g.denom.eval β ≠ 0 := by
  rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_adicOfIrreducible,
    TauCeti.Place.valuation_ofIrreducible_le_one_iff, dvd_iff_isRoot, IsRoot.def]
private theorem poly_mem_int (β : K) (P : K[X]) : ιP P ∈ (ratFuncPlaceAt β).integers := by
  rw [mem_integers_adicOfIrreducible_X_sub_C_iff]; simp
private theorem div_mem_int {β : K} (P : K[X]) {Q : K[X]} (hQ : Q.eval β ≠ 0) :
    ιP P / ιP Q ∈ (ratFuncPlaceAt β).integers :=
  mem_integers_adicOfIrreducible_X_sub_C_iff.mpr fun h0 ↦
    hQ (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd P Q) h0)
@[simp] theorem ratFuncResAt_algebraMap_polynomial (β : K) (P : K[X]) :
    ratFuncResAt β (algebraMap K[X] (RatFunc K) P) = 0 :=
  TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _ (poly_mem_int β P)
/-- A rational function regular at $\beta$ has residue zero at $\beta$. -/
theorem ratFuncResAt_eq_zero_of_mem_integers {β : K} {g : RatFunc K}
    (hg : g ∈ (ratFuncPlaceAt β).integers) : ratFuncResAt β g = 0 :=
  TauCeti.Place.residue_eq_zero_of_mem_integers _ _ _ hg
/-- If $Q(\beta) \neq 0$, then $P / Q$ has residue zero at $\beta$. -/
theorem ratFuncResAt_div_eq_zero {β : K} (P : K[X]) {Q : K[X]} (hQ : Q.eval β ≠ 0) :
    ratFuncResAt β (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = 0 :=
  ratFuncResAt_eq_zero_of_mem_integers (div_mem_int P hQ)

/-- $K$-linear operator $g \mapsto \Pi(g)$ extracting the coefficient of $1/x$ at $\infty$. -/
def ratFuncPiLinear : RatFunc K →ₗ[K] K :=
  (TauCeti.Place.infty K).laurentCoeff (TauCeti.Place.degree_infty K) TauCeti.Place.ord_infty_inv_X
    1
/-- Abel's operator $\Pi(g)$, the coefficient of $1/x$ in the expansion of $g$ at $x = \infty$. -/
def ratFuncPi (g : RatFunc K) : K := ratFuncPiLinear g
@[simp] theorem ratFuncPiLinear_apply (g : RatFunc K) : ratFuncPiLinear g = ratFuncPi g := (rfl)
/-- $\Pi(g)$ is the degree-$1$ Laurent coefficient of $g$ at $\infty$ in $x^{-1}$. -/
theorem ratFuncPi_def (g : RatFunc K) :
    ratFuncPi g = ((TauCeti.Place.infty K).laurentSeriesExpansion
      (TauCeti.Place.degree_infty K) TauCeti.Place.ord_infty_inv_X g).coeff 1 := by
  rw [ratFuncPi, ratFuncPiLinear, TauCeti.Place.laurentCoeff_apply]
@[simp] theorem ratFuncPi_zero : ratFuncPi (0 : RatFunc K) = 0 := ratFuncPiLinear.map_zero
@[simp] theorem ratFuncPi_add (f g : RatFunc K) :
    ratFuncPi (f + g) = ratFuncPi f + ratFuncPi g := map_add ratFuncPiLinear f g
@[simp] theorem ratFuncPi_neg (g : RatFunc K) : ratFuncPi (-g) = -ratFuncPi g := map_neg _ g
@[simp] theorem ratFuncPi_sub (f g : RatFunc K) :
    ratFuncPi (f - g) = ratFuncPi f - ratFuncPi g := map_sub ratFuncPiLinear f g
@[simp] theorem ratFuncPi_C_mul (c : K) (g : RatFunc K) :
    ratFuncPi (RatFunc.C c * g) = c * ratFuncPi g := by
  rw [← RatFunc.smul_eq_C_mul, ratFuncPi, ratFuncPiLinear.map_smul, smul_eq_mul]; rfl
/-- Abel's operator $\Pi$ commutes with finite sums. -/
theorem ratFuncPi_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) :
    ratFuncPi (∑ i ∈ s, f i) = ∑ i ∈ s, ratFuncPi (f i) := map_sum ratFuncPiLinear f s
@[simp] theorem ratFuncPi_inv_X : ratFuncPi (RatFunc.X⁻¹ : RatFunc K) = 1 := by
  rw [ratFuncPi_def, TauCeti.Place.laurentSeriesExpansion_uniformizer,
    HahnSeries.coeff_single_same]
/-- Residue $\mathrm{res}_\infty(g\,dx)$ of the differential form $g(x)\,dx$ at $x = \infty$. -/
def ratFuncResInfty (g : RatFunc K) : K :=
  TauCeti.repartitionDualComponent (TauCeti.ratFuncWeilDifferential K) (TauCeti.Place.infty K) g
private theorem res_infty_X_sq (g : RatFunc K) :
    (TauCeti.Place.infty K).residue (TauCeti.Place.degree_infty K) TauCeti.Place.ord_infty_inv_X
      (RatFunc.X ^ 2 * g) = ratFuncPi g := by
  have hX2 : (RatFunc.X : RatFunc K) ^ 2 = (RatFunc.X⁻¹) ^ (-2 : ℤ) := by simp [zpow_neg]
  rw [TauCeti.Place.residue_apply, hX2, map_mul,
    TauCeti.Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single_mul, one_mul,
    ratFuncPi_def]; congr 1
/-- For every $g \in \mathrm{RatFunc}\, K$, $\mathrm{res}_\infty(g\,dx) = -\Pi(g)$. -/
theorem ratFuncResInfty_eq_neg_ratFuncPi (g : RatFunc K) : ratFuncResInfty g = -ratFuncPi g := by
  rw [ratFuncResInfty, TauCeti.repartitionDualComponent_ratFuncWeilDifferential_infty,
    res_infty_X_sq]
@[simp] theorem ratFuncPi_algebraMap_polynomial (P : K[X]) :
    ratFuncPi (algebraMap K[X] (RatFunc K) P) = 0 := by
  have h := TauCeti.repartitionDualComponent_ratFuncWeilDifferential_algebraMap P
  change ratFuncResInfty _ = 0 at h; rwa [ratFuncResInfty_eq_neg_ratFuncPi, neg_eq_zero] at h
/-- If $\deg P + 2 \le \deg Q$ in `WithBot ℕ`, then $\Pi(P / Q) = 0$. -/
theorem ratFuncPi_div_eq_zero {P Q : K[X]} (hdeg : P.degree + 2 ≤ Q.degree) :
    ratFuncPi (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = 0 := by
  rcases eq_or_ne P 0 with rfl | hP; · simp
  have hQ : Q ≠ 0 := by
    rintro rfl; rw [degree_eq_natDegree hP, degree_zero] at hdeg; exact absurd hdeg (by simp)
  rw [degree_eq_natDegree hP, degree_eq_natDegree hQ] at hdeg
  have hndeg : P.natDegree + 2 ≤ Q.natDegree := by exact_mod_cast hdeg
  have hz0 := div_ne_zero (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ)
  have hmem : ιP P / ιP Q ∈ (TauCeti.Place.infty K).filtration 2 := by
    rw [(TauCeti.Place.infty K).mem_filtration_iff_le_ord hz0, TauCeti.Place.ord_infty,
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]; omega
  rw [ratFuncPi_def]
  exact (TauCeti.Place.infty K).coeff_laurentSeriesExpansion_eq_zero_of_mem_filtration
    (TauCeti.Place.degree_infty K) TauCeti.Place.ord_infty_inv_X hmem (by omega)
private theorem degree_add_two_le_mul {P R Q : K[X]} (hR : R ≠ 0) (hR1 : R.natDegree = 1)
    (hQ : Q ≠ 0) (hlt : P.degree < Q.degree) : P.degree + 2 ≤ (R * Q).degree := by
  rcases eq_or_ne P 0 with rfl | hP; · simp
  rw [degree_eq_natDegree hP, degree_eq_natDegree hQ] at hlt
  have hltN : P.natDegree < Q.natDegree := Nat.cast_lt.mp hlt
  rw [degree_eq_natDegree hP, degree_eq_natDegree (mul_ne_zero hR hQ), natDegree_mul hR hQ, hR1]
  exact_mod_cast (by omega : P.natDegree + 2 ≤ 1 + Q.natDegree)
/-- For $H \in K[X]$ of degree $m \ge 1$, $\Pi(x^{m - 1} / H(x)) = \mathrm{lc}(H)^{-1}$. -/
theorem ratFuncPi_pow_div {H : K[X]} (hm : 1 ≤ H.natDegree) :
    ratFuncPi ((RatFunc.X : RatFunc K) ^ (H.natDegree - 1) / algebraMap K[X] (RatFunc K) H) =
      H.leadingCoeff⁻¹ := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hm
  have ha0 := leadingCoeff_ne_zero.mpr hH0; have hHF := RatFunc.algebraMap_ne_zero hH0
  have hXF : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have haF : RatFunc.C H.leadingCoeff ≠ 0 := by simpa using ha0
  have hmap : ιP H.eraseLead = ιP H - RatFunc.C H.leadingCoeff * RatFunc.X ^ H.natDegree := by
    rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul, ← map_sub]; congr 1
    linear_combination eraseLead_add_C_mul_X_pow H
  have hm1 : (RatFunc.X : RatFunc K) ^ (H.natDegree - 1) * RatFunc.X = RatFunc.X ^ H.natDegree :=
    by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hdiff : (RatFunc.X : RatFunc K) ^ (H.natDegree - 1) / ιP H -
      RatFunc.C H.leadingCoeff⁻¹ * (RatFunc.X : RatFunc K)⁻¹ =
      ιP (-H.eraseLead) / ιP (C H.leadingCoeff * X * H) := by
    rw [map_neg, hmap, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp
    rw [hm1, sub_mul, mul_assoc, ← RatFunc.C.map_mul, one_div_mul_cancel ha0, map_one, mul_one]
    ring
  have hpi0 := hdiff ▸ ratFuncPi_div_eq_zero (degree_add_two_le_mul
    (mul_ne_zero (C_ne_zero.mpr ha0) X_ne_zero) (by rw [natDegree_C_mul ha0, natDegree_X]) hH0
    (by rw [degree_neg]; exact degree_eraseLead_lt hH0))
  rwa [ratFuncPi_sub, ratFuncPi_C_mul, ratFuncPi_inv_X, mul_one, sub_eq_zero] at hpi0
end BasicResidues

/-! ### Section 2: Rational Function Differentiation, Evaluation, and Residue Formulas -/

section ResidueFormulas
variable {K : Type*} [Field K]
private abbrev psexp (β : K) : (ratFuncPlaceAt β).integers →ₐ[K] PowerSeries K :=
  (ratFuncPlaceAt β).powerSeriesExpansion (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
    (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β)
/-- Formal $K$-derivation $d/dx$ on `RatFunc K` extending `Polynomial.derivative`. -/
def ratFuncDeriv : Derivation K (RatFunc K) (RatFunc K) :=
  ((TauCeti.kaehlerBasisRatFunc K).coord ()).compDer (KaehlerDifferential.D K (RatFunc K))
@[simp] theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc K) = 1 := by
  change ((TauCeti.kaehlerBasisRatFunc K).repr (KaehlerDifferential.D _ _ RatFunc.X)) () = 1
  rw [← TauCeti.kaehlerBasisRatFunc_apply K (), Module.Basis.repr_self, Finsupp.single_eq_same]
@[simp] theorem ratFuncDeriv_C (c : K) : ratFuncDeriv (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_eq_C]; exact ratFuncDeriv.map_algebraMap c
@[simp] theorem ratFuncDeriv_algebraMap_polynomial (P : K[X]) :
    ratFuncDeriv (algebraMap K[X] (RatFunc K) P) = algebraMap K[X] (RatFunc K) P.derivative := by
  have hext : ratFuncDeriv.compAlgebraMap K[X] = Polynomial.mkDerivation K (1 : RatFunc K) := by
    ext; simp
  simpa [Polynomial.mkDerivation_apply, Algebra.smul_def] using DFunLike.congr_fun hext P
/-- Quotient rule for `ratFuncDeriv` on `RatFunc K`. -/
theorem ratFuncDeriv_div (f g : RatFunc K) :
    ratFuncDeriv (f / g) = (ratFuncDeriv f * g - f * ratFuncDeriv g) / g ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg; · simp
  rw [ratFuncDeriv.leibniz_div f g]; simp only [smul_eq_mul]; field_simp
/-- Point evaluation of $g \in K(x)$ at $\beta \in K$ (`g.num.eval β / g.denom.eval β`). -/
def ratFuncEvalAt (β : K) (g : RatFunc K) : K := g.eval (RingHom.id K) β
/-- `ratFuncEvalAt β g` evaluates the reduced numerator divided by the reduced denominator. -/
theorem ratFuncEvalAt_def (β : K) (g : RatFunc K) :
    ratFuncEvalAt β g = g.num.eval β / g.denom.eval β := by simp [ratFuncEvalAt, RatFunc.eval]
@[simp] theorem ratFuncEvalAt_X (β : K) : ratFuncEvalAt β RatFunc.X = β := by simp [ratFuncEvalAt]
@[simp] theorem ratFuncEvalAt_C (β c : K) : ratFuncEvalAt β (RatFunc.C c) = c := by
  simp [ratFuncEvalAt]
@[simp] theorem ratFuncEvalAt_algebraMap_polynomial (β : K) (P : K[X]) :
    ratFuncEvalAt β (algebraMap K[X] (RatFunc K) P) = P.eval β := by simp [ratFuncEvalAt]
/-- If $Q(\beta) \neq 0$, then `ratFuncEvalAt β (P / Q) = P.eval β / Q.eval β`. -/
theorem ratFuncEvalAt_div {β : K} (P : K[X]) {Q : K[X]} (hQ : Q.eval β ≠ 0) :
    ratFuncEvalAt β (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      P.eval β / Q.eval β := by
  have hgd := mem_integers_adicOfIrreducible_X_sub_C_iff.mp (div_mem_int P hQ)
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ eval_zero
  have heval := congrArg (eval β) ((RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr
    (rfl : ιP P / ιP Q = _))
  simp only [eval_mul] at heval; rw [ratFuncEvalAt_def, div_eq_div_iff hgd hQ]
  linear_combination heval

private def polyInt (β : K) (P : K[X]) : (ratFuncPlaceAt β).integers := ⟨ιP P, poly_mem_int β P⟩
private theorem psexp_polyInt (β : K) (P : K[X]) :
    psexp β (polyInt β P) = ((P.taylor β : K[X]) : PowerSeries K) := by
  let φ : K[X] →ₐ[K] PowerSeries K := (psexp β).comp
    { toFun := polyInt β, map_one' := by ext; simp [polyInt]
      map_mul' := fun _ _ ↦ by ext; simp [polyInt], map_zero' := by ext; simp [polyInt]
      map_add' := fun _ _ ↦ by ext; simp [polyInt], commutes' := fun _ ↦ by ext; simp [polyInt] }
  have hφψ : φ = (Polynomial.coeToPowerSeries.algHom K).comp (Polynomial.taylorAlgHom β) := by
    apply Polynomial.algHom_ext; change psexp β (polyInt β X) =
      PowerSeries.map (algebraMap K K) (((taylor β X : K[X]) : PowerSeries K))
    have hX : polyInt β X = ⟨RatFunc.X - RatFunc.C β,
        (ratFuncPlaceAt β).mem_integers_iff_ord_nonneg.mpr
          (by rw [TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self]; omega)⟩ +
        algebraMap K _ β := by ext; simp [polyInt, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    rw [hX, map_add, TauCeti.Place.powerSeriesExpansion_uniformizer, AlgHom.commutes, taylor_X,
      Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]; ext n; simp
  exact (DFunLike.congr_fun hφψ P).trans (by ext n; simp)
private theorem constantCoeff_psexp (β : K) {g : RatFunc K} (hg : g ∈ (ratFuncPlaceAt β).integers) :
    PowerSeries.constantCoeff (psexp β ⟨g, hg⟩) = ratFuncEvalAt β g := by
  have hmul : (⟨g, hg⟩ : (ratFuncPlaceAt β).integers) * polyInt β g.denom = polyInt β g.num :=
    Subtype.ext ((div_eq_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)).mp
      (RatFunc.num_div_denom g)).symm
  have hc := congrArg (fun x ↦ PowerSeries.constantCoeff (psexp β x)) hmul
  rw [map_mul, map_mul, psexp_polyInt, psexp_polyInt, Polynomial.constantCoeff_coe,
    Polynomial.constantCoeff_coe, taylor_coeff_zero, taylor_coeff_zero] at hc
  rwa [ratFuncEvalAt_def, eq_div_iff (mem_integers_adicOfIrreducible_X_sub_C_iff.mp hg)]
/-- For $g$ regular at $\beta$, `ratFuncEvalAt β g` is the $0$-th Laurent coefficient. -/
theorem ratFuncEvalAt_eq_laurentCoeff_zero {β : K} {g : RatFunc K}
    (hg : g ∈ (ratFuncPlaceAt β).integers) :
    ratFuncEvalAt β g = (ratFuncPlaceAt β).laurentCoeff
      (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
      (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β) 0 g := by
  rw [← constantCoeff_psexp β hg, TauCeti.Place.laurentCoeff_apply,
    (ratFuncPlaceAt β).laurentSeriesExpansion_coe _ _ ⟨g, hg⟩,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff]
private theorem deriv_mem_int {β : K} {g : RatFunc K} (hg : g ∈ (ratFuncPlaceAt β).integers) :
    ratFuncDeriv g ∈ (ratFuncPlaceAt β).integers := by
  have hgd : ratFuncDeriv g = ιP (g.num.derivative * g.denom - g.num * g.denom.derivative) /
      ιP (g.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom g]
    rw [ratFuncDeriv_div, ratFuncDeriv_algebraMap_polynomial, ratFuncDeriv_algebraMap_polynomial,
      map_sub, map_mul, map_mul, map_pow]
  exact hgd ▸ div_mem_int _
    (by simp [pow_ne_zero 2 (mem_integers_adicOfIrreducible_X_sub_C_iff.mp hg)])
private theorem psexp_ratFuncDeriv {β : K} {g : RatFunc K} (hg : g ∈ (ratFuncPlaceAt β).integers) :
    psexp β ⟨ratFuncDeriv g, deriv_mem_int hg⟩ = PowerSeries.derivative (psexp β ⟨g, hg⟩) := by
  have hpoly : ∀ P : K[X], PowerSeries.derivative (psexp β (polyInt β P)) =
      psexp β (polyInt β P.derivative) := fun P ↦ by
    rw [psexp_polyInt, psexp_polyInt, PowerSeries.derivative_coe]; congr 1
    rw [taylor_apply, taylor_apply, derivative_comp]; simp
  have hgD : (⟨g, hg⟩ : (ratFuncPlaceAt β).integers) * polyInt β g.denom = polyInt β g.num :=
    Subtype.ext ((div_eq_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)).mp
      (RatFunc.num_div_denom g)).symm
  have hd_eq : (⟨ratFuncDeriv g, deriv_mem_int hg⟩ : (ratFuncPlaceAt β).integers) *
      polyInt β g.denom ^ 2 = polyInt β g.num.derivative * polyInt β g.denom -
        polyInt β g.num * polyInt β g.denom.derivative := by
    ext; change ratFuncDeriv g * (ιP g.denom) ^ 2 = _
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom g]
    rw [ratFuncDeriv_div, ratFuncDeriv_algebraMap_polynomial, ratFuncDeriv_algebraMap_polynomial,
      div_mul_cancel₀ _ (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero g.denom_ne_zero))]; rfl
  have hι_mul : psexp β ⟨g, hg⟩ * psexp β (polyInt β g.denom) = psexp β (polyInt β g.num) := by
    rw [← map_mul, hgD]
  have hleib := PowerSeries.derivative.leibniz (psexp β ⟨g, hg⟩) (psexp β (polyInt β g.denom))
  rw [hι_mul, hpoly g.num, hpoly g.denom] at hleib; simp only [smul_eq_mul] at hleib
  have hlhs := congrArg (psexp β) hd_eq; simp only [map_mul, map_pow, map_sub] at hlhs
  have hunitD : IsUnit (psexp β (polyInt β g.denom)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_psexp, polyInt,
      ratFuncEvalAt_algebraMap_polynomial]
    exact Ne.isUnit (mem_integers_adicOfIrreducible_X_sub_C_iff.mp hg)
  exact (hunitD.pow 2).mul_right_cancel (by linear_combination hlhs +
    (psexp β (polyInt β g.denom)) * hleib + (psexp β (polyInt β g.denom.derivative)) * hι_mul)
private theorem iter_deriv_mem (n : ℕ) {β : K} {g : RatFunc K}
    (hg : g ∈ (ratFuncPlaceAt β).integers) : ratFuncDeriv^[n] g ∈ (ratFuncPlaceAt β).integers := by
  induction n generalizing g with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (deriv_mem_int hg)
private theorem psexp_iter_deriv (n : ℕ) {β : K} {g : RatFunc K}
    (hg : g ∈ (ratFuncPlaceAt β).integers) : psexp β ⟨ratFuncDeriv^[n] g, iter_deriv_mem n hg⟩ =
      ((PowerSeries.derivative : Derivation K (PowerSeries K) (PowerSeries K))^[n])
        (psexp β ⟨g, hg⟩) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]; rw [ih (deriv_mem_int hg), psexp_ratFuncDeriv hg]
/-- Higher-order residue formula in characteristic zero when $(x - \beta)^\nu g(x)$ is regular. -/
theorem ratFuncResAt_eq_iteratedDeriv [CharZero K] {β : K} {ν : ℕ} (hν : 1 ≤ ν) {g : RatFunc K}
    (hg : (RatFunc.X - RatFunc.C β) ^ ν * g ∈ (ratFuncPlaceAt β).integers) :
    ratFuncResAt β g = (((ν - 1).factorial : K)⁻¹) *
      ratFuncEvalAt β ((ratFuncDeriv^[ν - 1]) ((RatFunc.X - RatFunc.C β) ^ ν * g)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ν = n + 1 := ⟨ν - 1, (Nat.sub_add_cancel hν).symm⟩
  simp only [Nat.add_sub_cancel]; rw [ratFuncResAt, ratFuncResAtLinear,
    TauCeti.Place.residue_eq_coeff_powerSeriesExpansion _ _ _ n hg]
  have hiter := PowerSeries.constantCoeff_iterate_derivative
    (psexp β ⟨(RatFunc.X - RatFunc.C β) ^ (n + 1) * g, hg⟩) n
  rw [← psexp_iter_deriv n hg, constantCoeff_psexp β (iter_deriv_mem n hg)] at hiter
  change (PowerSeries.coeff n) (psexp β ⟨(RatFunc.X - RatFunc.C β) ^ (n + 1) * g, hg⟩) = _
  rw [hiter, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
/-- Simple-pole residue formula $\mathrm{res}_\beta(g / h) = g(\beta) / h'(\beta)$. -/
theorem ratFuncResAt_div_of_simple_root {β : K} {g : RatFunc K} {h : K[X]}
    (hg : g ∈ (ratFuncPlaceAt β).integers) (hh0 : h.eval β = 0) (hh' : h.derivative.eval β ≠ 0) :
    ratFuncResAt β (g / algebraMap K[X] (RatFunc K) h) =
      ratFuncEvalAt β g / h.derivative.eval β := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hh0
  have hderiv : h.derivative.eval β = q.eval β := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hqβ := hderiv ▸ hh'; have hgd := mem_integers_adicOfIrreducible_X_sub_C_iff.mp hg
  have hXβ : (RatFunc.X - RatFunc.C β : RatFunc K) ≠ 0 := TauCeti.RatFunc.X_sub_C_ne_zero β
  have hprod : (RatFunc.X - RatFunc.C β) ^ 1 * (g / ιP h) = ιP g.num / ιP (g.denom * q) := by
    conv_lhs => arg 2; arg 1; rw [← RatFunc.num_div_denom g]
    rw [pow_one, hq, map_mul, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    field_simp
  have hprod_int := hprod ▸ div_mem_int g.num (by rw [eval_mul]; exact mul_ne_zero hgd hqβ)
  rw [ratFuncResAt, ratFuncResAtLinear,
    TauCeti.Place.residue_eq_coeff_powerSeriesExpansion _ _ _ 0 hprod_int,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_psexp β hprod_int, hprod,
    ratFuncEvalAt_div g.num (by rw [eval_mul]; exact mul_ne_zero hgd hqβ), eval_mul, ← div_div,
    ← ratFuncEvalAt_def, hderiv]
/-- Simple-pole residue formula for $p / h$ when $\beta$ is a simple root of $h$. -/
theorem ratFuncResAt_polynomial_div_of_simple_root {β : K} (p : K[X]) {h : K[X]}
    (hh0 : h.eval β = 0) (hh' : h.derivative.eval β ≠ 0) :
    ratFuncResAt β (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) h) =
      p.eval β / h.derivative.eval β := by
  rw [ratFuncResAt_div_of_simple_root (poly_mem_int β p) hh0 hh',
    ratFuncEvalAt_algebraMap_polynomial]
end ResidueFormulas

/-! ### Section 3: Global Residue Theorem on `ℙ¹` and Euler–Lagrange Identities -/

section GlobalResidue
variable {K : Type*} [Field K]
/-- Residue sum equals $\Pi(\varphi)$ when `φ.denom` splits over $K$ with all roots in $S$. -/
theorem sum_ratFuncResAt_eq_ratFuncPi_of_splits {φ : RatFunc K} {S : Finset K}
    (hsplit : φ.denom.Splits) (hS : ∀ β, φ.denom.IsRoot β → β ∈ S) :
    ∑ β ∈ S, ratFuncResAt β φ = ratFuncPi φ := by
  have hz : ∀ P : TauCeti.Place K (RatFunc K), P.degree ≠ 1 → φ ∈ P.integers := fun P hP ↦ by
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd (TauCeti.Place.degree_infty K) hP
    · rw [TauCeti.Place.degree_adicOfIrreducible] at hP
      rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_adicOfIrreducible,
        TauCeti.Place.valuation_ofIrreducible_le_one_iff]; rintro ⟨r, hr⟩
      exact hP (((splits_mul hq.ne_zero (right_ne_zero_of_mul (hr ▸ φ.denom_ne_zero))).mp
        (hr ▸ hsplit)).1.natDegree_eq_one_of_irreducible hq)
  have hsum := TauCeti.finsum_residue_adicOfIrreducible_X_sub_C hz; rw [res_infty_X_sq] at hsum
  have hsupp : Function.support (fun β ↦ ratFuncResAt β φ) ⊆ (S : Set K) := fun β hβ ↦
    by_contra fun hmem ↦ hβ (ratFuncResAt_eq_zero_of_mem_integers
      (mem_integers_adicOfIrreducible_X_sub_C_iff.mpr fun h0 ↦ hmem (hS β h0)))
  exact (finsum_eq_sum_of_support_subset _ hsupp).symm.trans hsum
private theorem denom_div_splits (P : K[X]) {Q : K[X]} {S : Finset K} (hQ : Q ≠ 0)
    (hsplit : Q.Splits) (hS : ∀ β, Q.IsRoot β → β ∈ S) :
    (ιP P / ιP Q).denom.Splits ∧ ∀ β, (ιP P / ιP Q).denom.IsRoot β → β ∈ S := by
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd P Q
  exact ⟨((splits_mul (ιP P / ιP Q).denom_ne_zero (right_ne_zero_of_mul (hr ▸ hQ))).mp
    (hr ▸ hsplit)).1,
    fun β hβ ↦ hS β (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd P Q) hβ)⟩
/-- Residue sum equals $\Pi(P / Q)$ when $Q \neq 0$ splits over $K$ with all roots in $S$. -/
theorem sum_ratFuncResAt_div_eq_ratFuncPi_of_splits (P : K[X]) {Q : K[X]} {S : Finset K}
    (hQ : Q ≠ 0) (hsplit : Q.Splits) (hS : ∀ β, Q.IsRoot β → β ∈ S) :
    ∑ β ∈ S, ratFuncResAt β (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      ratFuncPi (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) :=
  let ⟨hd, hr⟩ := denom_div_splits P hQ hsplit hS; sum_ratFuncResAt_eq_ratFuncPi_of_splits hd hr
/-- Global Residue Theorem on $\mathbb{P}^1$ over an algebraically closed field $K$. -/
theorem global_residue_theorem_ratFunc [IsAlgClosed K] (φ : RatFunc K) :
    (∑ᶠ β : K, ratFuncResAt β φ) + ratFuncResInfty φ = 0 := by
  have h := TauCeti.finsum_residue_adicOfIrreducible_X_sub_C_of_isAlgClosed φ
  rw [res_infty_X_sq] at h; change (∑ᶠ β : K, ratFuncResAt β φ) = _ at h
  rw [h, ratFuncResInfty_eq_neg_ratFuncPi, add_neg_cancel]
/-- Finite-set Global Residue Theorem over an algebraically closed field $K$. -/
theorem global_residue_theorem_ratFunc_finset [IsAlgClosed K] {φ : RatFunc K} {S : Finset K}
    (hS : ∀ β, φ.denom.IsRoot β → β ∈ S) : ∑ β ∈ S, ratFuncResAt β φ = ratFuncPi φ :=
  sum_ratFuncResAt_eq_ratFuncPi_of_splits (IsAlgClosed.splits φ.denom) hS
private theorem eval_deriv_prod {F : K[X]} {c : K} {S : Finset K} (hc : c ≠ 0)
    (hF : F = C c * ∏ x ∈ S, (X - C x)) : F ≠ 0 ∧ F.Splits ∧ (∀ β, F.IsRoot β → β ∈ S) ∧
      ∀ x ∈ S, F.eval x = 0 ∧ F.derivative.eval x ≠ 0 := by
  classical
  have hF0 : F ≠ 0 := hF ▸ mul_ne_zero (C_ne_zero.mpr hc)
    (Finset.prod_ne_zero_iff.mpr fun x _ ↦ X_sub_C_ne_zero x)
  have hsplit : F.Splits := hF ▸ (Splits.C c).mul (Splits.prod fun x _ ↦ Splits.X_sub_C x)
  have hroots : ∀ β, F.IsRoot β → β ∈ S := fun β hβ ↦ by
    rw [IsRoot.def, hF, eval_mul, eval_C, eval_prod, mul_eq_zero] at hβ
    obtain ⟨x, hxS, hx0⟩ := Finset.prod_eq_zero_iff.mp (hβ.resolve_left hc)
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hx0; exact hx0 ▸ hxS
  refine ⟨hF0, hsplit, hroots, fun x hx ↦ ?_⟩
  have hfac : F = (X - C x) * (C c * ∏ y ∈ S.erase x, (X - C y)) := by
    rw [hF, ← Finset.mul_prod_erase S _ hx]; ring
  refine ⟨by rw [hfac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul], ?_⟩
  simp only [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun y hy ↦ by
    simp [sub_ne_zero, (Finset.ne_of_mem_erase hy).symm])
/-- First Euler–Lagrange identity: $\sum_{x \in S} x^{m - 1} / H'(x) = \mathrm{lc}(H)^{-1}$. -/
theorem boole_corollary_pow {H : K[X]} {S : Finset K} (hm : 1 ≤ H.natDegree)
    (hH : H = C H.leadingCoeff * ∏ x ∈ S, (X - C x)) :
    ∑ x ∈ S, x ^ (H.natDegree - 1) / H.derivative.eval x = H.leadingCoeff⁻¹ := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨_, hsplit, hroots, hsimple⟩ := eval_deriv_prod (leadingCoeff_ne_zero.mpr hH0) hH
  have hgrt := sum_ratFuncResAt_div_eq_ratFuncPi_of_splits (X ^ (H.natDegree - 1)) hH0 hsplit hroots
  rw [map_pow, RatFunc.algebraMap_X, ratFuncPi_pow_div hm] at hgrt; rw [← hgrt]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simpa [eval_pow, eval_X, RatFunc.algebraMap_X] using
    (ratFuncResAt_polynomial_div_of_simple_root (X ^ (H.natDegree - 1))
      (hsimple x hx).1 (hsimple x hx).2).symm
/-- Second Euler–Lagrange identity when $\deg H_1 + 2 \le \deg H$ in `WithBot ℕ`. -/
theorem boole_corollary_deg_le {H H₁ : K[X]} {S : Finset K} (hm : 1 ≤ H.natDegree)
    (hH : H = C H.leadingCoeff * ∏ x ∈ S, (X - C x)) (hdeg : H₁.degree + 2 ≤ H.degree) :
    ∑ x ∈ S, H₁.eval x / H.derivative.eval x = 0 := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨_, hsplit, hroots, hsimple⟩ := eval_deriv_prod (leadingCoeff_ne_zero.mpr hH0) hH
  have hgrt := sum_ratFuncResAt_div_eq_ratFuncPi_of_splits H₁ hH0 hsplit hroots
  rw [ratFuncPi_div_eq_zero hdeg] at hgrt; rw [← hgrt]
  exact Finset.sum_congr rfl fun x hx ↦
    (ratFuncResAt_polynomial_div_of_simple_root H₁ (hsimple x hx).1 (hsimple x hx).2).symm
end GlobalResidue

/-! ### Section 4: Rational Function Formulas, Partial Fractions, and Boole's Operator -/

section AppendixA
variable {K : Type*} [Field K]
/-- Coefficient-field extension `RatFunc K →ₐ[K] RatFunc L` fixing the indeterminate $X$. -/
def ratFuncBaseChange (L : Type*) [Field L] [Algebra K L] : RatFunc K →ₐ[K] RatFunc L :=
  RatFunc.mapAlgHom (Polynomial.mapAlgHom (Algebra.ofId K L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap K L).injective))
@[simp] theorem ratFuncBaseChange_algebraMap_polynomial (L : Type*) [Field L] [Algebra K L]
    (P : K[X]) : ratFuncBaseChange L (algebraMap K[X] (RatFunc K) P) =
      algebraMap L[X] (RatFunc L) (P.map (algebraMap K L)) := by
  simpa [ratFuncBaseChange, RatFunc.coe_mapAlgHom_eq_coe_map] using
    RatFunc.map_apply_div (Polynomial.mapAlgHom (Algebra.ofId K L)) _ P 1
@[simp] theorem ratFuncBaseChange_X (L : Type*) [Field L] [Algebra K L] :
    ratFuncBaseChange L (RatFunc.X : RatFunc K) = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncBaseChange_algebraMap_polynomial, Polynomial.map_X,
    RatFunc.algebraMap_X]
@[simp] theorem ratFuncBaseChange_C (L : Type*) [Field L] [Algebra K L] (c : K) :
    ratFuncBaseChange L (RatFunc.C c) = RatFunc.C (algebraMap K L c) := by
  rw [← RatFunc.algebraMap_C, ratFuncBaseChange_algebraMap_polynomial, Polynomial.map_C,
    RatFunc.algebraMap_C]
private theorem eval_map_C_X (P : K[X]) : (P.map RatFunc.C).eval (RatFunc.X : RatFunc K) = ιP P :=
  by rw [eval_map, ← RatFunc.algebraMap_eq_C, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]
private theorem pi_div_sub_zero {P Q : K[X]} (hQ : Q ≠ 0) (hdeg : P.degree < Q.degree) (a : K) :
    ratFuncPi ((ιP P / ιP Q) / (RatFunc.C a - RatFunc.X)) = 0 := by
  have h1 : (C a - X : K[X]) = -(X - C a) := by ring
  rw [div_div, mul_comm, show (RatFunc.C a - RatFunc.X) * ιP Q = ιP ((C a - X) * Q) by simp]
  exact ratFuncPi_div_eq_zero (degree_add_two_le_mul (h1 ▸ neg_ne_zero.mpr (X_sub_C_ne_zero a))
    (by rw [h1, natDegree_neg, natDegree_X_sub_C]) hQ hdeg)
/-- Rational-function evaluation via finite residues and $\Pi$ when `φ.denom` splits. -/
theorem ratFuncEvalAt_eq_sum_res_sub_pi_of_splits (φ : RatFunc K) {B : Finset K}
    (hsplit : φ.denom.Splits) (hB : ∀ β, φ.denom.IsRoot β → β ∈ B) {a : K} (ha : a ∉ B) :
    ratFuncEvalAt a φ = (∑ β ∈ B, ratFuncResAt β (φ / (RatFunc.C a - RatFunc.X))) -
      ratFuncPi (φ / (RatFunc.C a - RatFunc.X)) := by
  classical
  let ψ : RatFunc K := φ / (RatFunc.C a - RatFunc.X)
  have hψ_eq : ψ = ιP (-φ.num) / ιP ((X - C a) * φ.denom) := by
    dsimp only [ψ]; conv_lhs => rw [← RatFunc.num_div_denom φ]
    rw [show RatFunc.C a - RatFunc.X = -(RatFunc.X - RatFunc.C a) from (neg_sub _ _).symm,
      div_neg, div_div, mul_comm, ← neg_div, map_neg, map_mul, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
  have hQroots : ∀ β, ((X - C a) * φ.denom).IsRoot β → β ∈ insert a B := fun β hβ ↦ by
    rw [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hβ
    exact hβ.elim (fun h ↦ Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h)))
      (fun h ↦ Finset.mem_insert_of_mem (hB β h))
  have hgrt := sum_ratFuncResAt_div_eq_ratFuncPi_of_splits (-φ.num)
    (mul_ne_zero (X_sub_C_ne_zero a) φ.denom_ne_zero) ((Splits.X_sub_C a).mul hsplit) hQroots
  rw [← hψ_eq, Finset.sum_insert ha] at hgrt
  have hder : (C a - X : K[X]).derivative.eval a = -1 := by simp
  have hresa : ratFuncResAt a ψ = -ratFuncEvalAt a φ := by
    rw [show ψ = φ / ιP (C a - X) by simp [ψ], ratFuncResAt_div_of_simple_root
      (mem_integers_adicOfIrreducible_X_sub_C_iff.mpr fun h0 ↦ ha (hB a h0)) (by simp)
      (by rw [hder]; exact neg_ne_zero.mpr one_ne_zero), hder, div_neg, div_one]
  rw [hresa] at hgrt; linear_combination -hgrt

/-- Abel's first lemma: $\sum_{x \in S} F_1(x) / F'(x) = \Pi(F_1 / F)$ for arbitrary $F_1$. -/
theorem abel_lemma_one {F : K[X]} {S : Finset K} (hF0 : F ≠ 0)
    (hF : F = C F.leadingCoeff * ∏ x ∈ S, (X - C x)) (F₁ : K[X]) :
    ∑ x ∈ S, F₁.eval x / F.derivative.eval x =
      ratFuncPi (algebraMap K[X] (RatFunc K) F₁ / algebraMap K[X] (RatFunc K) F) := by
  obtain ⟨_, hsplit, hroots, hsimple⟩ := eval_deriv_prod (leadingCoeff_ne_zero.mpr hF0) hF
  rw [← sum_ratFuncResAt_div_eq_ratFuncPi_of_splits F₁ hF0 hsplit hroots]
  exact Finset.sum_congr rfl fun x hx ↦
    (ratFuncResAt_polynomial_div_of_simple_root F₁ (hsimple x hx).1 (hsimple x hx).2).symm
/-- Monomial specialization: $\sum_{x \in S} x^m / F'(x) = \Pi(x^m / F(x))$. -/
theorem abel_lemma_one_pow {F : K[X]} {S : Finset K} (hF0 : F ≠ 0)
    (hF : F = C F.leadingCoeff * ∏ x ∈ S, (X - C x)) (m : ℕ) :
    ∑ x ∈ S, x ^ m / F.derivative.eval x =
      ratFuncPi ((RatFunc.X : RatFunc K) ^ m / algebraMap K[X] (RatFunc K) F) := by
  simpa [eval_pow, eval_X, RatFunc.algebraMap_X] using abel_lemma_one hF0 hF (X ^ m)
/-- Simple-root partial fraction identity for $1 / F(\beta)$ when $\beta \notin S$. -/
theorem simple_root_partial_fractions {F : K[X]} {S : Finset K} (hm : 1 ≤ F.natDegree)
    (hF : F = C F.leadingCoeff * ∏ x ∈ S, (X - C x)) {β : K} (hβ : β ∉ S) :
    1 / F.eval β = ∑ x ∈ S, 1 / ((β - x) * F.derivative.eval x) := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨_, hsplit, hroots, hsimple⟩ := eval_deriv_prod (leadingCoeff_ne_zero.mpr hF0) hF
  let φ := ιP 1 / ιP F; obtain ⟨hd_s, hd_r⟩ := denom_div_splits 1 hF0 hsplit hroots
  have hmain := ratFuncEvalAt_eq_sum_res_sub_pi_of_splits φ hd_s hd_r hβ
  have hpi0 := pi_div_sub_zero hF0
    (by rw [degree_one, degree_eq_natDegree hF0]; exact_mod_cast hm) β
  rw [ratFuncEvalAt_div 1 (fun h0 ↦ hβ (hroots β h0)), eval_one, hpi0, sub_zero] at hmain
  rw [hmain]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hbx : (C β - X).eval x ≠ 0 := by
    rw [eval_sub, eval_C, eval_X]; exact sub_ne_zero.mpr fun h ↦ hβ (h ▸ hx)
  have hrew : φ / (RatFunc.C β - RatFunc.X) = (ιP 1 / ιP (C β - X)) / ιP F := by
    dsimp only [φ]; rw [div_right_comm, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [hrew, ratFuncResAt_div_of_simple_root (div_mem_int 1 hbx) (hsimple x hx).1 (hsimple x hx).2,
    ratFuncEvalAt_div 1 hbx, eval_one, eval_sub, eval_C, eval_X, div_div, one_div]
/-- Simple-root partial fraction identity for $1 / F(X)$ in `RatFunc K`. -/
theorem simple_root_partial_fractions_ratFunc {F : K[X]} {S : Finset K} (hm : 1 ≤ F.natDegree)
    (hF : F = C F.leadingCoeff * ∏ x ∈ S, (X - C x)) : 1 / algebraMap K[X] (RatFunc K) F =
      ∑ x ∈ S, 1 / ((RatFunc.X - RatFunc.C x) * RatFunc.C (F.derivative.eval x)) := by
  let F' := F.map RatFunc.C; let S' : Finset (RatFunc K) := S.map ⟨RatFunc.C, RatFunc.C_injective⟩
  have hm' : 1 ≤ F'.natDegree := by rwa [natDegree_map_eq_of_injective RatFunc.C_injective]
  have hF' : F' = C F'.leadingCoeff * ∏ x ∈ S', (X - C x) := by
    rw [leadingCoeff_map_of_injective RatFunc.C_injective F]
    conv_lhs => rw [show F' = F.map RatFunc.C from rfl, hF]
    simp [Polynomial.map_mul, Polynomial.map_prod, S']
  have hX_notMem : (RatFunc.X : RatFunc K) ∉ S' := by
    simp only [S', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x _ hx; have hdeg := congrArg RatFunc.intDegree hx; simp at hdeg
  have hpf := simple_root_partial_fractions hm' hF' hX_notMem
  rw [eval_map_C_X, Finset.sum_map] at hpf; rw [hpf]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]; dsimp only [F']; rw [derivative_map, eval_map, eval₂_hom]

/-- Abel's second preliminary lemma (residue and iterated-derivative forms). -/
theorem abel_lemma_two [CharZero K] {ι : Type*} {J : Finset ι} {c : K} (hc : c ≠ 0) {β : ι → K}
    (hβ : Set.Pairwise (J : Set ι) (fun i j ↦ β i ≠ β j)) {ν : ι → ℕ} (hν : ∀ j ∈ J, 1 ≤ ν j)
    {θ₁ R₃ : K[X]} (hθ₁ : θ₁ = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) (hdeg : R₃.degree < θ₁.degree)
    {x : K} (hx : θ₁.eval x ≠ 0) :
    (R₃.eval x / θ₁.eval x = ∑ j ∈ J, ratFuncResAt (β j)
      (algebraMap K[X] (RatFunc K) R₃ /
        ((RatFunc.C x - RatFunc.X) * algebraMap K[X] (RatFunc K) θ₁))) ∧
    (R₃.eval x / θ₁.eval x = ∑ j ∈ J, (((ν j - 1).factorial : K)⁻¹) *
      ratFuncEvalAt (β j) ((ratFuncDeriv^[ν j - 1])
        ((RatFunc.X - RatFunc.C (β j)) ^ ν j * (algebraMap K[X] (RatFunc K) R₃ /
          ((RatFunc.C x - RatFunc.X) * algebraMap K[X] (RatFunc K) θ₁))))) := by
  classical
  have hθ₁0 : θ₁ ≠ 0 := hθ₁ ▸ mul_ne_zero (C_ne_zero.mpr hc)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (ν j) (X_sub_C_ne_zero _))
  have hθsplit : θ₁.Splits := hθ₁ ▸ (Splits.C c).mul
    (Splits.prod fun j _ ↦ (Splits.X_sub_C (β j)).pow (ν j))
  have hθroots : ∀ y, θ₁.IsRoot y → y ∈ J.image β := fun y hy ↦ by
    rw [IsRoot.def, hθ₁, eval_mul, eval_C, eval_prod, mul_eq_zero] at hy
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp (hy.resolve_left hc)
    rw [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hj0
    exact hj0.1 ▸ Finset.mem_image_of_mem β hj
  have hx_ne : ∀ j ∈ J, x ≠ β j := fun j hj hxj ↦ hx <| by
    have h0p : (0 : K) ^ ν j = 0 := zero_pow (by have := hν j hj; omega)
    rw [hxj, hθ₁, eval_mul, eval_C, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hj (by simp [h0p]))
  let φ := ιP R₃ / ιP θ₁; obtain ⟨hd_s, hd_r⟩ := denom_div_splits R₃ hθ₁0 hθsplit hθroots
  have hx_notMem : x ∉ J.image β := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun j hj h ↦ hx_ne j hj h.symm
  have hmain := ratFuncEvalAt_eq_sum_res_sub_pi_of_splits φ hd_s hd_r hx_notMem
  have hinj : Set.InjOn β (J : Set ι) := fun _ hi _ hj hij ↦ by_contra fun hne ↦ hβ hi hj hne hij
  rw [ratFuncEvalAt_div R₃ hx, pi_div_sub_zero hθ₁0 hdeg x, sub_zero, Finset.sum_image hinj]
    at hmain
  have hres : R₃.eval x / θ₁.eval x = ∑ j ∈ J, ratFuncResAt (β j)
      (ιP R₃ / ((RatFunc.C x - RatFunc.X) * ιP θ₁)) := by
    rw [hmain]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [φ]; rw [div_div, mul_comm]
  refine ⟨hres, hres.trans (Finset.sum_congr rfl fun j hj ↦
    ratFuncResAt_eq_iteratedDeriv (hν j hj) ?_)⟩
  let θ_rem : K[X] := C c * ∏ i ∈ J.erase j, (X - C (β i)) ^ ν i
  have hθ_fac : θ₁ = (X - C (β j)) ^ ν j * θ_rem := by
    rw [hθ₁, ← Finset.mul_prod_erase J _ hj]; ring
  have hrem_eval : ((C x - X) * θ_rem).eval (β j) ≠ 0 := by
    rw [eval_mul, eval_sub, eval_C, eval_X, eval_mul, eval_C, eval_prod]
    refine mul_ne_zero (sub_ne_zero.mpr (hx_ne j hj))
      (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_))
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero (ν i) (sub_ne_zero.mpr
      (hβ hj (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm))
  have hpow0 := pow_ne_zero (ν j) (TauCeti.RatFunc.X_sub_C_ne_zero (β j))
  have hcancel : (RatFunc.X - RatFunc.C (β j)) ^ ν j *
      (ιP R₃ / ((RatFunc.C x - RatFunc.X) * ιP θ₁)) = ιP R₃ / ιP ((C x - X) * θ_rem) := by
    conv_lhs => rw [hθ_fac, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    conv_rhs => rw [map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp
  exact hcancel ▸ div_mem_int R₃ hrem_eval
/-- Indeterminate (`RatFunc K`) form of Abel's second preliminary lemma. -/
theorem abel_lemma_two_ratFunc [CharZero K] {ι : Type*} {J : Finset ι} {c : K} (hc : c ≠ 0)
    {β : ι → K} (hβ : Set.Pairwise (J : Set ι) (fun i j ↦ β i ≠ β j)) {ν : ι → ℕ}
    (hν : ∀ j ∈ J, 1 ≤ ν j) {θ₁ R₃ : K[X]}
    (hθ₁ : θ₁ = C c * ∏ j ∈ J, (X - C (β j)) ^ ν j) (hdeg : R₃.degree < θ₁.degree) :
    algebraMap K[X] (RatFunc K) R₃ / algebraMap K[X] (RatFunc K) θ₁ =
      ∑ j ∈ J, (((ν j - 1).factorial : RatFunc K)⁻¹) *
        ratFuncEvalAt (RatFunc.C (β j)) ((ratFuncDeriv^[ν j - 1])
          ((RatFunc.X - RatFunc.C (RatFunc.C (β j))) ^ ν j *
            (ratFuncBaseChange (RatFunc K) (algebraMap K[X] (RatFunc K) R₃) /
              ((RatFunc.C (RatFunc.X : RatFunc K) - RatFunc.X) *
                ratFuncBaseChange (RatFunc K) (algebraMap K[X] (RatFunc K) θ₁))))) := by
  let θ₁' := θ₁.map RatFunc.C; let R₃' := R₃.map RatFunc.C
  have hβ' : Set.Pairwise (J : Set ι) (fun i j ↦ (RatFunc.C (β i) : RatFunc K) ≠
      RatFunc.C (β j)) := fun i hi j hj hij hC ↦ hβ hi hj hij (RatFunc.C_injective hC)
  have hθ₁' : θ₁' = C (RatFunc.C c) * ∏ j ∈ J, (X - C (RatFunc.C (β j))) ^ ν j := by
    change θ₁.map RatFunc.C = _; rw [hθ₁]; simp [Polynomial.map_mul, Polynomial.map_prod]
  have hdeg' : R₃'.degree < θ₁'.degree := by
    rwa [degree_map_eq_of_injective RatFunc.C_injective,
      degree_map_eq_of_injective RatFunc.C_injective]
  have hθ₁0 : θ₁ ≠ 0 := hθ₁ ▸ mul_ne_zero (C_ne_zero.mpr hc)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (ν j) (X_sub_C_ne_zero _))
  have hmain := (abel_lemma_two (by simpa using hc) hβ' hν hθ₁' hdeg'
    ((eval_map_C_X θ₁).symm ▸ RatFunc.algebraMap_ne_zero hθ₁0)).2
  rw [eval_map_C_X R₃, eval_map_C_X θ₁] at hmain; rw [hmain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ratFuncBaseChange_algebraMap_polynomial, RatFunc.algebraMap_eq_C, R₃', θ₁']

/-- Boole's symbolic residue operator $\Theta[\varphi](f)$. -/
def booleTheta {L : Type*} [Field L] (φ f : RatFunc L) : L :=
  let _ := Classical.decEq L
  (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt β (φ * f)) - ratFuncPi (φ * f)
/-- Explicit formula for `booleTheta` under a `DecidableEq L` instance. -/
theorem booleTheta_eq {L : Type*} [Field L] [DecidableEq L] (φ f : RatFunc L) : booleTheta φ f =
    (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt β (φ * f)) - ratFuncPi (φ * f) := by
  unfold booleTheta; congr!
/-- Boole's vanishing identity: $\Theta[\varphi](P) = 0$ for every polynomial $P \in L[X]$. -/
theorem booleTheta_polynomial_eq_zero {L : Type*} [Field L] [IsAlgClosed L] (φ : RatFunc L)
    (P : L[X]) : booleTheta φ (algebraMap L[X] (RatFunc L) P) = 0 := by
  classical
  rw [booleTheta_eq, sub_eq_zero]; refine global_residue_theorem_ratFunc_finset fun β hβ ↦ ?_
  have hprod : φ * ιP P = ιP (φ.num * P) / ιP φ.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom φ]
    rw [div_mul_eq_mul_div, ← map_mul]
  exact Multiset.mem_toFinset.mpr ((mem_roots φ.denom_ne_zero).mpr
    (eval_eq_zero_of_dvd_of_eval_eq_zero (hprod ▸ RatFunc.denom_div_dvd _ _) hβ))
/-- $\Theta[\varphi](1) = 0$ recovers the finite-set Global Residue Theorem for $\varphi$. -/
theorem booleTheta_one_eq_zero {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    (φ : RatFunc L) : booleTheta φ 1 = 0 ∧
      (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt β φ) + ratFuncResInfty φ = 0 := by
  have h1 : booleTheta φ 1 = 0 := by simpa using booleTheta_polynomial_eq_zero φ 1
  refine ⟨h1, ?_⟩; have h1' := h1; rw [booleTheta_eq, mul_one, sub_eq_zero] at h1'
  rw [h1', ratFuncResInfty_eq_neg_ratFuncPi, add_neg_cancel]
/-- Abel's rational-function formula with $B = \varphi.\mathrm{denom.roots.toFinset}$. -/
theorem abel_rational_formula [IsAlgClosed K] [DecidableEq K] (φ : RatFunc K) {a : K}
    (ha : a ∉ φ.denom.roots.toFinset) : ratFuncEvalAt a φ =
      (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt β (φ / (RatFunc.C a - RatFunc.X))) -
        ratFuncPi (φ / (RatFunc.C a - RatFunc.X)) :=
  ratFuncEvalAt_eq_sum_res_sub_pi_of_splits φ (IsAlgClosed.splits φ.denom)
    (fun _ hβ ↦ Multiset.mem_toFinset.mpr ((mem_roots φ.denom_ne_zero).mpr hβ)) ha
/-- Abel's rational-function formula in `RatFunc K` for an indeterminate $a$. -/
theorem abel_rational_formula_indeterminate [IsAlgClosed K] [DecidableEq K] (φ : RatFunc K) :
    φ = (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt (RatFunc.C β)
          (ratFuncBaseChange (RatFunc K) φ / (RatFunc.C (RatFunc.X : RatFunc K) - RatFunc.X))) -
      ratFuncPi
        (ratFuncBaseChange (RatFunc K) φ / (RatFunc.C (RatFunc.X : RatFunc K) - RatFunc.X)) := by
  classical
  let φ_F := ratFuncBaseChange (RatFunc K) φ; let N' := φ.num.map RatFunc.C
  let D' := φ.denom.map RatFunc.C
  have hφ_F_eq : φ_F = ιP N' / ιP D' := by
    dsimp only [φ_F, N', D']; conv_lhs => rw [← RatFunc.num_div_denom φ]
    rw [map_div₀, ratFuncBaseChange_algebraMap_polynomial,
      ratFuncBaseChange_algebraMap_polynomial, RatFunc.algebraMap_eq_C]
  have hD'roots : ∀ y, D'.IsRoot y → y ∈ φ.denom.roots.toFinset.image RatFunc.C := fun y hy ↦ by
    have hy0 : (φ.denom.map RatFunc.C).eval y = 0 := hy
    rw [(IsAlgClosed.splits φ.denom).eq_prod_roots_of_monic φ.monic_denom,
      Polynomial.map_multiset_prod, eval_multiset_prod] at hy0
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hy0)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp; obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hq
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hp0
    exact hp0 ▸ Finset.mem_image_of_mem RatFunc.C (Multiset.mem_toFinset.mpr hβ)
  obtain ⟨hd_s, hd_r⟩ := denom_div_splits N' (Polynomial.map_ne_zero φ.denom_ne_zero)
    ((IsAlgClosed.splits φ.denom).map RatFunc.C) hD'roots
  rw [← hφ_F_eq] at hd_s hd_r
  have ha_notMem : (RatFunc.X : RatFunc K) ∉ φ.denom.roots.toFinset.image RatFunc.C := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro β _ hβ; have hdeg := congrArg RatFunc.intDegree hβ; simp at hdeg
  have hmain := ratFuncEvalAt_eq_sum_res_sub_pi_of_splits φ_F hd_s hd_r ha_notMem
  have hev : ratFuncEvalAt (RatFunc.X : RatFunc K) φ_F = φ := by
    rw [hφ_F_eq, ratFuncEvalAt_div N'
      ((eval_map_C_X φ.denom).symm ▸ RatFunc.algebraMap_ne_zero φ.denom_ne_zero),
      eval_map_C_X φ.num, eval_map_C_X φ.denom, RatFunc.num_div_denom]
  rwa [hev, Finset.sum_image (fun _ _ _ _ h ↦ RatFunc.C_injective h)] at hmain
private theorem res_inv_pow_sub {β a : K} (ha : a ≠ β) (k : ℕ) (hk : 1 ≤ k) :
    ratFuncResAt β (((RatFunc.X - RatFunc.C β) ^ k)⁻¹ * (RatFunc.C a - RatFunc.X)⁻¹) =
      1 / (a - β) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hc0 := sub_ne_zero.mpr ha; have hcF := (_root_.map_ne_zero RatFunc.C).mpr hc0
    have hXβ : (RatFunc.X - RatFunc.C β : RatFunc K) ≠ 0 := TauCeti.RatFunc.X_sub_C_ne_zero β
    have haX : (RatFunc.C a - RatFunc.X : RatFunc K) ≠ 0 :=
      (neg_sub RatFunc.X (RatFunc.C a)).symm ▸ neg_ne_zero.mpr (TauCeti.RatFunc.X_sub_C_ne_zero a)
    have hsum : RatFunc.C a - RatFunc.X + (RatFunc.X - RatFunc.C β) = RatFunc.C (a - β) := by
      rw [map_sub]; ring
    have hstep : ((RatFunc.X - RatFunc.C β) ^ (m + 1))⁻¹ * (RatFunc.C a - RatFunc.X)⁻¹ =
        RatFunc.C (a - β)⁻¹ * (RatFunc.X - RatFunc.C β) ^ (-(m + 1 : ℤ)) + RatFunc.C (a - β)⁻¹ *
          (((RatFunc.X - RatFunc.C β) ^ m)⁻¹ * (RatFunc.C a - RatFunc.X)⁻¹) := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, map_inv₀]
      simp only [pow_succ]; field_simp; rw [← hsum]
    rw [hstep, ratFuncResAt_add, ratFuncResAt_C_mul, ratFuncResAt_C_mul, ratFuncResAt_zpow_X_sub_C]
    rcases m with _ | m
    · have h0 : ratFuncResAt β ((RatFunc.C a - RatFunc.X)⁻¹) = 0 := by
        rw [← one_div, ← map_one ιP, show RatFunc.C a - RatFunc.X = ιP (C a - X) by simp]
        exact ratFuncResAt_div_eq_zero 1 (by simp [hc0])
      simp [h0, one_div]
    · rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_add, ih (by omega), one_div, one_div,
        ← mul_inv, ← pow_succ']
/-- Abel's residue and $\Pi$ formulas recover the partial fraction parts of $\varphi$. -/
theorem abel_partial_fractions {ι : Type*} {B : Finset ι} {β : ι → K}
    (hβ : Set.Pairwise (B : Set ι) (fun i j ↦ β i ≠ β j)) (ν : ι → ℕ) (A : ι → ℕ → K) (G : K[X])
    {φ : RatFunc K} (hφ : φ = (∑ i ∈ B, ∑ k ∈ Finset.Icc 1 (ν i),
      RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k) + algebraMap K[X] (RatFunc K) G) :
    (∀ j ∈ B, ∀ a : K, a ≠ β j → ratFuncResAt (β j) (φ / (RatFunc.C a - RatFunc.X)) =
      ∑ k ∈ Finset.Icc 1 (ν j), A j k / (a - β j) ^ k) ∧
    (∀ a : K, ratFuncPi (φ / (RatFunc.C a - RatFunc.X)) = -G.eval a) := by
  classical
  refine ⟨fun j hj a ha ↦ ?_, fun a ↦ ?_⟩
  · rw [hφ, add_div, ratFuncResAt_add, div_eq_mul_inv, Finset.sum_mul, ratFuncResAt_sum]
    have hG0 : ratFuncResAt (β j) (ιP G / (RatFunc.C a - RatFunc.X)) = 0 := by
      rw [show RatFunc.C a - RatFunc.X = ιP (C a - X) by simp]
      exact ratFuncResAt_div_eq_zero G (by simp [sub_ne_zero.mpr ha])
    rw [hG0, add_zero, Finset.sum_eq_single j]
    · rw [Finset.sum_mul, ratFuncResAt_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [div_eq_mul_inv, mul_assoc, ratFuncResAt_C_mul,
        res_inv_pow_sub ha k (Finset.mem_Icc.mp hk).1, mul_one_div]
    · intro i hi hij; rw [Finset.sum_mul, ratFuncResAt_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← div_eq_mul_inv, div_div, show RatFunc.C (A i k) = ιP (C (A i k)) by simp,
        show (RatFunc.X - RatFunc.C (β i)) ^ k * (RatFunc.C a - RatFunc.X) =
          ιP ((X - C (β i)) ^ k * (C a - X)) by simp]
      refine ratFuncResAt_div_eq_zero _ ?_
      rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_sub, eval_C, eval_X]
      exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr (hβ hj hi hij.symm))) (sub_ne_zero.mpr ha)
    · exact fun hj' ↦ absurd hj hj'
  · rw [hφ, add_div, ratFuncPi_add, div_eq_mul_inv (∑ i ∈ B, _), Finset.sum_mul, ratFuncPi_sum]
    have hsum0 : (∑ i ∈ B, ratFuncPi ((∑ k ∈ Finset.Icc 1 (ν i),
        RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k) * (RatFunc.C a - RatFunc.X)⁻¹)) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_mul, ratFuncPi_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← div_eq_mul_inv, show RatFunc.C (A i k) = ιP (C (A i k)) by simp,
        show (RatFunc.X - RatFunc.C (β i)) ^ k = ιP ((X - C (β i)) ^ k) by simp]
      exact pi_div_sub_zero (pow_ne_zero k (X_sub_C_ne_zero _))
        (degree_C_le.trans_lt (by
          simp only [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one, Nat.cast_pos]; omega)) a
    rw [hsum0, zero_add]
    obtain ⟨Q, hQ⟩ : (X - C a) ∣ (G - C (G.eval a)) := dvd_iff_isRoot.mpr (by simp)
    have hXa0 := TauCeti.RatFunc.X_sub_C_ne_zero a
    have hsub : RatFunc.C a - RatFunc.X = -(RatFunc.X - RatFunc.C a) := (neg_sub _ _).symm
    have hGdiv : ιP G / (RatFunc.C a - RatFunc.X) =
        ιP (-Q) - RatFunc.C (G.eval a) * ((RatFunc.X : RatFunc K) ^ 0 / ιP (X - C a)) := by
      have hG_eq : G = (X - C a) * Q + C (G.eval a) := by linear_combination hQ
      conv_lhs => rw [hG_eq]
      rw [hsub, div_neg, map_add, map_mul, map_neg, map_sub, pow_zero]
      simp only [RatFunc.algebraMap_X, RatFunc.algebraMap_C]; field_simp; ring
    have hpi1 : ratFuncPi ((RatFunc.X : RatFunc K) ^ 0 / ιP (X - C a)) = 1 := by
      have h := ratFuncPi_pow_div (H := (X - C a : K[X])) (by simp)
      rwa [natDegree_X_sub_C, Nat.sub_self, (monic_X_sub_C a).leadingCoeff, inv_one] at h
    rw [hGdiv, ratFuncPi_sub, ratFuncPi_algebraMap_polynomial, ratFuncPi_C_mul, hpi1, mul_one,
      zero_sub]
end AppendixA

end Papers.arxiv_2410_03745
