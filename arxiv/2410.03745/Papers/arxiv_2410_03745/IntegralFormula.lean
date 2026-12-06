module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03745.DifferentialFormula
public import Papers.arxiv_2410_03745.NewtonPolygon
public import Papers.arxiv_2410_03745.RationalIntegral

import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Bivariate

/-! # Abel's Integral Formula for $v$, Holomorphic Constancy, and Elliptic Examples

Puiseux branch sums $\widehat{S}_\beta$ and $\widehat{S}_\infty$, Abel's integral formula for $v$
(Theorem 4.3), unconditional `logExtField` antiderivatives, Remark 4.4,
constancy on $\Omega$ (Proposition 5.3(1)), and Examples 4.5--4.6 for David A. Cox, *Notes on Three
Formulas of Abel* (`arXiv:2410.03745v1`). Proved under standard Lean axioms. Source discrepancies:
None. -/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial TauCeti
open scoped Polynomial.Bivariate LaurentSeries nonZeroDivisors

local notation "polyAt(" β ")" =>
  RingHom.comp (AlgHom.toRingHom (ratFuncToPuiseuxAt β)) (algebraMap _ (RatFunc _))
local notation "polyInf(" K ")" =>
  RingHom.comp (AlgHom.toRingHom (ratFuncToPuiseuxInfty K)) (algebraMap (Polynomial K) (RatFunc K))
local notation "pBC" => puiseuxBaseChange
local notation "pLog" => puiseuxFormalLog
local notation "pLC" => puiseuxLeadCoeff
local notation "pMC" => puiseuxMapCoeffs
local notation "mRH(" R ", " S ")" => mapRingHom (algebraMap R S)
local notation "ordT(" z ")" => HahnSeries.orderTop (Subtype.val (z : puiseuxField _))
local notation "hCf(" z ", " q ")" => HahnSeries.coeff (Subtype.val (z : puiseuxField _)) q

/-! ### Section 1: $\widehat{S}_\beta$, $\widehat{S}_\infty$, Theorem 4.3,
and Remark 4.4 -/

section AbelFormulaDefs
variable {K : Type*} [Field K]

/-- Evaluation of $f(x, y) = f_1(x, y) / (f_2(x) \chi'_Y(x, y))$ on a Puiseux branch at $\beta$. -/
def abelBranchFactorAt (β : K) (χ f₁ : K[X][Y]) (f₂ : K[X]) (y : puiseuxField K) : puiseuxField K :=
  let φK := (ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))
  (f₁.map φK).eval y / (φK f₂ * (χ.derivative.map φK).eval y)

/-- Explicit unfolding of `abelBranchFactorAt`. -/
theorem abelBranchFactorAt_def (β : K) (χ f₁ : K[X][Y]) (f₂ : K[X]) (y : puiseuxField K) :
    abelBranchFactorAt β χ f₁ f₂ y =
      let φK := (ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))
      (f₁.map φK).eval y / (φK f₂ * (χ.derivative.map φK).eval y) := (rfl)

/-- Evaluation of $f(x, y) = f_1(x, y) / (f_2(x) \chi'_Y(x, y))$ on a Puiseux branch at $\infty$. -/
def abelBranchFactorInfty (χ f₁ : K[X][Y]) (f₂ : K[X]) (y : puiseuxField K) : puiseuxField K :=
  let φK := (ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))
  (f₁.map φK).eval y / (φK f₂ * (χ.derivative.map φK).eval y)

/-- Explicit unfolding of `abelBranchFactorInfty`. -/
theorem abelBranchFactorInfty_def (χ f₁ : K[X][Y]) (f₂ : K[X]) (y : puiseuxField K) :
    abelBranchFactorInfty χ f₁ f₂ y =
      let φK := (ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))
      (f₁.map φK).eval y / (φK f₂ * (χ.derivative.map φK).eval y) := (rfl)

private theorem exists_branches_of_injective {M : Type*} [Field M] [IsAlgClosed M] {φ : K[X] →+* M}
    (hinj : Function.Injective φ) {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree)
    (hdiscr : χ.discr ≠ 0) :
    ∃ y : Fin χ.natDegree → M, Function.Injective y ∧ χ.map φ = ∏ l, (X - C (y l)) := by
  let p : M[X] := χ.map φ; have hp_m : p.Monic := hχ.map φ
  have hp_n : p.natDegree = χ.natDegree := hχ.natDegree_map φ; have hp_s := IsAlgClosed.splits p
  have hp_discr : p.discr ≠ 0 := by
    have hd : 0 < χ.degree := natDegree_pos_iff_degree_pos.mp hn
    have hdM : 0 < p.degree := by rw [degree_map_eq_of_injective hinj]; exact hd
    have hm := Polynomial.resultant_map_map χ χ.derivative χ.natDegree (χ.natDegree - 1) φ
    rw [← derivative_map, ← hp_n, Polynomial.resultant_deriv hdM, hp_n,
      Polynomial.resultant_deriv hd, hχ.leadingCoeff, hp_m.leadingCoeff, mul_one, mul_one,
      map_mul] at hm; intro h0; rw [h0, mul_zero] at hm
    have hsg : φ ((-1 : K[X]) ^ (χ.natDegree * (χ.natDegree - 1) / 2)) ≠ 0 := by
      rw [map_pow, map_neg, map_one]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact hdiscr (hinj (by rw [map_zero]; exact (mul_eq_zero.mp hm.symm).resolve_left hsg))
  obtain ⟨L0, hL0⟩ := Quotient.exists_rep p.roots; have hLcoe : (L0 : Multiset M) = p.roots := hL0
  have hLlen : L0.length = χ.natDegree := by
    rw [← Multiset.coe_card, hLcoe, ← hp_s.natDegree_eq_card_roots, hp_n]
  have hnd : L0.Nodup := Multiset.coe_nodup.mp
    (hLcoe.symm ▸ Polynomial.nodup_roots (isCoprime_of_discr_ne_zero hp_m (hp_n ▸ hn) hp_discr))
  let y : Fin χ.natDegree → M := fun l ↦ L0[l.val]'(by omega)
  have hfn : List.ofFn y = L0 := List.ext_getElem (by simp [hLlen]) fun _ _ _ ↦ by simp [y]
  refine ⟨y, fun _ _ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h), ?_⟩
  have h1 := hp_s.eq_prod_roots_of_monic hp_m
  rw [← hLcoe, ← hfn] at h1; simpa [p, Multiset.prod_coe, List.prod_ofFn] using h1

/-- Splitting of a monic separable $\chi \in K[X][Y]$ into $n$ distinct Puiseux branches at $\beta$.
-/
theorem exists_puiseux_branches_at [CharZero K] [IsAlgClosed K] (β : K) {χ : K[X][Y]}
    (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) :
    ∃ y_β : Fin χ.natDegree → puiseuxField K, Function.Injective y_β ∧
      χ.map ((ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
        ∏ l, (X - C (y_β l)) :=
  exists_branches_of_injective
    ((ratFuncToPuiseuxAt β).toRingHom.injective.comp (RatFunc.algebraMap_injective K)) hχ hn hdiscr

/-- Splitting of a monic separable $\chi \in K[X][Y]$ into $n$ distinct Puiseux branches at
$\infty$. -/
theorem exists_puiseux_branches_infty [CharZero K] [IsAlgClosed K] {χ : K[X][Y]} (hχ : χ.Monic)
    (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) :
    ∃ y_inf : Fin χ.natDegree → puiseuxField K, Function.Injective y_inf ∧
      χ.map ((ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
        ∏ l, (X - C (y_inf l)) :=
  exists_branches_of_injective
    ((ratFuncToPuiseuxInfty K).toRingHom.injective.comp (RatFunc.algebraMap_injective K)) hχ hn
    hdiscr

variable {A : Type*} (E : Type*) [CommRing A] [Field E] [Algebra K E] [Algebra A E]

/-- Evaluation of $\theta(x, y)$ in `puiseuxField E` on a Puiseux branch at $x = \beta$. -/
def abelThetaAt (β : K) (θ : A[X][Y]) (y : puiseuxField K) : puiseuxField E :=
  let φE := (ratFuncToPuiseuxAt (algebraMap K E β)).toRingHom.comp (algebraMap E[X] (RatFunc E))
  (θ.map (φE.comp (mapRingHom (algebraMap A E)))).eval (puiseuxBaseChange E y)

/-- Explicit unfolding of `abelThetaAt`. -/
theorem abelThetaAt_def (β : K) (θ : A[X][Y]) (y : puiseuxField K) : abelThetaAt E β θ y =
    let φE := (ratFuncToPuiseuxAt (algebraMap K E β)).toRingHom.comp (algebraMap E[X] (RatFunc E))
    (θ.map (φE.comp (mapRingHom (algebraMap A E)))).eval (puiseuxBaseChange E y) := (rfl)

/-- Puiseux series $\widehat{S}_\beta = \sum_\ell f(x, y^{(\ell)}) \log_\beta \theta(y^{(\ell)})$
(`main.tex:959`). -/
def abelHatSAt [CharZero E] (β : K) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ : K[X])
    {ι : Type*} (s : Finset ι) (y_β : ι → puiseuxField K) (L_β : ι → E) : puiseuxField E :=
  ∑ l ∈ s, puiseuxBaseChange E (abelBranchFactorAt β χ f₁ f₂ (y_β l)) *
    puiseuxFormalLog (L_β l) (abelThetaAt E β θ (y_β l))

/-- Explicit unfolding of `abelHatSAt`. -/
theorem abelHatSAt_def [CharZero E] (β : K) (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ : K[X])
    {ι : Type*} (s : Finset ι) (y_β : ι → puiseuxField K) (L_β : ι → E) :
    abelHatSAt E β χ θ f₁ f₂ s y_β L_β =
      ∑ l ∈ s, puiseuxBaseChange E (abelBranchFactorAt β χ f₁ f₂ (y_β l)) *
        puiseuxFormalLog (L_β l) (abelThetaAt E β θ (y_β l)) := (rfl)

/-- Evaluation of $\theta(x, y)$ in `puiseuxField E` on a Puiseux branch at $x = \infty$. -/
def abelThetaInfty (θ : A[X][Y]) (y : puiseuxField K) : puiseuxField E :=
  let φE := (ratFuncToPuiseuxInfty E).toRingHom.comp (algebraMap E[X] (RatFunc E))
  (θ.map (φE.comp (mapRingHom (algebraMap A E)))).eval (puiseuxBaseChange E y)

/-- Explicit unfolding of `abelThetaInfty`. -/
theorem abelThetaInfty_def (θ : A[X][Y]) (y : puiseuxField K) : abelThetaInfty E θ y =
    let φE := (ratFuncToPuiseuxInfty E).toRingHom.comp (algebraMap E[X] (RatFunc E))
    (θ.map (φE.comp (mapRingHom (algebraMap A E)))).eval (puiseuxBaseChange E y) := (rfl)

/-- Puiseux series $\widehat{S}_\infty = \sum_\ell f(x, y^{(\ell)}) \log_\infty \theta(y^{(\ell)})$
(`main.tex:963`). -/
def abelHatSInfty [CharZero E] (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ : K[X]) {ι : Type*}
    (s : Finset ι) (y_inf : ι → puiseuxField K) (L_inf : ι → E) : puiseuxField E :=
  ∑ l ∈ s, puiseuxBaseChange E (abelBranchFactorInfty χ f₁ f₂ (y_inf l)) *
    puiseuxFormalLog (L_inf l) (abelThetaInfty E θ (y_inf l))

/-- Explicit unfolding of `abelHatSInfty`. -/
theorem abelHatSInfty_def [CharZero E] (χ : K[X][Y]) (θ : A[X][Y]) (f₁ : K[X][Y]) (f₂ : K[X])
    {ι : Type*} (s : Finset ι) (y_inf : ι → puiseuxField K) (L_inf : ι → E) :
    abelHatSInfty E χ θ f₁ f₂ s y_inf L_inf =
      ∑ l ∈ s, puiseuxBaseChange E (abelBranchFactorInfty χ f₁ f₂ (y_inf l)) *
        puiseuxFormalLog (L_inf l) (abelThetaInfty E θ (y_inf l)) := (rfl)
end AbelFormulaDefs

section AbelFormulaBridge
variable {K A L E : Type*} [Field K] [CommRing A] [Field L] [Field E] [Algebra K A] [Algebra K L]
  [Algebra A L] [IsScalarTower K A L] [Algebra K E] [Algebra L E] [Algebra A E]
  [IsScalarTower K L E] [IsScalarTower A L E]

omit [Field K] [CommRing A] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [Algebra K E] [Algebra A E] [IsScalarTower K L E] [IsScalarTower A L E] in
private theorem puiseuxBaseChange_eval (P : (puiseuxField L)[X]) (r : puiseuxField L) :
    pBC E (P.eval r) = (P.map (pBC E).toRingHom).eval (pBC E r) := by
  induction P using Polynomial.induction_on' <;> simp_all

omit [Algebra K A] [IsScalarTower K A L] [IsScalarTower K L E] in
private theorem puiseuxMapCoeffs_eval_theta (D_L : Derivation K L L) (D_E : Derivation K E E)
    (hDE : ∀ z : L, D_E (algebraMap L E z) = algebraMap L E (D_L z)) (φE : E[X] →+* puiseuxField E)
    (hC : ∀ e : E, φE (C e) = algebraMap E (puiseuxField E) e) (hX : pMC D_E (φE X) = 0)
    (θ : A[X][Y]) (y : puiseuxField K) :
    pMC D_E ((θ.map (φE.comp mRH(A, E))).eval (pBC E y)) =
      ((deltaBivariate D_L θ).map (φE.comp mRH(L, E))).eval (pBC E y) := by
  have hpX (m : ℕ) : pMC D_E (φE X ^ m) = 0 := by
    rw [(pMC D_E).leibniz_pow, hX, smul_zero, nsmul_zero]
  have hpY (m : ℕ) : pMC D_E (pBC E y ^ m) = 0 := by
    rw [(pMC D_E).leibniz_pow, puiseuxMapCoeffs_puiseuxBaseChange, smul_zero, nsmul_zero]
  have hpoly (p : L[X]) :
      pMC D_E (φE (p.map (algebraMap L E))) =
        φE ((PaperLib.Derivation.mapCoeffsPoly D_L p).map (algebraMap L E)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [PaperLib.Derivation.mapCoeffsPoly_monomial, ← C_mul_X_pow_eq_monomial,
        ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, map_pow, hC]
      rw [(pMC D_E).leibniz, hpX n, smul_zero, zero_add, smul_eq_mul, puiseuxMapCoeffs_algebraMap,
        hDE c, mul_comm]
  induction θ using Polynomial.induction_on' with
  | add θ₁ θ₂ h₁ h₂ => simp only [Polynomial.map_add, eval_add, map_add, deltaBivariate_add, h₁, h₂]
  | monomial n p =>
    rw [deltaBivariate_monomial, Polynomial.map_monomial, Polynomial.map_monomial, eval_monomial,
      eval_monomial, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, coe_mapRingHom,
      show p.map (algebraMap A E) = (p.map (algebraMap A L)).map (algebraMap L E) by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq A L E],
      (pMC D_E).leibniz, hpY n, smul_zero, zero_add, smul_eq_mul, hpoly, mul_comm]

private theorem theta_ne_zero_and_sum_eq_of_puiseuxHom {χ : K[X][Y]} (hχ : χ.Monic) (θ : A[X][Y])
    {F₀ : K[X]} (hF₀ : F₀ ≠ 0) {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) (ψE : RatFunc E →+* puiseuxField E)
    (φK : K[X] →+* puiseuxField K)
    (hcomm : ∀ P : K[X], ψE (algebraMap E[X] (RatFunc E) (P.map (algebraMap K E))) = pBC E (φK P))
    {ι : Type*} (s : Finset ι) (y : ι → puiseuxField K) (hsplit : χ.map φK = ∏ l ∈ s, (X - C (y l)))
    : let φE := ψE.comp (algebraMap E[X] (RatFunc E))
    (∀ l ∈ s, (θ.map (φE.comp mRH(A, E))).eval (pBC E (y l)) ≠ 0) ∧
    (∀ (_ : 1 ≤ χ.natDegree) {f₂ : K[X]} (_ : f₂ ≠ 0) (D_L : Derivation K L L) (f₁ : K[X][Y]),
      Set.InjOn y (s : Set ι) →
      ∑ l ∈ s, pBC E ((f₁.map φK).eval (y l) / (φK f₂ * (χ.derivative.map φK).eval (y l))) *
        ((((deltaBivariate D_L θ).map (φE.comp mRH(L, E))).eval (pBC E (y l))) /
          (θ.map (φE.comp mRH(A, E))).eval (pBC E (y l))) =
      ψE (ratFuncBaseChange E (abelRatFuncS D_L χ θ f₁ f₂ F₀ F))) := by
  intro φE; let ψL : RatFunc L →+* puiseuxField E := ψE.comp (ratFuncBaseChange E).toRingHom
  let _ : Algebra (RatFunc L) (puiseuxField E) := ψL.toAlgebra
  have hψL_alg : algebraMap (RatFunc L) (puiseuxField E) = ψL := rfl
  let φL : L[X] →+* puiseuxField E := ψL.comp (algebraMap L[X] (RatFunc L))
  have hφL : φL = φE.comp mRH(L, E) := RingHom.ext fun P ↦ by
    simp [φL, φE, ψL, RingHom.comp_apply, ratFuncBaseChange_algebraMap_polynomial]
  have hφA : φL.comp mRH(A, L) = φE.comp mRH(A, E) := RingHom.ext fun P ↦ by
    simp [hφL, RingHom.comp_apply, Polynomial.map_map, ← IsScalarTower.algebraMap_eq A L E]
  have hφK : φL.comp mRH(K, L) = (pBC E).toRingHom.comp φK := RingHom.ext fun P ↦ by
    simp only [hφL, φE, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq K L E]; exact hcomm P
  let yE : ι → puiseuxField E := fun l ↦ pBC E (y l)
  have hsplitL : (bivarMap L χ).map φL = ∏ l ∈ s, (X - C (yE l)) := by
    rw [bivarMap_def, Polynomial.map_map, hφK, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun l _ ↦ by simp [yE]
  have hsplitA : (bivarMap A χ).map (φE.comp mRH(A, E)) = ∏ l ∈ s, (X - C (yE l)) := by
    have hKA : (φL.comp mRH(A, L)).comp mRH(K, A) = φL.comp mRH(K, L) := RingHom.ext fun P ↦ by
      simp [RingHom.comp_apply, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]
    rw [← hφA, bivarMap_def, Polynomial.map_map, hKA, ← Polynomial.map_map, ← bivarMap_def, hsplitL]
  have hprod : ∏ l ∈ s, (θ.map (φE.comp mRH(A, E))).eval (yE l) =
      φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) := by
    rw [← abelResultant_eq_prod_roots hχ θ _ s yE hsplitA, ← hφA, hfact]
    simp [Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A L]
  have hden : φL (F₀.map (algebraMap K L) * F.map (algebraMap A L)) ≠ 0 :=
    (map_ne_zero_iff _ ψL.injective).mpr
      (RatFunc.algebraMap_ne_zero (mul_ne_zero (Polynomial.map_ne_zero hF₀) hF))
  refine ⟨fun l hl h0 ↦ hden (hprod ▸ Finset.prod_eq_zero hl h0), fun hn f₂ hf₂ D_L f₁ hinj ↦ ?_⟩
  have hinjE : Set.InjOn yE (s : Set ι) := fun _ h₁ _ h₂ h ↦
    hinj h₁ h₂ ((pBC E).toRingHom.injective h)
  refine Eq.trans ?_ (((abel_rational_S_lemma D_L hχ hn f₁ hf₂ hF₀ hF hfact).1 (puiseuxField E) s
    yE hinjE (by simpa [φL, hψL_alg] using hsplitL)).1)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hev (Q : K[X][Y]) : pBC E ((Q.map φK).eval (y l)) = (Q.map (φL.comp mRH(K, L))).eval (yE l)
      := by rw [hφK, ← Polynomial.map_map, ← puiseuxBaseChange_eval (L := K) (E := E)]
  rw [map_div₀, map_mul, hev f₁, hev χ.derivative,
    show pBC E (φK f₂) = (φL.comp mRH(K, L)) f₂ by rw [hφK]; rfl, ← hφL, ← hφA]; rfl

omit [CommRing A] [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [Algebra L E] [Algebra A E] [IsScalarTower K L E] [IsScalarTower A L E] in
private theorem puiseuxAt_comm_poly (β : K) (P : K[X]) :
    (ratFuncToPuiseuxAt (algebraMap K E β)).toRingHom
      (algebraMap E[X] (RatFunc E) (P.map (algebraMap K E))) = pBC E (polyAt(β) P) := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply,
    ← ratFuncBaseChange_algebraMap_polynomial, ratFuncToPuiseuxAt_ratFuncBaseChange]

omit [CommRing A] [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [Algebra L E] [Algebra A E] [IsScalarTower K L E] [IsScalarTower A L E] in
private theorem puiseuxInfty_comm_poly (P : K[X]) :
    (ratFuncToPuiseuxInfty E).toRingHom (algebraMap E[X] (RatFunc E) (P.map (algebraMap K E))) =
      pBC E (polyInf(K) P) := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply,
    ← ratFuncBaseChange_algebraMap_polynomial, ratFuncToPuiseuxInfty_ratFuncBaseChange]

private theorem puiseuxMapCoeffs_hatS_eq [CharZero E] (D_L : Derivation K L L)
    (D_E : Derivation K E E) (hDE : ∀ z : L, D_E (algebraMap L E z) = algebraMap L E (D_L z))
    {χ : K[X][Y]} (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) {θ : A[X][Y]} (f₁ : K[X][Y])
    {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) (ψE : RatFunc E →ₐ[E] puiseuxField E)
    (φK : K[X] →+* puiseuxField K)
    (hcomm : ∀ P : K[X], ψE.toRingHom (algebraMap E[X] (RatFunc E) (P.map (algebraMap K E))) =
      pBC E (φK P)) (hX0 : pMC D_E (ψE RatFunc.X) = 0) {ι : Type*} (s : Finset ι)
    (y : ι → puiseuxField K) (hinj : Set.InjOn y (s : Set ι))
    (hsplit : χ.map φK = ∏ l ∈ s, (X - C (y l))) (L_b : ι → E)
    (hLb : ∀ l ∈ s, D_E (L_b l) = D_E (pLC ((θ.map ((ψE.toRingHom.comp (algebraMap E[X]
      (RatFunc E))).comp mRH(A, E))).eval (pBC E (y l)))) / pLC ((θ.map ((ψE.toRingHom.comp
      (algebraMap E[X] (RatFunc E))).comp mRH(A, E))).eval (pBC E (y l)))) :
    let φE := ψE.toRingHom.comp (algebraMap E[X] (RatFunc E))
    let S_hat := ∑ l ∈ s, pBC E ((f₁.map φK).eval (y l) /
        (φK f₂ * (χ.derivative.map φK).eval (y l))) *
      pLog (L_b l) ((θ.map (φE.comp mRH(A, E))).eval (pBC E (y l)))
    D_E (puiseuxField.residue E S_hat) =
        puiseuxField.residue E (ψE (ratFuncBaseChange E (abelRatFuncS D_L χ θ f₁ f₂ F₀ F))) ∧
      D_E (puiseuxPiInfty S_hat) =
        puiseuxPiInfty (ψE (ratFuncBaseChange E (abelRatFuncS D_L χ θ f₁ f₂ F₀ F))) := by
  intro φE S_hat
  have hbr := theta_ne_zero_and_sum_eq_of_puiseuxHom hχ θ hF₀ hF hfact ψE.toRingHom φK hcomm s y
    hsplit
  have hres := residue_and_piInfty_puiseuxFormalLog_sum D_E s
    (fun l ↦ (f₁.map φK).eval (y l) / (φK f₂ * (χ.derivative.map φK).eval (y l))) L_b
    (fun l ↦ (θ.map (φE.comp mRH(A, E))).eval (pBC E (y l))) hbr.1 hLb
  have hdθ (l) : pMC D_E ((θ.map (φE.comp mRH(A, E))).eval (pBC E (y l))) =
      ((deltaBivariate D_L θ).map (φE.comp mRH(L, E))).eval (pBC E (y l)) :=
    puiseuxMapCoeffs_eval_theta D_L D_E hDE φE
      (fun _ ↦ by simp [φE, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C])
      (by simpa [φE, RatFunc.algebraMap_X] using hX0) θ (y l)
  refine ⟨hres.2.1.trans ?_, hres.2.2.trans ?_⟩ <;> congr 1 <;>
    exact (Finset.sum_congr rfl fun l _ ↦ by rw [hdθ l]).trans (hbr.2 hn hf₂ D_L f₁ hinj)

/-- Nonvanishing of `abelThetaAt E β θ (y_β l)` on every Puiseux branch when $F_0, F \neq 0$. -/
theorem abelThetaAt_ne_zero (β : K) {χ : K[X][Y]} (hχ : χ.Monic) {θ : A[X][Y]} {F₀ : K[X]}
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) {ι : Type*} (s : Finset ι)
    (y_β : ι → puiseuxField K)
    (hsplit : χ.map ((ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
      ∏ l ∈ s, (X - C (y_β l))) {l : ι} (hl : l ∈ s) : abelThetaAt E β θ (y_β l) ≠ 0 :=
  (theta_ne_zero_and_sum_eq_of_puiseuxHom hχ θ hF₀ hF hfact
    (ratFuncToPuiseuxAt (algebraMap K E β)).toRingHom _ (puiseuxAt_comm_poly β) s y_β hsplit).1 l hl

/-- Nonvanishing of `abelThetaInfty E θ (y_inf l)` on every Puiseux branch at $\infty$. -/
theorem abelThetaInfty_ne_zero {χ : K[X][Y]} (hχ : χ.Monic) {θ : A[X][Y]} {F₀ : K[X]}
    (hF₀ : F₀ ≠ 0) {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
    (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F) {ι : Type*} (s : Finset ι)
    (y_inf : ι → puiseuxField K)
    (hsplit : χ.map ((ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
      ∏ l ∈ s, (X - C (y_inf l))) {l : ι} (hl : l ∈ s) : abelThetaInfty E θ (y_inf l) ≠ 0 :=
  (theta_ne_zero_and_sum_eq_of_puiseuxHom hχ θ hF₀ hF hfact
    (ratFuncToPuiseuxInfty E).toRingHom _ puiseuxInfty_comm_poly s y_inf hsplit).1 l hl

section DerivBridges
variable [CharZero E] (D_L : Derivation K L L) (D_E : Derivation K E E)
  (hDE : ∀ z : L, D_E (algebraMap L E z) = algebraMap L E (D_L z)) {χ : K[X][Y]} (hχ : χ.Monic)
  (hn : 1 ≤ χ.natDegree) {θ : A[X][Y]} (f₁ : K[X][Y]) {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0)
  {F : A[X]} (hF : F.map (algebraMap A L) ≠ 0)
  (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
include hDE hχ hn hf₂ hF₀ hF hfact

/-- Finite-pole differentiation bridge (`main.tex:994-1005`):
$D_E(\mathrm{res}_\beta \widehat{S}_\beta) = \mathrm{res}_\beta(S)$. -/
theorem deriv_residue_abelHatSAt (β : K) {ι : Type*} (s : Finset ι) (y_β : ι → puiseuxField K)
    (hinj : Set.InjOn y_β (s : Set ι))
    (hsplit : χ.map ((ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
      ∏ l ∈ s, (X - C (y_β l))) (L_β : ι → E)
    (hL_β : ∀ l ∈ s, D_E (L_β l) = D_E (puiseuxLeadCoeff (abelThetaAt E β θ (y_β l))) /
      puiseuxLeadCoeff (abelThetaAt E β θ (y_β l))) :
    D_E (puiseuxField.residue E (abelHatSAt E β χ θ f₁ f₂ s y_β L_β)) =
      algebraMap L E (ratFuncResAt (algebraMap K L β) (abelRatFuncS D_L χ θ f₁ f₂ F₀ F)) := by
  simp_rw [abelThetaAt_def] at hL_β; rw [abelHatSAt_def]
  simp_rw [abelBranchFactorAt_def, abelThetaAt_def]
  rw [(puiseuxMapCoeffs_hatS_eq D_L D_E hDE hχ hn f₁ hf₂ hF₀ hF hfact
    (ratFuncToPuiseuxAt (algebraMap K E β)) _ (puiseuxAt_comm_poly β)
    (by
      rw [← ratFuncBaseChange_X (K := K) E, puiseuxMapCoeffs_ratFuncToPuiseuxAt_ratFuncBaseChange])
    s y_β hinj hsplit L_β hL_β).1, IsScalarTower.algebraMap_apply K L E β,
    ratFuncToPuiseuxAt_ratFuncBaseChange, puiseuxField.residue_apply, coeff_puiseuxBaseChange,
    ← puiseuxField.residue_apply, residue_ratFuncToPuiseuxAt]

/-- Infinite-place differentiation bridge (`main.tex:994-1006`):
$D_E(\varPi(\widehat{S}_\infty)) = \varPi(S)$. -/
theorem deriv_piInfty_abelHatSInfty {ι : Type*} (s : Finset ι) (y_inf : ι → puiseuxField K)
    (hinj : Set.InjOn y_inf (s : Set ι))
    (hsplit : χ.map ((ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
      ∏ l ∈ s, (X - C (y_inf l))) (L_inf : ι → E)
    (hL_inf : ∀ l ∈ s, D_E (L_inf l) = D_E (puiseuxLeadCoeff (abelThetaInfty E θ (y_inf l))) /
      puiseuxLeadCoeff (abelThetaInfty E θ (y_inf l))) :
    D_E (puiseuxPiInfty (abelHatSInfty E χ θ f₁ f₂ s y_inf L_inf)) =
      algebraMap L E (ratFuncPi (abelRatFuncS D_L χ θ f₁ f₂ F₀ F)) := by
  simp_rw [abelThetaInfty_def] at hL_inf; rw [abelHatSInfty_def]
  simp_rw [abelBranchFactorInfty_def, abelThetaInfty_def]
  rw [(puiseuxMapCoeffs_hatS_eq D_L D_E hDE hχ hn f₁ hf₂ hF₀ hF hfact (ratFuncToPuiseuxInfty E) _
    puiseuxInfty_comm_poly (by simp) s y_inf hinj hsplit L_inf hL_inf).2,
    ratFuncToPuiseuxInfty_ratFuncBaseChange, puiseuxPiInfty_def, coeff_puiseuxBaseChange,
    ← puiseuxPiInfty_def, puiseuxPiInfty_ratFuncToPuiseuxInfty]
end DerivBridges

omit [CommRing A] [Field E] [Algebra K A] [Algebra A L] [IsScalarTower K A L] [Algebra K E]
  [Algebra L E] [Algebra A E] [IsScalarTower K L E] [IsScalarTower A L E] in
private theorem roots_toFinset_map_of_splits [IsAlgClosed K] [DecidableEq K] [DecidableEq L]
    {P : K[X]} (hP : P ≠ 0) :
    (P.map (algebraMap K L)).roots.toFinset = P.roots.toFinset.image (algebraMap K L) := by
  have hPL : P.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hP
  ext z; simp only [Finset.mem_image, Multiset.mem_toFinset, mem_roots hPL, mem_roots hP]
  refine ⟨fun hz ↦ ?_, fun ⟨β, hβ, hz⟩ ↦ by
    rw [← hz, IsRoot.def, eval_map, eval₂_hom, hβ, map_zero]⟩
  have hz0 : (P.map (algebraMap K L)).eval z = 0 := hz
  rw [(IsAlgClosed.splits P).eq_prod_roots, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, eval_mul, eval_C, eval_multiset_prod, mul_eq_zero] at hz0
  have hlc := (_root_.map_ne_zero (algebraMap K L)).mpr (leadingCoeff_ne_zero.mpr hP)
  obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp (hz0.resolve_left hlc))
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp; obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hq
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    sub_eq_zero] at hp0; exact ⟨β, (mem_roots hP).mp hβ, hp0.symm⟩

omit [Field K] [CommRing A] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [Algebra K E] [Algebra A E] [IsScalarTower K L E] [IsScalarTower A L E] in
private theorem puiseuxLeadCoeff_puiseuxBaseChange (z : puiseuxField L) :
    pLC (pBC E z) = algebraMap L E (pLC z) := by
  by_cases hz : z = 0; · subst hz; simp [puiseuxLeadCoeff_def]
  have hzE : pBC E z ≠ 0 := (_root_.map_ne_zero (pBC E)).mpr hz
  have hord : ((pBC E z : puiseuxField E) : HahnSeries ℚ E).order = (z : HahnSeries ℚ L).order :=
    WithTop.coe_injective (by
      rw [HahnSeries.order_eq_orderTop_of_ne_zero (Subtype.coe_ne_coe.mpr hzE),
        HahnSeries.order_eq_orderTop_of_ne_zero (Subtype.coe_ne_coe.mpr hz),
        orderTop_puiseuxBaseChange])
  rw [puiseuxLeadCoeff_def, puiseuxLeadCoeff_def, hord, coeff_puiseuxBaseChange]

omit [Algebra K A] [IsScalarTower K A L] in
private theorem eval_theta_baseChange (ψL : RatFunc L →ₐ[L] puiseuxField L)
    (ψE : RatFunc E →ₐ[E] puiseuxField E) (hX : ψE RatFunc.X = pBC E (ψL RatFunc.X))
    (θ : A[X][Y]) (y : puiseuxField K) :
    (θ.map ((ψE.toRingHom.comp (algebraMap E[X] (RatFunc E))).comp mRH(A, E))).eval (pBC E y) =
      pBC E ((θ.map ((ψL.toRingHom.comp (algebraMap L[X] (RatFunc L))).comp mRH(A, L))).eval
        (pBC L y)) := by
  have hhom : (ψE.toRingHom.comp (algebraMap E[X] (RatFunc E))).comp mRH(A, E) =
      (pBC E).toRingHom.comp ((ψL.toRingHom.comp (algebraMap L[X] (RatFunc L))).comp mRH(A, L)) :=
    Polynomial.ringHom_ext' (RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← RatFunc.algebraMap_eq_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply A L E a]; rfl)
      (by simpa [RingHom.comp_apply, RatFunc.algebraMap_X] using hX)
  have hy : pBC E y = pBC E (pBC L y) := Subtype.ext (HahnSeries.ext (funext fun _ ↦ by
    simp only [coeff_puiseuxBaseChange, IsScalarTower.algebraMap_apply K L E]))
  rw [hhom, ← Polynomial.map_map, hy, ← puiseuxBaseChange_eval (L := L) (E := E)]

section MainIntegralTheorems
variable [IsAlgClosed K] [DecidableEq K] [IsAlgClosed L] (D_L : Derivation K L L) {χ : K[X][Y]}
  (hχ : χ.Monic) (hn : 1 ≤ χ.natDegree) (hdiscr : χ.discr ≠ 0) {θ : A[X][Y]} (f₁ : K[X][Y])
  {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) {F : A[X]}
  (hfact : abelResultant χ θ = F₀.map (algebraMap K A) * F)
  (hF_tr : ∀ x₀ : L, aeval x₀ F = 0 → Transcendental K x₀)
  (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
  {ι : Type*} (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
  (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ χ.aevalAeval (x i) (y i) = 0 ∧
    θ.aevalAeval (x i) (y i) = 0)
  (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → χ.aevalAeval x₀ y₀ = 0 →
    θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀)
  {κ_fin : Type*} (s_fin : Finset κ_fin) (y_fin : K → κ_fin → puiseuxField K)
  (hy_fin_inj : ∀ β ∈ (f₂ * F₀).roots.toFinset, Set.InjOn (y_fin β) (s_fin : Set κ_fin))
  (hy_fin_split : ∀ β ∈ (f₂ * F₀).roots.toFinset,
    χ.map ((ratFuncToPuiseuxAt β).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
      ∏ l ∈ s_fin, (X - C (y_fin β l)))
  {κ_inf : Type*} (s_inf : Finset κ_inf) (y_inf : κ_inf → puiseuxField K)
  (hy_inf_inj : Set.InjOn y_inf (s_inf : Set κ_inf))
  (hy_inf_split : χ.map ((ratFuncToPuiseuxInfty K).toRingHom.comp (algebraMap K[X] (RatFunc K))) =
    ∏ l ∈ s_inf, (X - C (y_inf l)))
include hχ hn hdiscr hf₂ hF₀ hfact hF_tr hcop hinjI hsolI hfullI hy_fin_inj hy_fin_split
  hy_inf_inj hy_inf_split

/-- **Theorem 4.3 (`\label{justifyint}`, `main.tex:976-1006`)**: Abel's integral formula for
$v = \sum_{i \in I} \int f(x_i, y_i)\,dx_i$. -/
theorem abel_formula_v [CharZero E] (D_E : Derivation K E E)
    (hDE : ∀ z : L, D_E (algebraMap L E z) = algebraMap L E (D_L z)) (L_fin : K → κ_fin → E)
    (hL_fin : ∀ β ∈ (f₂ * F₀).roots.toFinset, ∀ l ∈ s_fin, D_E (L_fin β l) =
      D_E (puiseuxLeadCoeff (abelThetaAt E β θ (y_fin β l))) /
        puiseuxLeadCoeff (abelThetaAt E β θ (y_fin β l)))
    (L_inf : κ_inf → E) (hL_inf : ∀ l ∈ s_inf, D_E (L_inf l) =
      D_E (puiseuxLeadCoeff (abelThetaInfty E θ (y_inf l))) /
        puiseuxLeadCoeff (abelThetaInfty E θ (y_inf l))) {C : E} (hC : D_E C = 0) :
    D_E ((∑ β ∈ (f₂ * F₀).roots.toFinset,
          puiseuxField.residue E (abelHatSAt E β χ θ f₁ f₂ s_fin (y_fin β) (L_fin β))) -
        puiseuxPiInfty (abelHatSInfty E χ θ f₁ f₂ s_inf y_inf L_inf) + C) =
      algebraMap L E (∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D_L (x i)) := by
  classical
  have hFL : F.map (algebraMap A L) ≠ 0 := fun h0 ↦
    not_isCoprime_zero_zero (R := L[X]) (by simpa [h0] using hcop)
  rw [abel_formula_dv D_L hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI hfullI,
    roots_toFinset_map_of_splits (mul_ne_zero hf₂ hF₀),
    Finset.sum_image (fun _ _ _ _ h ↦ (algebraMap K L).injective h), map_add, map_sub, map_sum,
    hC, add_zero, map_sub, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun β hβ ↦ deriv_residue_abelHatSAt D_L D_E hDE hχ hn f₁ hf₂ hF₀
      hFL hfact β s_fin (y_fin β) (hy_fin_inj β hβ) (hy_fin_split β hβ) (L_fin β) (hL_fin β hβ)
  · exact deriv_piInfty_abelHatSInfty D_L D_E hDE hχ hn f₁ hf₂ hF₀ hFL hfact s_inf y_inf
      hy_inf_inj hy_inf_split L_inf hL_inf

omit [Field E] [Algebra K E] [Algebra L E] [Algebra A E] [IsScalarTower K L E]
  [IsScalarTower A L E] in
/-- Unconditional instantiation of Abel's integral formula in `logExtField`.
-/
theorem abel_formula_v_logExtField [CharZero L] :
    let B := (f₂ * F₀).roots.toFinset
    let τ := ({β // β ∈ B} × {l // l ∈ s_fin}) ⊕ {l // l ∈ s_inf}
    have hFL : F.map (algebraMap A L) ≠ 0 := fun h0 ↦
      not_isCoprime_zero_zero (R := L[X]) (by simpa [h0] using hcop)
    let c_units : τ → Lˣ := Sum.elim
      (fun ⟨⟨β, hβ⟩, ⟨l, hl⟩⟩ ↦ Units.mk0 (puiseuxLeadCoeff (abelThetaAt L β θ (y_fin β l)))
        (puiseuxLeadCoeff_ne_zero
          (abelThetaAt_ne_zero β hχ hF₀ hFL hfact s_fin (y_fin β) (hy_fin_split β hβ) hl)))
      (fun ⟨l, hl⟩ ↦ Units.mk0 (puiseuxLeadCoeff (abelThetaInfty L θ (y_inf l)))
        (puiseuxLeadCoeff_ne_zero
          (abelThetaInfty_ne_zero hχ hF₀ hFL hfact s_inf y_inf hy_inf_split hl)))
    let E := logExtField L τ; let D_E : Derivation K E E := logExtDeriv D_L c_units
    let L_fin : K → κ_fin → E := fun β l ↦
      @dite E (β ∈ B ∧ l ∈ s_fin) (Classical.propDecidable _)
        (fun h ↦ logGen L τ (Sum.inl (⟨β, h.1⟩, ⟨l, h.2⟩))) (fun _ ↦ 0)
    let L_inf : κ_inf → E := fun l ↦
      @dite E (l ∈ s_inf) (Classical.propDecidable _)
        (fun hl ↦ logGen L τ (Sum.inr ⟨l, hl⟩)) (fun _ ↦ 0)
    D_E ((∑ β ∈ B, puiseuxField.residue E (abelHatSAt E β χ θ f₁ f₂ s_fin (y_fin β) (L_fin β))) -
        puiseuxPiInfty (abelHatSInfty E χ θ f₁ f₂ s_inf y_inf L_inf)) =
      algebraMap L E (∑ i ∈ I, (f₁.aevalAeval (x i) (y i) /
        (aeval (x i) f₂ * χ.derivative.aevalAeval (x i) (y i))) * D_L (x i)) := by
  intro B τ hFL c_units E D_E L_fin L_inf
  have hat_bc (β : K) (z : puiseuxField K) : abelThetaAt E β θ z = pBC E (abelThetaAt L β θ z) :=
    eval_theta_baseChange (ratFuncToPuiseuxAt (algebraMap K L β))
      (ratFuncToPuiseuxAt (algebraMap K E β)) (by
        rw [IsScalarTower.algebraMap_apply K L E β, ← ratFuncToPuiseuxAt_ratFuncBaseChange,
          ratFuncBaseChange_X]) θ z
  have hinf_bc (z : puiseuxField K) : abelThetaInfty E θ z = pBC E (abelThetaInfty L θ z) :=
    eval_theta_baseChange (ratFuncToPuiseuxInfty L) (ratFuncToPuiseuxInfty E)
      (by rw [← ratFuncToPuiseuxInfty_ratFuncBaseChange (K := L) (F := E) RatFunc.X,
        ratFuncBaseChange_X]) θ z
  have hmain := abel_formula_v D_L hχ hn hdiscr f₁ hf₂ hF₀ hfact hF_tr hcop I x y hinjI hsolI
    hfullI s_fin y_fin hy_fin_inj hy_fin_split s_inf y_inf hy_inf_inj hy_inf_split D_E
    (fun z ↦ logExtDeriv_algebraMap D_L c_units z) L_fin
    (fun β hβ l hl ↦ by
      dsimp only [L_fin]; rw [dite_eq_left ⟨hβ, hl⟩, hat_bc, puiseuxLeadCoeff_puiseuxBaseChange]
      dsimp only [D_E]; rw [logExtDeriv_logGen, logExtDeriv_algebraMap, map_div₀]; rfl) L_inf
    (fun l hl ↦ by
      dsimp only [L_inf]; rw [dite_eq_left hl, hinf_bc, puiseuxLeadCoeff_puiseuxBaseChange]
      dsimp only [D_E]; rw [logExtDeriv_logGen, logExtDeriv_algebraMap, map_div₀]; rfl)
    D_E.map_zero
  rwa [add_zero] at hmain
end MainIntegralTheorems
end AbelFormulaBridge

section RemarkAffineLinear
/-- `mvAffineLinearSubmodule K σ` equals the $K$-span of $1$ and $(X_s)_{s \in \sigma}$. -/
theorem mvAffineLinearSubmodule_eq_span (K σ : Type*) [CommSemiring K] :
    mvAffineLinearSubmodule K σ =
      Submodule.span K (insert 1 (Set.range (MvPolynomial.X : σ → MvPolynomial σ K))) := by
  refine le_antisymm (fun P hP ↦ ?_) (Submodule.span_le.mpr ?_)
  · classical
    rw [P.as_sum]; refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hm_deg : ∑ x ∈ m.support, m x ≤ 1 :=
      (MvPolynomial.le_totalDegree hm).trans (mem_mvAffineLinearSubmodule_iff.mp hP)
    rcases m.support.eq_empty_or_nonempty with he | ⟨s, hs⟩
    · rw [Finsupp.support_eq_empty.mp he, show MvPolynomial.monomial 0 (P.coeff 0) =
          P.coeff 0 • (1 : MvPolynomial σ K) by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]; rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · have hsp := Finset.add_sum_erase m.support (fun x ↦ m x) hs
      have hs1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have her : ∑ x ∈ m.support.erase s, m x = 0 := by omega
      have hm_eq : m = Finsupp.single s 1 := Finsupp.ext fun t ↦ by
        rcases eq_or_ne t s with rfl | hts; · simp; omega
        rw [Finsupp.single_eq_of_ne hts]; by_contra ht0
        exact ht0 (Finset.sum_eq_zero_iff.mp her t
          (Finset.mem_erase.mpr ⟨hts, Finsupp.mem_support_iff.mpr ht0⟩))
      rw [hm_eq, show MvPolynomial.monomial (Finsupp.single s 1) (P.coeff (Finsupp.single s 1)) =
          P.coeff (Finsupp.single s 1) • MvPolynomial.X s by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  · rintro _ (rfl | ⟨s, rfl⟩)
    · exact (MvPolynomial.C_1 : MvPolynomial.C (1 : K) = 1) ▸
        C_mem_mvAffineLinearSubmodule (K := K) (σ := σ) 1
    · exact X_mem_mvAffineLinearSubmodule s

/-- **Remark 4.4 (`main.tex:1008-1010`)**: When $\theta \in (K[\underline{a}])[X][Y]$ has
affine-linear coefficients in $\underline{a}$, every `puiseuxLeadCoeff` in Theorem 4.3 lies in the
$K$-span of $1$ and $(X_s)_{s \in \sigma}$. -/
theorem abel_formula_v_logs_mem_affineLinear {K F σ : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (MvPolynomial σ K) F] [IsScalarTower K (MvPolynomial σ K) F] (β : K)
    (y : puiseuxField K) (θ : (MvPolynomial σ K)[X][Y])
    (hθ : ∀ q p, (θ.coeff q).coeff p ∈ mvAffineLinearSubmodule K σ) :
    let V := Submodule.span K (insert 1 (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)))
    puiseuxLeadCoeff (abelThetaAt F β θ y) ∈
        algebraMap (MvPolynomial σ K) F '' (V : Set (MvPolynomial σ K)) ∧
      puiseuxLeadCoeff (abelThetaInfty F θ y) ∈
        algebraMap (MvPolynomial σ K) F '' (V : Set (MvPolynomial σ K)) := by
  intro V; have hθ' := fun q p ↦ mem_mvAffineLinearSubmodule_iff.mp (hθ q p)
  have hbiv (ψK : RatFunc K →ₐ[K] puiseuxField K) (ψF : RatFunc F →ₐ[F] puiseuxField F)
      (hX : ψF RatFunc.X = pBC F (ψK RatFunc.X)) :
      (θ.map ((ψF.toRingHom.comp (algebraMap F[X] (RatFunc F))).comp
        mRH(MvPolynomial σ K, F))).eval (pBC F y) =
      bivarEval ((algebraMap F (puiseuxField F)).comp (algebraMap (MvPolynomial σ K) F))
        (pBC F (ψK RatFunc.X)) (pBC F y) θ := by
    rw [bivarEval_def, Polynomial.eval_map]; congr 1
    exact Polynomial.ringHom_ext'
      (RingHom.ext fun _ ↦ by simp [RingHom.comp_apply, ← RatFunc.algebraMap_eq_C])
      (by simpa [RingHom.comp_apply, RatFunc.algebraMap_X] using hX)
  dsimp only [V]; rw [← mvAffineLinearSubmodule_eq_span K σ, abelThetaAt_def, abelThetaInfty_def]
  dsimp only
  rw [hbiv (ratFuncToPuiseuxAt β) (ratFuncToPuiseuxAt (algebraMap K F β))
      (by rw [← ratFuncToPuiseuxAt_ratFuncBaseChange β RatFunc.X, ratFuncBaseChange_X]),
    hbiv (ratFuncToPuiseuxInfty K) (ratFuncToPuiseuxInfty F)
      (by rw [← ratFuncToPuiseuxInfty_ratFuncBaseChange (F := F) RatFunc.X, ratFuncBaseChange_X])]
  exact ⟨(puiseuxLeadCoeff_mem_affineLinear _ y θ hθ').1,
    (puiseuxLeadCoeff_mem_affineLinear _ y θ hθ').1⟩
end RemarkAffineLinear

private theorem orderTop_puiseuxFormalLog_nonneg {F : Type*} [Field F] [CharZero F] (L_c : F)
    (z : puiseuxField F) : ((0 : ℚ) : WithTop ℚ) ≤ ordT(pLog L_c z) := by
  by_cases hz : (pLog L_c z : HahnSeries ℚ F) = 0; · simp [hz]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hz, WithTop.coe_le_coe]
  by_contra! hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hz (coeff_puiseuxFormalLog_eq_zero_of_neg _ _ hlt)

/-! ### Section 2: Proposition 5.3(1) Full Constancy (`dv = 0` and `D v = 0`) -/

section OmegaConstancy
private theorem inftyHom_eq_aeval_puiseuxX {K : Type*} [Field K] :
    polyInf(K) = (aeval (puiseuxX K)).toRingHom :=
  Polynomial.ringHom_ext' (RingHom.ext fun _ ↦ by
    simp [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C])
    (by simp [RingHom.comp_apply, RatFunc.algebraMap_X, puiseuxX_def])

private theorem eval_bivarPoly_infty {K : Type*} [Field K] (P : MvPolynomial (Fin 2) K)
    (y : puiseuxField K) :
    ((bivarPoly P).map polyInf(K)).eval y = MvPolynomial.aeval ![puiseuxX K, y] P := by
  let φ₁ := (evalRingHom y).comp ((mapRingHom (aeval (puiseuxX K)).toRingHom).comp
    (Polynomial.Bivariate.equivMvPolynomial K).symm.toRingHom)
  have h : φ₁ = (MvPolynomial.aeval ![puiseuxX K, y]).toRingHom := MvPolynomial.ringHom_ext
    (fun _ ↦ by simp [φ₁, RingHom.comp_apply])
    (fun i ↦ by fin_cases i <;> simp [φ₁, RingHom.comp_apply])
  rw [bivarPoly_def, inftyHom_eq_aeval_puiseuxX]; exact DFunLike.congr_fun h P

private theorem roots_eq_zero_of_natDegree_eq_zero {L : Type*} [Field L] {P : L[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree = 0) : P.roots = 0 := by
  rw [eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
  exact (roots_eq_zero_iff_not_isRoot hP).mpr fun _ hx ↦ C_ne_zero.mp hP (by simpa using hx)

private theorem abelBranchFactorInfty_eq_omega {K : Type*} [Field K]
    {χ f₁_mv : MvPolynomial (Fin 2) K} {y_inf : Fin (bivarPoly χ).natDegree → puiseuxField K}
    (hprod : (bivarPoly χ).map (aeval (puiseuxX K)).toRingHom = ∏ ℓ, (X - C (y_inf ℓ)))
    {f₂ : K[X]} (hf₂_deg : f₂.natDegree = 0) (ℓ : Fin (bivarPoly χ).natDegree) :
    abelBranchFactorInfty (bivarPoly χ) (bivarPoly f₁_mv) f₂ (y_inf ℓ) =
      MvPolynomial.aeval ![puiseuxX K, y_inf ℓ] ((f₂.coeff 0)⁻¹ • f₁_mv) /
        ∏ k ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf k) := by
  rw [abelBranchFactorInfty_def]; dsimp only
  rw [eval_bivarPoly_infty, inftyHom_eq_aeval_puiseuxX, ← derivative_map, hprod,
    eval_derivative_prod_X_sub_C, map_smul, Algebra.smul_def]
  conv_lhs => arg 2; arg 1; rw [eq_C_of_natDegree_eq_zero hf₂_deg]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_inv₀]; field_simp

private theorem puiseuxBaseChange_eq_mapRingHom {K M : Type*} [Field K] [Field M] [Algebra K M]
    (z : puiseuxField K) : pBC M z = puiseuxMapRingHom (algebraMap K M) z :=
  Subtype.ext (HahnSeries.ext (funext fun _ ↦ by simp))

variable {K A L E : Type*} [Field K] [CommRing A] [Field L] [Field E] [Algebra K A] [Algebra K L]
  [Algebra A L] [IsScalarTower K A L] [Algebra K E] [Algebra A E]
  {χ f₁_mv : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
  (hn : 1 ≤ (bivarPoly χ).natDegree) (y_inf : Fin (bivarPoly χ).natDegree → puiseuxField K)
  (hy : HasDistinctHighestTerms y_inf)
  (hprod : (bivarPoly χ).map (aeval (puiseuxX K)).toRingHom = ∏ ℓ, (X - C (y_inf ℓ)))
  (hslopes : ∀ ℓ, puiseuxExp (hy.ne_zero ℓ) = curveSlopes χ ℓ) (hf₁ : f₁_mv ∈ abelOmegaPolySpace χ)
include hmon h0 hn hy hprod hslopes hf₁

omit [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] in
/-- Vanishing of $\varPi(\widehat{S}_\infty)$ and $D_E v = 0$ (`v = C`) on $\Omega$ when
$\deg(f_2 F_0) = 0$ (`main.tex:1209-1217, 1389-1402`). -/
theorem abel_v_deriv_eq_zero_of_mem_omega [DecidableEq K] [CharZero E] (θ : A[X][Y])
    {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) (hconst : (f₂ * F₀).natDegree = 0)
    {κ_fin : Type*} (s_fin : Finset κ_fin) (y_fin : K → κ_fin → puiseuxField K)
    (L_fin : K → κ_fin → E) (L_inf : Fin (bivarPoly χ).natDegree → E) (C : E) :
    let v := (∑ β ∈ (f₂ * F₀).roots.toFinset, puiseuxField.residue E
        (abelHatSAt E β (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ s_fin (y_fin β) (L_fin β))) -
      puiseuxPiInfty
        (abelHatSInfty E (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ Finset.univ y_inf L_inf) + C
    (f₂ * F₀).roots.toFinset = ∅ ∧
      puiseuxPiInfty (abelHatSInfty E (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ Finset.univ y_inf L_inf)
        = 0 ∧ v = C ∧ ∀ D_E : Derivation K E E, D_E C = 0 → D_E v = 0 := by
  intro v
  have hroots : (f₂ * F₀).roots.toFinset = ∅ := by
    rw [roots_eq_zero_of_natDegree_eq_zero (mul_ne_zero hf₂ hF₀) hconst]; simp
  have hf₂_deg : f₂.natDegree = 0 := by have := natDegree_mul hf₂ hF₀; omega
  have hw_le (ℓ) : puiseuxHighestExp (pLog (L_inf ℓ) (abelThetaInfty E θ (y_inf ℓ))) ≤ (0 : ℚ) := by
    set w := pLog (L_inf ℓ) (abelThetaInfty E θ (y_inf ℓ))
    by_cases hw0 : w = 0; · simp [hw0]
    rw [puiseuxHighestExp_of_ne_zero hw0, WithBot.coe_le_coe, puiseuxExp_def, neg_nonpos,
      ← WithTop.coe_le_coe, HahnSeries.order_eq_orderTop_of_ne_zero (Subtype.coe_ne_coe.mpr hw0)]
    exact orderTop_puiseuxFormalLog_nonneg _ _
  have hpi0 : puiseuxPiInfty
      (abelHatSInfty E (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ Finset.univ y_inf L_inf) = 0 := by
    rw [abelHatSInfty_def, puiseuxPiInfty_def, ← puiseuxPi_apply]
    simp_rw [abelBranchFactorInfty_eq_omega hprod hf₂_deg, puiseuxBaseChange_eq_mapRingHom]
    exact (newton_corollary_pi_zero hmon h0 hn y_inf hy hslopes
      ((abelOmegaPolySpace χ).smul_mem (f₂.coeff 0)⁻¹ hf₁) _ hw_le).2
  exact ⟨hroots, hpi0, by simp [v, hroots, hpi0], fun _ hC ↦ by simp [v, hroots, hpi0, hC]⟩

section WithIntersection
variable [IsAlgClosed L] [DecidableEq L] (D_L : Derivation K L L) (hdiscr : (bivarPoly χ).discr ≠ 0)
  {θ : A[X][Y]} {f₂ F₀ : K[X]} (hf₂ : f₂ ≠ 0) (hF₀ : F₀ ≠ 0) (hconst : (f₂ * F₀).natDegree = 0)
  {F : A[X]} (hfact : abelResultant (bivarPoly χ) θ = F₀.map (algebraMap K A) * F)
  (hF_tr : ∀ x₀ : L, aeval x₀ F = 0 → Transcendental K x₀)
  (hcop : IsCoprime (F.map (algebraMap A L)) (F.map (algebraMap A L)).derivative)
  {ι : Type*} (I : Finset ι) (x y : ι → L) (hinjI : Set.InjOn (fun i ↦ (x i, y i)) (I : Set ι))
  (hsolI : ∀ i ∈ I, Transcendental K (x i) ∧ (bivarPoly χ).aevalAeval (x i) (y i) = 0 ∧
    θ.aevalAeval (x i) (y i) = 0)
  (hfullI : ∀ x₀ y₀ : L, Transcendental K x₀ → (bivarPoly χ).aevalAeval x₀ y₀ = 0 →
    θ.aevalAeval x₀ y₀ = 0 → ∃ i ∈ I, x i = x₀ ∧ y i = y₀)
include hdiscr hf₂ hF₀ hconst hfact hF_tr hcop hinjI hsolI hfullI

omit [Field E] [Algebra K E] [Algebra A E] in
/-- Vanishing of $\varPi(S) = 0$ (`\eqref{Pizero}`) and $dv = 0$ on $\Omega$ when
$\deg(f_2 F_0) = 0$. -/
theorem abel_dv_eq_zero_of_mem_omega :
    ((f₂ * F₀).map (algebraMap K L)).roots.toFinset = ∅ ∧
      ratFuncPi (abelRatFuncS D_L (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ F₀ F) = 0 ∧
      ∑ i ∈ I, ((bivarPoly f₁_mv).aevalAeval (x i) (y i) /
        (aeval (x i) f₂ * (bivarPoly χ).derivative.aevalAeval (x i) (y i))) * D_L (x i) = 0 := by
  have hFL : F.map (algebraMap A L) ≠ 0 := fun hz ↦
    not_isCoprime_zero_zero (R := L[X]) (by simpa [hz] using hcop)
  have hrootsL : ((f₂ * F₀).map (algebraMap K L)).roots.toFinset = ∅ := by
    have hdegL : ((f₂ * F₀).map (algebraMap K L)).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_map_le.trans (hconst ▸ le_rfl))
    rw [roots_eq_zero_of_natDegree_eq_zero (Polynomial.map_ne_zero (mul_ne_zero hf₂ hF₀)) hdegL]
    simp
  have hf₂_deg : f₂.natDegree = 0 := by have := natDegree_mul hf₂ hF₀; omega
  have hinj_y : Set.InjOn y_inf ((Finset.univ : Finset (Fin (bivarPoly χ).natDegree)) : Set _) :=
    fun _ _ _ _ hij ↦ by_contra fun hne ↦ hy.sub_ne_zero hne (sub_eq_zero.mpr hij)
  have hbridge := (theta_ne_zero_and_sum_eq_of_puiseuxHom (E := L) hmon θ hF₀ hFL hfact
    (ratFuncToPuiseuxInfty L).toRingHom _ puiseuxInfty_comm_poly Finset.univ y_inf
    (by rwa [inftyHom_eq_aeval_puiseuxX])).2 hn hf₂ D_L (bivarPoly f₁_mv) hinj_y
  have hbcL (g : RatFunc L) : ratFuncBaseChange L g = g := by
    rw [← RatFunc.num_div_denom g, map_div₀, ratFuncBaseChange_algebraMap_polynomial,
      ratFuncBaseChange_algebraMap_polynomial, Algebra.algebraMap_self, Polynomial.map_id,
      Polynomial.map_id, RatFunc.num_div_denom]
  let φL := polyInf(L)
  have hw_le (ℓ) : puiseuxHighestExp ((((deltaBivariate D_L θ).map (φL.comp mRH(L, L))).eval
      (pBC L (y_inf ℓ))) / (θ.map (φL.comp mRH(A, L))).eval (pBC L (y_inf ℓ))) ≤ (0 : ℚ) := by
    rw [← puiseuxMapCoeffs_eval_theta (E := L) D_L D_L (fun _ ↦ rfl) φL
      (fun _ ↦ by simp [φL, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C])
      (by simp [φL, RatFunc.algebraMap_X]) θ (y_inf ℓ)]
    refine puiseuxHighestExp_div_le_zero_of_le ?_
    set z := (θ.map (φL.comp mRH(A, L))).eval (pBC L (y_inf ℓ))
    by_cases hdz : pMC D_L z = 0; · simp [hdz]
    have hz0 : z ≠ 0 := fun h ↦ hdz (by simp [h])
    rw [puiseuxHighestExp_of_ne_zero hdz, puiseuxHighestExp_of_ne_zero hz0, WithBot.coe_le_coe,
      puiseuxExp_def, puiseuxExp_def, neg_le_neg_iff]
    exact (HahnSeries.le_order_iff_forall (Subtype.coe_ne_coe.mpr hdz)).mpr fun _ hq ↦ by
      rw [coeff_puiseuxMapCoeffs, HahnSeries.coeff_eq_zero_of_lt_order hq, map_zero]
  have hf_b (ℓ) : pBC L (abelBranchFactorInfty (bivarPoly χ) (bivarPoly f₁_mv) f₂ (y_inf ℓ)) =
      puiseuxMapRingHom (algebraMap K L) (MvPolynomial.aeval ![puiseuxX K, y_inf ℓ]
        ((f₂.coeff 0)⁻¹ • f₁_mv) / ∏ k ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf k)) := by
    rw [abelBranchFactorInfty_eq_omega hprod hf₂_deg, puiseuxBaseChange_eq_mapRingHom]
  have hpi_rat : ratFuncPi (abelRatFuncS D_L (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ F₀ F) = 0 := by
    rw [← puiseuxPiInfty_ratFuncToPuiseuxInfty, ← hbcL (abelRatFuncS _ _ _ _ _ _ _),
      puiseuxPiInfty_def, ← puiseuxPi_apply]
    change puiseuxPi ((ratFuncToPuiseuxInfty L).toRingHom _) = 0
    rw [← hbridge]; simp_rw [show ∀ ℓ, ((bivarPoly f₁_mv).map _).eval (y_inf ℓ) / (_ * _) =
      abelBranchFactorInfty (bivarPoly χ) (bivarPoly f₁_mv) f₂ (y_inf ℓ) from fun _ ↦ rfl, hf_b]
    exact (newton_corollary_pi_zero hmon h0 hn y_inf hy hslopes
      ((abelOmegaPolySpace χ).smul_mem (f₂.coeff 0)⁻¹ hf₁) _ hw_le).2
  have hdv := abel_formula_dv D_L hmon hn hdiscr (bivarPoly f₁_mv) hf₂ hF₀ hfact hF_tr hcop I x y
    hinjI hsolI hfullI
  exact ⟨hrootsL, hpi_rat, by rw [hdv, hrootsL, hpi_rat]; simp⟩

/-- **Proposition 5.3(1) (`\label{NewtonCor}`, `main.tex:1389-1402`)**: Full constancy of Abel's
differential $dv = 0$ and Abel's integral $v = C$ (`D_E v = 0`) for every form in $\Omega$. -/
theorem abel_dv_and_v_const_of_mem_omega [DecidableEq K] [CharZero E] (D_E : Derivation K E E)
    {κ_fin : Type*} (s_fin : Finset κ_fin) (y_fin : K → κ_fin → puiseuxField K)
    (L_fin : K → κ_fin → E) (L_inf : Fin (bivarPoly χ).natDegree → E) {C : E} (hC : D_E C = 0) :
    let v := (∑ β ∈ (f₂ * F₀).roots.toFinset, puiseuxField.residue E
        (abelHatSAt E β (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ s_fin (y_fin β) (L_fin β))) -
      puiseuxPiInfty
        (abelHatSInfty E (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ Finset.univ y_inf L_inf) + C
    ((f₂ * F₀).map (algebraMap K L)).roots.toFinset = ∅ ∧
      puiseuxPiInfty
        (abelHatSInfty E (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ Finset.univ y_inf L_inf) = 0 ∧
      ratFuncPi (abelRatFuncS D_L (bivarPoly χ) θ (bivarPoly f₁_mv) f₂ F₀ F) = 0 ∧
      (∑ i ∈ I, ((bivarPoly f₁_mv).aevalAeval (x i) (y i) /
          (aeval (x i) f₂ * (bivarPoly χ).derivative.aevalAeval (x i) (y i))) * D_L (x i) = 0) ∧
      v = C ∧ D_E v = 0 := by
  intro v
  obtain ⟨hrL, hpiR, hdv⟩ := abel_dv_eq_zero_of_mem_omega hmon h0 hn y_inf hy hprod hslopes hf₁ D_L
    hdiscr hf₂ hF₀ hconst hfact hF_tr hcop I x y hinjI hsolI hfullI
  obtain ⟨_, hpiH, hvC, hDv⟩ := abel_v_deriv_eq_zero_of_mem_omega (E := E) hmon h0 hn y_inf hy hprod
    hslopes hf₁ θ hf₂ hF₀ hconst s_fin y_fin L_fin L_inf C
  exact ⟨hrL, hpiH, hpiR, hdv, hvC, hDv D_E hC⟩
end WithIntersection
end OmegaConstancy

/-! ### Section 3: Elliptic Examples 4.5 and 4.6 -/

section EllipticIntegralExamples
local notation "sP" => puiseuxField.single

section SqrtBranch
variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

private theorem exists_sqrtOneAddCube :
    ∃ y : puiseuxField K, y ^ 2 = 1 + sP K 3 1 ∧ hCf(y, 0) = 1 ∧ (3 : WithTop ℚ) ≤ ordT(y - 1) ∧
      hCf(y, 3) = 1 / 2 ∧ ((0 : ℚ) : WithTop ℚ) ≤ ordT(y⁻¹) := by
  have ord0 {z : puiseuxField K} (hc : hCf(z, 0) ≠ 0) (hn : ∀ q < 0, hCf(z, q) = 0) :
      (z : HahnSeries ℚ K).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    ((HahnSeries.le_order_iff_forall fun h ↦ hc (by simp [h])).mpr hn)
  let u : puiseuxField K := 1 + sP K 3 1
  have hu_c0 : hCf(u, 0) = 1 := by
    simp [u, IntermediateField.coe_add, puiseuxField.coe_single, HahnSeries.coeff_one]
  have hu_ord : (u : HahnSeries ℚ K).order = 0 := ord0 (hu_c0.symm ▸ one_ne_zero) fun q hq ↦ by
    simp [u, IntermediateField.coe_add, puiseuxField.coe_single, HahnSeries.coeff_one, ne_of_lt hq,
      show q ≠ 3 by linarith]
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C u : (puiseuxField K)[X])
    (by rw [degree_X_pow_sub_C (by positivity)]; norm_num)
  have hr_sq : r ^ 2 = u := sub_eq_zero.mp (by simpa [IsRoot.def] using hr_root)
  have hr_ne : (r : HahnSeries ℚ K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr fun h0 ↦
    one_ne_zero (by rw [← hu_c0, ← hr_sq, h0, zero_pow two_ne_zero]; simp)
  have hsq : (r : HahnSeries ℚ K) * (r : HahnSeries ℚ K) = (u : HahnSeries ℚ K) := by
    rw [← IntermediateField.coe_mul, ← sq, hr_sq]
  have hr_ord : (r : HahnSeries ℚ K).order = 0 := by
    have hm := HahnSeries.order_mul hr_ne hr_ne; rw [hsq, hu_ord] at hm; linarith
  have hlc_sq : hCf(r, 0) ^ 2 = 1 := by
    have h1 := HahnSeries.leadingCoeff_mul (r : HahnSeries ℚ K) (r : HahnSeries ℚ K)
    rw [hsq, HahnSeries.leadingCoeff_eq, hu_ord, hu_c0, HahnSeries.leadingCoeff_eq, hr_ord,
      ← sq] at h1; exact h1.symm
  obtain ⟨y, hy_sq, hy_ord, hy_c0⟩ :
      ∃ y : puiseuxField K, y ^ 2 = u ∧ (y : HahnSeries ℚ K).order = 0 ∧ hCf(y, 0) = 1 := by
    rcases sq_eq_one_iff.mp hlc_sq with hc1 | hc_n1; · exact ⟨r, hr_sq, hr_ord, hc1⟩
    exact ⟨-r, by rw [neg_sq, hr_sq], by rw [NegMemClass.coe_neg, HahnSeries.order_neg, hr_ord],
      by rw [NegMemClass.coe_neg, HahnSeries.coeff_neg, hc_n1, neg_neg]⟩
  have hprod : (y - 1) * (y + 1) = sP K 3 1 := by linear_combination hy_sq
  have hy1_c0 : hCf(y + 1, 0) = 2 := by
    rw [IntermediateField.coe_add, IntermediateField.coe_one, HahnSeries.coeff_add, hy_c0,
      HahnSeries.coeff_one]; norm_num
  have hy1_ne : ((y + 1 : puiseuxField K) : HahnSeries ℚ K) ≠ 0 := fun h0 ↦
    two_ne_zero (by simpa [h0] using hy1_c0.symm)
  have hy1_ord : ((y + 1 : puiseuxField K) : HahnSeries ℚ K).order = 0 :=
    ord0 (hy1_c0.symm ▸ two_ne_zero) fun q hq ↦ by
      rw [IntermediateField.coe_add, IntermediateField.coe_one, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_order (hy_ord ▸ hq)]
      simp [HahnSeries.coeff_one, ne_of_lt hq]
  have hp := congrArg Subtype.val hprod; rw [IntermediateField.coe_mul] at hp
  have hym1_ne : ((y - 1 : puiseuxField K) : HahnSeries ℚ K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, puiseuxField.coe_single] at hp
    exact HahnSeries.single_ne_zero one_ne_zero hp.symm
  have hym1_ord : ((y - 1 : puiseuxField K) : HahnSeries ℚ K).order = 3 := by
    have hm := HahnSeries.order_mul hym1_ne hy1_ne
    rw [hp, puiseuxField.coe_single, HahnSeries.order_single one_ne_zero, hy1_ord, add_zero] at hm
    exact hm.symm
  have hlc := HahnSeries.leadingCoeff_mul ((y - 1 : puiseuxField K) : HahnSeries ℚ K)
    ((y + 1 : puiseuxField K) : HahnSeries ℚ K)
  rw [hp, puiseuxField.coe_single, HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero,
    HahnSeries.coeff_single_same, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hym1_ord,
    hy1_ord, hy1_c0, AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, IntermediateField.coe_one,
    show (1 : HahnSeries ℚ K).coeff 3 = 0 by simp [HahnSeries.coeff_one], sub_zero] at hlc
  have hy_ne : y ≠ 0 := fun h0 ↦ (one_ne_zero (α := K)) (by simpa [h0] using hy_c0.symm)
  have hinv_ne := Subtype.coe_ne_coe.mpr (inv_ne_zero hy_ne)
  have h0 := HahnSeries.order_mul (Subtype.coe_ne_coe.mpr hy_ne) hinv_ne
  rw [show (y : HahnSeries ℚ K) * (y⁻¹ : puiseuxField K) = 1 by
      rw [← IntermediateField.coe_mul, mul_inv_cancel₀ hy_ne, IntermediateField.coe_one],
    HahnSeries.order_one, hy_ord, zero_add] at h0
  refine ⟨y, hy_sq, hy_c0, ?_, by linear_combination -hlc / 2, ?_⟩
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hym1_ne, hym1_ord]; norm_cast
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne, ← h0]

/-- Canonical Puiseux branch $\mathscr{Y}_0 = \sqrt{1 + x^3}$ at $x = 0$ (`main.tex:1038`). -/
def sqrtOneAddCube : puiseuxField K := (exists_sqrtOneAddCube K).choose

/-- Defining square equation `(sqrtOneAddCube K)^2 = 1 + t^3`. -/
@[simp] theorem sqrtOneAddCube_sq : sqrtOneAddCube K ^ 2 = 1 + puiseuxField.single K 3 1 :=
  (exists_sqrtOneAddCube K).choose_spec.1

/-- Constant coefficient `(sqrtOneAddCube K).coeff 0 = 1`. -/
@[simp] theorem coeff_zero_sqrtOneAddCube :
    ((sqrtOneAddCube K : puiseuxField K) : HahnSeries ℚ K).coeff 0 = 1 :=
  (exists_sqrtOneAddCube K).choose_spec.2.1

/-- Valuation and degree-`3` coefficient of `sqrtOneAddCube K - 1` (`main.tex:1038`). -/
theorem orderTop_and_coeff_sqrtOneAddCube :
    (3 : WithTop ℚ) ≤ ((sqrtOneAddCube K - 1 : puiseuxField K) : HahnSeries ℚ K).orderTop ∧
      ((sqrtOneAddCube K : puiseuxField K) : HahnSeries ℚ K).coeff 3 = 1 / 2 :=
  ⟨(exists_sqrtOneAddCube K).choose_spec.2.2.1, (exists_sqrtOneAddCube K).choose_spec.2.2.2.1⟩

/-- Canonical Puiseux branch $\mathscr{Y}_\infty = x^{3/2} \sqrt{1 + 1/x^3}$ at $x = \infty$
(`main.tex:1075`). -/
def sqrtCubeAddOneInfty : puiseuxField K := puiseuxField.single K (-3 / 2) 1 * sqrtOneAddCube K

/-- Explicit unfolding of `sqrtCubeAddOneInfty`. -/
theorem sqrtCubeAddOneInfty_def :
    sqrtCubeAddOneInfty K = puiseuxField.single K (-3 / 2) 1 * sqrtOneAddCube K := (rfl)

/-- Defining square equation `(sqrtCubeAddOneInfty K)^2 = (puiseuxX K)^3 + 1`. -/
@[simp] theorem sqrtCubeAddOneInfty_sq : sqrtCubeAddOneInfty K ^ 2 = puiseuxX K ^ 3 + 1 := by
  rw [sqrtCubeAddOneInfty_def, mul_pow, sqrtOneAddCube_sq, mul_add, mul_one, puiseuxX_def,
    puiseuxField.single_pow, puiseuxField.single_pow]
  congr 1 <;> apply Subtype.ext <;> simp [IntermediateField.coe_mul, puiseuxField.coe_single,
    HahnSeries.single_mul_single] <;> norm_num
end SqrtBranch

section ValuationHelpers
variable {F : Type*} [Field F]
private theorem ordT_single (q : ℚ) (c : F) : (q : WithTop ℚ) ≤ ordT(sP F q c) := by
  rw [puiseuxField.coe_single]; by_cases hc : c = 0; · simp [hc]
  rw [HahnSeries.orderTop_single hc]
private theorem ordT_mono {u : puiseuxField F} {p q : ℚ} (hpq : p ≤ q)
    (hu : (q : WithTop ℚ) ≤ ordT(u)) : (p : WithTop ℚ) ≤ ordT(u) :=
  (WithTop.coe_le_coe.mpr hpq).trans hu
private theorem ordT_mul {u v : puiseuxField F} {p q r : ℚ} (hu : (p : WithTop ℚ) ≤ ordT(u))
    (hv : (q : WithTop ℚ) ≤ ordT(v)) (hr : r ≤ p + q) : (r : WithTop ℚ) ≤ ordT(u * v) := by
  refine (WithTop.coe_le_coe.mpr hr).trans ?_; rw [IntermediateField.coe_mul, WithTop.coe_add]
  exact (add_le_add hu hv).trans HahnSeries.orderTop_add_le_mul
private theorem ordT_add {u v : puiseuxField F} {p : ℚ} (hu : (p : WithTop ℚ) ≤ ordT(u))
    (hv : (p : WithTop ℚ) ≤ ordT(v)) : (p : WithTop ℚ) ≤ ordT(u + v) := by
  rw [IntermediateField.coe_add]; exact (le_min hu hv).trans HahnSeries.min_orderTop_le_orderTop_add
private theorem hCf_zero_of_ordT {u : puiseuxField F} {p q : ℚ} (hq : q < p)
    (hu : (p : WithTop ℚ) ≤ ordT(u)) : hCf(u, q) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hu)
private theorem sP_mul_sP (p q : ℚ) (u v : F) : sP F p u * sP F q v = sP F (p + q) (u * v) :=
  Subtype.ext <| by simp [IntermediateField.coe_mul, puiseuxField.coe_single,
    HahnSeries.single_mul_single]
private theorem algMap_eq_sP0 (u : F) : algebraMap F (puiseuxField F) u = sP F 0 u := by
  rw [← mul_one (algebraMap _ _ u), ← show sP F 0 (1 : F) = 1 from Subtype.ext (by simp),
    puiseuxField.algebraMap_mul_single, mul_one]

private theorem ordT_logOneAdd_sub {W : puiseuxField F} [CharZero F] {p : ℚ} (hp : 0 < p)
    (hW : (p : WithTop ℚ) ≤ ordT(W)) : ((2 * p : ℚ) : WithTop ℚ) ≤ ordT(puiseuxLogOneAdd W - W) :=
  by
  have hWp : 0 < ordT(W) := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hp) hW
  set R := puiseuxLogOneAdd W - W
  by_cases hR0 : (R : HahnSeries ℚ F) = 0; · simp [hR0]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hR0, WithTop.coe_le_coe]
  refine (HahnSeries.le_order_iff_forall hR0).mpr fun q hq ↦ ?_
  have hlog := coeff_puiseuxLogOneAdd_eq_sum_Icc hWp q 1 (lt_of_lt_of_le
    (by rw [two_nsmul, ← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by linarith))
    (nsmul_le_nsmul_right hW 2))
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.cast_one,
    div_one, pow_one, one_smul] at hlog
  dsimp only [R]; rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hlog, sub_self]
end ValuationHelpers

section EllipticComputations
variable {K F : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F]

omit [CharZero F] in
private theorem sqrtOneAddCube_bc_props :
    let y_0 := pBC F (sqrtOneAddCube K)
    ((3 : ℚ) : WithTop ℚ) ≤ ordT(y_0 - 1) ∧ ((0 : ℚ) : WithTop ℚ) ≤ ordT(y_0⁻¹) ∧
      ((3 : ℚ) : WithTop ℚ) ≤ ordT(y_0⁻¹ - 1) := by
  intro y_0
  have hy_sub : ((3 : ℚ) : WithTop ℚ) ≤ ordT(y_0 - 1) := by
    rw [show y_0 - 1 = pBC F (sqrtOneAddCube K - 1) by simp [y_0], orderTop_puiseuxBaseChange]
    exact_mod_cast (orderTop_and_coeff_sqrtOneAddCube K).1
  have hyinv0 : ((0 : ℚ) : WithTop ℚ) ≤ ordT(y_0⁻¹) := by
    rw [show y_0⁻¹ = pBC F (sqrtOneAddCube K)⁻¹ by simp [y_0], orderTop_puiseuxBaseChange]
    exact (exists_sqrtOneAddCube K).choose_spec.2.2.2.2
  have hy_ne : y_0 ≠ 0 := fun h0 ↦ (one_ne_zero (α := F)) (by
    have hc : hCf(y_0, 0) = 1 := by simp [y_0]
    simpa [h0] using hc.symm)
  have h1y : ((3 : ℚ) : WithTop ℚ) ≤ ordT(1 - y_0) := by
    rw [show (1 - y_0 : puiseuxField F) = -(y_0 - 1) by ring, NegMemClass.coe_neg,
      HahnSeries.orderTop_neg]; exact hy_sub
  exact ⟨hy_sub, hyinv0, by
    rw [show y_0⁻¹ - 1 = (1 - y_0) * y_0⁻¹ by field_simp [hy_ne]]
    exact ordT_mul h1y hyinv0 (by norm_num)⟩

private theorem elliptic_at_zero_branch (a b γ L_γ : F) (hγ : b + γ ≠ 0) :
    let t := sP F 1 1; let iF := algebraMap F (puiseuxField F); let y_0 := pBC F (sqrtOneAddCube K)
    let θ_γ := t ^ 2 + iF a * t + iF b + iF γ * y_0; let q_γ := (1 / y_0) * pLog L_γ θ_γ
    pLC θ_γ = b + γ ∧ hCf(q_γ, 0) = L_γ ∧ hCf(q_γ, 1) = a / (b + γ) := by
  intro t iF y_0 θ_γ q_γ
  obtain ⟨hy_sub, _, hyinv_sub⟩ := sqrtOneAddCube_bc_props (K := K) (F := F)
  let W_t := iF (1 / (b + γ)) * t ^ 2 + iF (γ / (b + γ)) * (y_0 - 1)
  let W_γ := iF (a / (b + γ)) * t + W_t
  have hs1 : iF (a / (b + γ)) * t = sP F 1 (a / (b + γ)) := by
    dsimp only [iF, t]; rw [puiseuxField.algebraMap_mul_single, mul_one]
  have hs2 : iF (1 / (b + γ)) * t ^ 2 = sP F 2 (1 / (b + γ)) := by
    dsimp only [iF, t]; rw [puiseuxField.single_pow, puiseuxField.algebraMap_mul_single]; norm_num
  have hWt : ((2 : ℚ) : WithTop ℚ) ≤ ordT(W_t) := by
    dsimp only [W_t]; rw [hs2, algMap_eq_sP0 (γ / (b + γ))]
    exact ordT_add (ordT_single 2 _) (ordT_mul (ordT_single 0 _) hy_sub (by norm_num))
  have hW1 : ((1 : ℚ) : WithTop ℚ) ≤ ordT(W_γ) := by
    dsimp only [W_γ]; rw [hs1]; exact ordT_add (ordT_single 1 _) (ordT_mono (by norm_num) hWt)
  have hWp : 0 < ordT(W_γ) := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hW1
  have hθ_fac : θ_γ = iF (b + γ) * sP F 0 1 * (1 + W_γ) := by
    have hm (u : F) : iF (b + γ) * iF (u / (b + γ)) = iF u := by
      rw [← map_mul, mul_div_cancel₀ u hγ]
    rw [show sP F 0 (1 : F) = 1 from Subtype.ext (by simp), mul_one]; dsimp only [θ_γ, W_γ, W_t]
    rw [mul_add, mul_one, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hm, hm, hm,
      map_one, map_add]; ring
  obtain ⟨_, hlead, _, htail⟩ := eq_puiseuxLeadCoeff_and_order_and_tail hγ hWp hθ_fac
  let Z_γ := pLog L_γ θ_γ; let rem := W_t + (puiseuxLogOneAdd W_γ - W_γ) + (y_0⁻¹ - 1) * Z_γ
  have hrem2 : ((2 : ℚ) : WithTop ℚ) ≤ ordT(rem) := ordT_add
    (ordT_add hWt (ordT_mono (by norm_num) (ordT_logOneAdd_sub (by norm_num) hW1)))
    (ordT_mul hyinv_sub (orderTop_puiseuxFormalLog_nonneg L_γ θ_γ) (by norm_num))
  have hq_eq : q_γ = sP F 0 L_γ + sP F 1 (a / (b + γ)) + rem := by
    have hZ : Z_γ = sP F 0 L_γ + sP F 1 (a / (b + γ)) + (W_t + (puiseuxLogOneAdd W_γ - W_γ)) := by
      dsimp only [Z_γ]; rw [puiseuxFormalLog_def, htail, ← algMap_eq_sP0 L_γ, ← hs1]
      dsimp only [W_γ, iF]; abel
    calc q_γ = Z_γ + (y_0⁻¹ - 1) * Z_γ := by dsimp only [q_γ]; rw [one_div]; ring
      _ = sP F 0 L_γ + sP F 1 (a / (b + γ)) + rem := by dsimp only [rem]; rw [hZ]; abel
  refine ⟨hlead, ?_, ?_⟩ <;> rw [hq_eq, IntermediateField.coe_add, IntermediateField.coe_add,
    puiseuxField.coe_single, puiseuxField.coe_single, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hCf_zero_of_ordT (by norm_num) hrem2, add_zero]
  · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by norm_num), add_zero]
  · rw [HahnSeries.coeff_single_of_ne (by norm_num), HahnSeries.coeff_single_same, zero_add]

private theorem elliptic_zero_pair (a b c L_pos L_neg : F) (hb_add : b + c ≠ 0)
    (hb_sub : b - c ≠ 0) :
    let t := sP F 1 1; let iF := algebraMap F (puiseuxField F); let y_0 := pBC F (sqrtOneAddCube K)
    let θ_p := t ^ 2 + iF a * t + iF b + iF c * y_0
    let θ_n := t ^ 2 + iF a * t + iF b + iF c * (-y_0)
    let diff := (1 / y_0) * pLog L_pos θ_p - (1 / y_0) * pLog L_neg θ_n
    pLC θ_p = b + c ∧ pLC θ_n = b - c ∧ hCf(diff, 0) = L_pos - L_neg ∧
      hCf(diff, 1) = a / (b + c) - a / (b - c) := by
  intro t iF y_0 θ_p θ_n diff
  have hb_n : b + (-c) ≠ 0 := by rwa [← sub_eq_add_neg]
  have hθ_n : θ_n = t ^ 2 + iF a * t + iF b + iF (-c) * y_0 := by
    dsimp only [θ_n, iF]; rw [map_neg]; ring
  obtain ⟨hl_p, hc0_p, hc1_p⟩ := elliptic_at_zero_branch (K := K) a b c L_pos hb_add
  obtain ⟨hl_n, hc0_n, hc1_n⟩ := elliptic_at_zero_branch (K := K) a b (-c) L_neg hb_n
  rw [← sub_eq_add_neg] at hl_n hc1_n; rw [← hθ_n] at hl_n hc0_n hc1_n
  exact ⟨hl_p, hl_n, by rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hc0_p, hc0_n],
    by rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hc1_p, hc1_n]⟩

private theorem elliptic_at_infty_branch (a b γ : F) :
    let t := sP F 1 1; let iF := algebraMap F (puiseuxField F)
    let y_inf := pBC F (sqrtCubeAddOneInfty K)
    let θ_inf_γ := (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF γ * y_inf
    pLC θ_inf_γ = 1 ∧ ∃ err : puiseuxField F,
      (t / y_inf) * pLog 0 θ_inf_γ = sP F 3 γ + err ∧ ((7 / 2 : ℚ) : WithTop ℚ) ≤ ordT(err) := by
  intro t iF y_inf θ_inf_γ; let y_0 := pBC F (sqrtOneAddCube K)
  obtain ⟨hy_sub, hyinv0, hyinv_sub⟩ := sqrtOneAddCube_bc_props (K := K) (F := F)
  have hy_inf_eq : y_inf = sP F (-3 / 2) 1 * y_0 := by simp [y_inf, y_0, sqrtCubeAddOneInfty_def]
  let sh := sP F (1 / 2) γ; let W_t := sh * (y_0 - 1) + sP F 1 a + sP F 2 b; let W_γ := sh + W_t
  have hWt1 : ((1 : ℚ) : WithTop ℚ) ≤ ordT(W_t) := ordT_add
    (ordT_add (ordT_mul (ordT_single (1 / 2) γ) hy_sub (by norm_num)) (ordT_single 1 a))
    (ordT_mono (by norm_num) (ordT_single 2 b))
  have hW_ord : ((1 / 2 : ℚ) : WithTop ℚ) ≤ ordT(W_γ) :=
    ordT_add (ordT_single (1 / 2) γ) (ordT_mono (by norm_num) hWt1)
  have hWp : 0 < ordT(W_γ) := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hW_ord
  have hθ_fac : θ_inf_γ = iF 1 * sP F (-2) 1 * (1 + W_γ) := by
    have ht2 : (t⁻¹) ^ 2 = sP F (-2) 1 := by
      dsimp only [t]; rw [puiseuxField.inv_single, inv_one, puiseuxField.single_pow]; norm_num
    have ht1 : iF a * t⁻¹ = sP F (-1) a := by
      dsimp only [iF, t]
      rw [puiseuxField.inv_single, inv_one, puiseuxField.algebraMap_mul_single, mul_one]
    have hgy : iF γ * y_inf = sP F (-3 / 2) γ * y_0 := by
      dsimp only [iF]; rw [hy_inf_eq, ← mul_assoc, puiseuxField.algebraMap_mul_single, mul_one]
    dsimp only [θ_inf_γ, W_γ, W_t, sh]; rw [ht2, ht1, hgy, map_one, one_mul]
    simp only [mul_add, mul_one, ← mul_assoc, sP_mul_sP]; norm_num; rw [← algMap_eq_sP0 b]; ring
  obtain ⟨_, hlead, _, htail⟩ := eq_puiseuxLeadCoeff_and_order_and_tail one_ne_zero hWp hθ_fac
  let R_γ := (puiseuxLogOneAdd W_γ - W_γ) + W_t
  have hR1 : ((1 : ℚ) : WithTop ℚ) ≤ ordT(R_γ) :=
    ordT_add (ordT_mono (by norm_num) (ordT_logOneAdd_sub (by norm_num) hW_ord)) hWt1
  have hty : t / y_inf = sP F (5 / 2) 1 * y_0⁻¹ := by
    rw [hy_inf_eq, div_eq_mul_inv, mul_inv_rev, puiseuxField.inv_single, inv_one, mul_comm y_0⁻¹,
      ← mul_assoc, sP_mul_sP]; norm_num
  let err := sP F 3 γ * (y_0⁻¹ - 1) + (sP F (5 / 2) 1 * y_0⁻¹) * R_γ
  refine ⟨hlead, err, ?_, ordT_add (ordT_mul (ordT_single 3 γ) hyinv_sub (by norm_num))
    (ordT_mul (ordT_mul (r := 5 / 2) (ordT_single (5 / 2) 1) hyinv0 (by norm_num)) hR1
      (by norm_num))⟩
  rw [puiseuxFormalLog_def, map_zero, zero_add, htail, hty,
    show puiseuxLogOneAdd W_γ = sh + R_γ by dsimp only [R_γ, W_γ]; abel]
  have h52 : sP F (5 / 2) 1 * sh = sP F 3 γ := by dsimp only [sh]; rw [sP_mul_sP]; norm_num
  dsimp only [err]
  calc sP F (5 / 2) 1 * y_0⁻¹ * (sh + R_γ)
      = (sP F (5 / 2) 1 * sh) * (1 + (y_0⁻¹ - 1)) + (sP F (5 / 2) 1 * y_0⁻¹) * R_γ := by ring
    _ = sP F 3 γ + (sP F 3 γ * (y_0⁻¹ - 1) + (sP F (5 / 2) 1 * y_0⁻¹) * R_γ) := by rw [h52]; ring

/-- **Example 4.5 (`\label{NewEx3a}`, `\eqref{S0xEx}`, `\eqref{SinfxEx}`, `main.tex:1024-1113`)**:
Abel's integral formula for $\sum_{i=1}^4 \int \frac{dx_i}{x_i y_i}$ on $y^2 = x^3 + 1$. -/
theorem example_4_5_integral {a b c : F} (hb_add : b + c ≠ 0) (hb_sub : b - c ≠ 0)
    (L_pos L_neg C : F) :
    let t := puiseuxField.single F 1 1; let iF := algebraMap F (puiseuxField F)
    let y_0 := puiseuxBaseChange F (sqrtOneAddCube K)
    let y_inf := puiseuxBaseChange F (sqrtCubeAddOneInfty K)
    let θ_0_pos := t ^ 2 + iF a * t + iF b + iF c * y_0
    let θ_0_neg := t ^ 2 + iF a * t + iF b + iF c * (-y_0)
    let S_hat_0 := (1 / (t * y_0)) * puiseuxFormalLog L_pos θ_0_pos +
      (1 / (t * (-y_0))) * puiseuxFormalLog L_neg θ_0_neg
    let θ_inf_pos := (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF c * y_inf
    let θ_inf_neg := (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF c * (-y_inf)
    let S_hat_inf := (t / y_inf) * puiseuxFormalLog 0 θ_inf_pos +
      (t / (-y_inf)) * puiseuxFormalLog 0 θ_inf_neg
    (puiseuxLeadCoeff θ_0_pos = b + c ∧ puiseuxLeadCoeff θ_0_neg = b - c ∧
      puiseuxLeadCoeff θ_inf_pos = 1 ∧ puiseuxLeadCoeff θ_inf_neg = 1) ∧
    puiseuxField.residue F S_hat_0 = L_pos - L_neg ∧
    ((S_hat_inf : HahnSeries ℚ F).coeff 3 = 2 * c ∧
      (3 : WithTop ℚ) ≤ (S_hat_inf : HahnSeries ℚ F).orderTop ∧ puiseuxPiInfty S_hat_inf = 0) ∧
    (puiseuxField.residue F S_hat_0 - puiseuxPiInfty S_hat_inf + C = L_pos - L_neg + C) ∧
    ∀ D : Derivation K F F, D L_pos = D (b + c) / (b + c) → D L_neg = D (b - c) / (b - c) →
      D C = 0 → D (L_pos - L_neg + C) = (-2 * c * D b + 2 * b * D c) / (b ^ 2 - c ^ 2) := by
  intro t iF y_0 y_inf θ_0_pos θ_0_neg S_hat_0 θ_inf_pos θ_inf_neg S_hat_inf
  obtain ⟨hl0_p, hl0_n, hd0, _⟩ := elliptic_zero_pair (K := K) a b c L_pos L_neg hb_add hb_sub
  obtain ⟨hli_p, err_p, heq_p, herr_p⟩ := elliptic_at_infty_branch (K := K) a b c
  obtain ⟨hli_n, err_n, heq_n, herr_n⟩ := elliptic_at_infty_branch (K := K) a b (-c)
  have hθi_neg : θ_inf_neg = (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF (-c) * y_inf := by
    dsimp only [θ_inf_neg, iF]; rw [map_neg]; ring
  rw [← hθi_neg] at hli_n heq_n
  have hres0 : puiseuxField.residue F S_hat_0 = L_pos - L_neg := by
    have ht_inv : 1 / t = sP F (-1) 1 := by
      dsimp only [t]; rw [one_div, puiseuxField.inv_single, inv_one]
    rw [show S_hat_0 = sP F (-1) 1 * ((1 / y_0) * pLog L_pos θ_0_pos -
          (1 / y_0) * pLog L_neg θ_0_neg) by dsimp only [S_hat_0]; rw [← ht_inv]; field_simp; ring,
      puiseuxField.residue_apply, IntermediateField.coe_mul, puiseuxField.coe_single,
      HahnSeries.coeff_single_mul, sub_self, one_mul, hd0]
  have hSinf_eq : S_hat_inf = sP F 3 (2 * c) + (err_p - err_n) := by
    have hs : sP F 3 c - sP F 3 (-c) = sP F 3 (2 * c) := Subtype.ext <| HahnSeries.ext <| funext
      fun _ ↦ by simp only [AddSubgroupClass.coe_sub, puiseuxField.coe_single, HahnSeries.coeff_sub,
        HahnSeries.coeff_single]; split_ifs <;> ring
    dsimp only [S_hat_inf]; rw [div_neg, neg_mul, heq_p, ← sub_eq_add_neg, heq_n, ← hs]; abel
  have herr_d : ((7 / 2 : ℚ) : WithTop ℚ) ≤ ordT(err_p - err_n) := by
    rw [sub_eq_add_neg]
    exact ordT_add herr_p (by rw [NegMemClass.coe_neg, HahnSeries.orderTop_neg]; exact herr_n)
  have hc3 : hCf(S_hat_inf, 3) = 2 * c := by
    rw [hSinf_eq, IntermediateField.coe_add, puiseuxField.coe_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single_same, hCf_zero_of_ordT (by norm_num) herr_d, add_zero]
  have hord3 : ((3 : ℚ) : WithTop ℚ) ≤ ordT(S_hat_inf) := by
    rw [hSinf_eq]; exact ordT_add (ordT_single 3 _) (ordT_mono (by norm_num) herr_d)
  have hpi0 : puiseuxPiInfty S_hat_inf = 0 := by
    rw [puiseuxPiInfty_def]; exact hCf_zero_of_ordT (by norm_num) hord3
  refine ⟨⟨hl0_p, hl0_n, hli_p, hli_n⟩, hres0, ⟨hc3, by exact_mod_cast hord3, hpi0⟩,
    by rw [hres0, hpi0, sub_zero], fun D hLp hLn hC ↦ ?_⟩
  have hbc : b ^ 2 - c ^ 2 ≠ 0 := by
    rw [show b ^ 2 - c ^ 2 = (b + c) * (b - c) by ring]; exact mul_ne_zero hb_add hb_sub
  rw [map_add, map_sub, hLp, hLn, hC, add_zero, map_add, map_sub]; field_simp [hb_add, hb_sub, hbc]
  ring

/-- **Example 4.6 (`\label{NewEx3b}`, `main.tex:1115-1147`)**: Abel's integral formula for
$\sum_{i=1}^4 \int \frac{dx_i}{x_i^2 y_i}$ on $y^2 = x^3 + 1$. -/
theorem example_4_6_integral {a b c : F} (hb_add : b + c ≠ 0) (hb_sub : b - c ≠ 0)
    (L_pos L_neg C : F) :
    let t := puiseuxField.single F 1 1; let iF := algebraMap F (puiseuxField F)
    let y_0 := puiseuxBaseChange F (sqrtOneAddCube K)
    let y_inf := puiseuxBaseChange F (sqrtCubeAddOneInfty K)
    let θ_0_pos := t ^ 2 + iF a * t + iF b + iF c * y_0
    let θ_0_neg := t ^ 2 + iF a * t + iF b + iF c * (-y_0)
    let S_hat_0_sq := (1 / (t ^ 2 * y_0)) * puiseuxFormalLog L_pos θ_0_pos +
      (1 / (t ^ 2 * (-y_0))) * puiseuxFormalLog L_neg θ_0_neg
    let θ_inf_pos := (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF c * y_inf
    let θ_inf_neg := (t⁻¹) ^ 2 + iF a * t⁻¹ + iF b + iF c * (-y_inf)
    let S_hat_inf_sq := (t ^ 2 / y_inf) * puiseuxFormalLog 0 θ_inf_pos +
      (t ^ 2 / (-y_inf)) * puiseuxFormalLog 0 θ_inf_neg
    puiseuxPiInfty S_hat_inf_sq = 0 ∧
      puiseuxField.residue F S_hat_0_sq = a / (b + c) - a / (b - c) ∧
      a / (b + c) - a / (b - c) = -(2 * a * c) / (b ^ 2 - c ^ 2) ∧
      ∀ D : Derivation K F F, D C = 0 → D (-(2 * a * c) / (b ^ 2 - c ^ 2) + C) =
        (-2 * c * (b ^ 2 - c ^ 2) * D a + 4 * a * b * c * D b -
          2 * a * (b ^ 2 + c ^ 2) * D c) / (b ^ 2 - c ^ 2) ^ 2 := by
  intro t iF y_0 y_inf θ_0_pos θ_0_neg S_hat_0_sq θ_inf_pos θ_inf_neg S_hat_inf_sq
  have hbc : b ^ 2 - c ^ 2 ≠ 0 := by
    rw [show b ^ 2 - c ^ 2 = (b + c) * (b - c) by ring]; exact mul_ne_zero hb_add hb_sub
  obtain ⟨_, _, _, hd1⟩ := elliptic_zero_pair (K := K) a b c L_pos L_neg hb_add hb_sub
  have hord3 : ((3 : ℚ) : WithTop ℚ) ≤
      ordT((t / y_inf) * pLog 0 θ_inf_pos + (t / (-y_inf)) * pLog 0 θ_inf_neg) := by
    exact_mod_cast (example_4_5_integral (K := K) (a := a) hb_add hb_sub L_pos L_neg C).2.2.1.2.1
  have hord4 : ((4 : ℚ) : WithTop ℚ) ≤ ordT(S_hat_inf_sq) := by
    rw [show S_hat_inf_sq = t * ((t / y_inf) * pLog 0 θ_inf_pos + (t / (-y_inf)) * pLog 0 θ_inf_neg)
      by dsimp only [S_hat_inf_sq]; ring]
    exact ordT_mul (ordT_single 1 1) hord3 (by norm_num)
  have hpi0 : puiseuxPiInfty S_hat_inf_sq = 0 := by
    rw [puiseuxPiInfty_def]; exact hCf_zero_of_ordT (by norm_num) hord4
  have hres0 : puiseuxField.residue F S_hat_0_sq = a / (b + c) - a / (b - c) := by
    have ht2_inv : 1 / t ^ 2 = sP F (-2) 1 := by
      dsimp only [t]; rw [puiseuxField.single_pow, one_div, puiseuxField.inv_single]; norm_num
    rw [show S_hat_0_sq = sP F (-2) 1 * ((1 / y_0) * pLog L_pos θ_0_pos -
          (1 / y_0) * pLog L_neg θ_0_neg)
        by dsimp only [S_hat_0_sq]; rw [← ht2_inv]; field_simp; ring,
      puiseuxField.residue_apply, IntermediateField.coe_mul, puiseuxField.coe_single,
      HahnSeries.coeff_single_mul, show (-1 : ℚ) - (-2 : ℚ) = 1 by norm_num, one_mul, hd1]
  refine ⟨hpi0, hres0, by field_simp [hb_add, hb_sub, hbc]; ring, fun D hC ↦ ?_⟩
  have hu : D (-(2 * a * c)) = -(2 * c * D a + 2 * a * D c) := by
    rw [show -(2 * a * c) = -(a * c + a * c) by ring, map_neg, map_add, D.leibniz]
    simp only [smul_eq_mul]; ring
  have hv : D (b ^ 2 - c ^ 2) = 2 * b * D b - 2 * c * D c := by
    rw [show b ^ 2 - c ^ 2 = b * b - c * c by ring, map_sub, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  rw [map_add, hC, add_zero, D.leibniz_div, hu, hv]; simp only [smul_eq_mul]; field_simp [hbc]; ring
end EllipticComputations
end EllipticIntegralExamples
end Papers.arxiv_2410_03745
