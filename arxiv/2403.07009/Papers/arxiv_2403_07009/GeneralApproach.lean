module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Solving Functional Equations Dear to W.T. Tutte using the Naive (yet fullly rigorous!) Guess
   And Check Method", arXiv:2403.07009, https://arxiv.org/abs/2403.07009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import TauCeti.Data.Fin.Sum
public import TauCeti.RingTheory.MvPowerSeries.Equiv

import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# General Functional Equation Framework and Step-1 Rationality

This module formalizes the core bivariate-to-iterated power series machinery and Step 1 / Step 2
of Ekhad and Zeilberger's guess-and-check method (`arXiv:2403.07009v1`, Section "Our General
Approach") for bivariate formal power series `ψ(x, y)` satisfying an algebraic functional equation
`Q(ψ(x, y), ψ(x, 0), x, y) = 0`. Zero-certificate theorems for Step 3 and P-recurrence extraction
are developed downstream in `Papers.«arxiv-2403.07009».ZeroCertificates`.

## Main declarations

* `Papers.«arxiv-2403.07009».bivEquivIter`,
  `Papers.«arxiv-2403.07009».xCoeff`,
  `Papers.«arxiv-2403.07009».bivToUnivarYZero`,
  `Papers.«arxiv-2403.07009».bivEvalYZero`,
  `Papers.«arxiv-2403.07009».coeff_bivToUnivarYZero_eq_constantCoeff_xCoeff`: equivalence between
  bivariate formal power series `MvPowerSeries (Fin 2) R` (`0 ↦ x`, `1 ↦ y`) and iterated
  univariate power series `PowerSeries (PowerSeries R)` (`x`-coefficients in `R⟦y⟧`), together
  with the `y = 0` specialization maps `ψ(x, y) ↦ ψ(x, 0)` (Step 2).
* `Papers.«arxiv-2403.07009».evalBivFE`,
  `Papers.«arxiv-2403.07009».IsBivFESolution`,
  `Papers.«arxiv-2403.07009».evalUnivarPoly2`,
  `Papers.«arxiv-2403.07009».evalBivPoly3`: evaluation of 4-variable functional equations
  `Q(ψ(x, y), ψ(x, 0), x, y)`, 2-variable univariate algebraic equations `P₁(g(x), x) = 0`, and
  3-variable bivariate algebraic equations `P₂(ψ(x, y), x, y) = 0`, with functoriality under
  coefficient ring homomorphisms.
* `Papers.«arxiv-2403.07009».dQpsi`,
  `Papers.«arxiv-2403.07009».isRational_of_mul_eq_of_isRational`,
  `Papers.«arxiv-2403.07009».isRational_xCoeff_of_isBivFESolution`,
  `Papers.«arxiv-2403.07009».isRational_xCoeff_of_linear_at_x_zero`: repaired Step-1 theorem
  establishing rationality in `y` of every `x`-coefficient `[xⁿ] ψ(x, y)` whenever
  `[x⁰] ψ(x, y)` is rational and `(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y) ≠ 0` (and automatically when
  `Q` is linear in `ψ` at `x = 0` with nonzero leading polynomial in `y`).

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Section
  "Our General Approach" (Eqs. (1)–(3) and Steps 1–2).

## Formalization notes

* Step 1 (`main.tex:100-101`) requires rationality of `[x⁰] ψ(x, y)` and nonvanishing of
  `dQpsi Q ψ = (∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y)`, proved sharp in
  `Papers.«arxiv-2403.07009».ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2403_07009

open scoped Polynomial PowerSeries

/-! ### Part 1: Bivariate <-> iterated formal power series and `y = 0` specialization -/

section BivariateIterated

/-- Algebra isomorphism identifying bivariate formal power series `MvPowerSeries (Fin 2) R`
(`0 ↦ x`, `1 ↦ y`) with iterated univariate formal power series `PowerSeries (PowerSeries R)`
(outer variable `x`, inner variable `y`). -/
noncomputable def bivEquivIter (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R ≃ₐ[R] PowerSeries (PowerSeries R) :=
  (MvPowerSeries.renameEquiv R TauCeti.unitSumUnitEquivFinTwo.symm).trans
    (MvPowerSeries.sumAlgEquiv R Unit Unit)

/-- Unfolding lemma for `bivEquivIter`. -/
theorem bivEquivIter_def (R : Type*) [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    bivEquivIter R ψ = MvPowerSeries.sumAlgEquiv R Unit Unit
      (MvPowerSeries.renameEquiv R TauCeti.unitSumUnitEquivFinTwo.symm ψ) := by
  rfl

private theorem sumElim_single_unit_mapDomain (n m : ℕ) :
    Finsupp.embDomain TauCeti.unitSumUnitEquivFinTwo.toEmbedding
        ((Finsupp.single () n).sumElim (Finsupp.single () m)) =
      Finsupp.single 0 n + Finsupp.single 1 m := by
  ext k; fin_cases k <;> simp [Finsupp.embDomain_eq_mapDomain]

private theorem rename_unitSumUnit_symm_cancel {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo
      (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo.symm ψ) = ψ := by
  rw [MvPowerSeries.rename_rename]; simp

/-- The `(n, m)`-th coefficient of `bivEquivIter R ψ` is the coefficient of `xⁿ yᵐ` in `ψ`. -/
@[simp]
theorem coeff_coeff_bivEquivIter (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff n (bivEquivIter R ψ)) =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m) ψ := by
  rw [bivEquivIter_def]
  change MvPowerSeries.coeff (Finsupp.single () m)
    (MvPowerSeries.coeff (Finsupp.single () n)
      (MvPowerSeries.sumAlgEquiv R Unit Unit
        (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo.symm ψ))) = _
  rw [MvPowerSeries.coeff_coeff_sumAlgEquiv]
  nth_rw 2 [← rename_unitSumUnit_symm_cancel ψ]
  rw [← sumElim_single_unit_mapDomain]
  exact (MvPowerSeries.coeff_embDomain_rename TauCeti.unitSumUnitEquivFinTwo.toEmbedding _ _).symm

private theorem finTwo_finsupp_eq_single_add (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext k; fin_cases k <;> simp

/-- Coefficient formula for the inverse equivalence `(bivEquivIter R).symm`. -/
@[simp]
theorem coeff_bivEquivIter_symm (R : Type*) [CommRing R]
    (F : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((bivEquivIter R).symm F) =
      PowerSeries.coeff (d 1) (PowerSeries.coeff (d 0) F) := by
  conv_lhs => rw [finTwo_finsupp_eq_single_add d]
  rw [← coeff_coeff_bivEquivIter, AlgEquiv.apply_symm_apply]

/-- `bivEquivIter` sends constant bivariate series `C r` to `C (C r)`. -/
@[simp]
theorem bivEquivIter_C (R : Type*) [CommRing R] (r : R) :
    bivEquivIter R (MvPowerSeries.C r) = PowerSeries.C (PowerSeries.C r) := by
  ext n m
  rw [coeff_coeff_bivEquivIter]
  rcases eq_or_ne n 0 with rfl | hn <;> rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hne : Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 m ≠ 0 := fun h0 ↦
      hm (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h0)
    simp only [MvPowerSeries.coeff_C, PowerSeries.coeff_C, hne, hm, ↓reduceIte]
  · have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 0 ≠ 0 := fun h0 ↦
      hn (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0)
    simp only [MvPowerSeries.coeff_C, PowerSeries.coeff_C, hne, hn, ↓reduceIte, map_zero]
  · have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m ≠ 0 := fun h0 ↦
      hn (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0)
    simp only [MvPowerSeries.coeff_C, PowerSeries.coeff_C, hne, hn, ↓reduceIte, map_zero]

/-- `bivEquivIter` sends the first variable `X 0` (`x`) to `PowerSeries.X`. -/
@[simp]
theorem bivEquivIter_X_zero (R : Type*) [CommRing R] :
    bivEquivIter R (MvPowerSeries.X 0) = PowerSeries.X := by
  rw [bivEquivIter_def]
  change (MvPowerSeries.sumAlgEquiv R Unit Unit)
    (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo.symm (MvPowerSeries.X 0)) = _
  rw [MvPowerSeries.rename_X, TauCeti.unitSumUnitEquivFinTwo_symm_zero,
    MvPowerSeries.sumAlgEquiv_X_inl]
  rfl

/-- `bivEquivIter` sends the second variable `X 1` (`y`) to `PowerSeries.C PowerSeries.X`. -/
@[simp]
theorem bivEquivIter_X_one (R : Type*) [CommRing R] :
    bivEquivIter R (MvPowerSeries.X 1) = PowerSeries.C PowerSeries.X := by
  rw [bivEquivIter_def]
  change (MvPowerSeries.sumAlgEquiv R Unit Unit)
    (MvPowerSeries.rename TauCeti.unitSumUnitEquivFinTwo.symm (MvPowerSeries.X 1)) = _
  rw [MvPowerSeries.rename_X, TauCeti.unitSumUnitEquivFinTwo_symm_one,
    MvPowerSeries.sumAlgEquiv_X_inr]
  rfl

/-- The coefficient of `xⁿ` in a bivariate formal power series `ψ(x, y)`, viewed as a univariate
formal power series in `y`. -/
noncomputable def xCoeff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) : PowerSeries R :=
  PowerSeries.coeff n (bivEquivIter R ψ)

/-- Definitional unfolding of `xCoeff`. -/
theorem xCoeff_def {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff ψ n = PowerSeries.coeff n (bivEquivIter R ψ) := by
  rfl

/-- The `m`-th coefficient of `xCoeff ψ n` is `[xⁿ yᵐ] ψ`. -/
@[simp]
theorem coeff_xCoeff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    PowerSeries.coeff m (xCoeff ψ n) =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m) ψ := by
  rw [xCoeff_def, coeff_coeff_bivEquivIter]

/-- Extensionality for bivariate power series in terms of `xCoeff`. -/
theorem ext_xCoeff {R : Type*} [CommRing R] {ψ φ : MvPowerSeries (Fin 2) R}
    (h : ∀ n : ℕ, xCoeff ψ n = xCoeff φ n) : ψ = φ :=
  (bivEquivIter R).injective (PowerSeries.ext fun n ↦ by simpa [xCoeff_def] using h n)

@[simp] theorem xCoeff_zero {R : Type*} [CommRing R] (n : ℕ) :
    xCoeff (0 : MvPowerSeries (Fin 2) R) n = 0 := by simp [xCoeff_def]
@[simp] theorem xCoeff_add {R : Type*} [CommRing R] (ψ φ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff (ψ + φ) n = xCoeff ψ n + xCoeff φ n := by simp [xCoeff_def]
@[simp] theorem xCoeff_neg {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff (-ψ) n = -xCoeff ψ n := by simp [xCoeff_def]
@[simp] theorem xCoeff_sub {R : Type*} [CommRing R] (ψ φ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff (ψ - φ) n = xCoeff ψ n - xCoeff φ n := by simp [xCoeff_def]
@[simp] theorem xCoeff_smul {R : Type*} [CommRing R] (r : R) (ψ : MvPowerSeries (Fin 2) R)
    (n : ℕ) : xCoeff (r • ψ) n = r • xCoeff ψ n := by simp [xCoeff_def]

/-- Product coefficient extraction in `x` via `bivEquivIter`. -/
theorem xCoeff_mul {R : Type*} [CommRing R] (ψ φ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff (ψ * φ) n = PowerSeries.coeff n (bivEquivIter R ψ * bivEquivIter R φ) := by
  simp [xCoeff_def]

@[simp] theorem xCoeff_C {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    xCoeff (MvPowerSeries.C r) n = if n = 0 then PowerSeries.C r else 0 := by
  rw [xCoeff_def, bivEquivIter_C, PowerSeries.coeff_C]
@[simp] theorem xCoeff_one {R : Type*} [CommRing R] (n : ℕ) :
    xCoeff (1 : MvPowerSeries (Fin 2) R) n = if n = 0 then 1 else 0 := by
  simpa using xCoeff_C (1 : R) n
@[simp] theorem xCoeff_X_zero {R : Type*} [CommRing R] (n : ℕ) :
    xCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) n = if n = 1 then 1 else 0 := by
  rw [xCoeff_def, bivEquivIter_X_zero, PowerSeries.coeff_X]
@[simp] theorem xCoeff_X_one {R : Type*} [CommRing R] (n : ℕ) :
    xCoeff (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) n =
      if n = 0 then PowerSeries.X else 0 := by
  rw [xCoeff_def, bivEquivIter_X_one, PowerSeries.coeff_C]

/-- Specialization of a bivariate formal power series `ψ(x, y)` at `y = 0`, returning the
univariate formal power series `ψ(x, 0) : PowerSeries R`. -/
noncomputable def bivToUnivarYZero (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries R where
  toRingHom :=
    (PowerSeries.map (PowerSeries.constantCoeff (R := R))).comp (bivEquivIter R).toRingHom
  commutes' r := by simp [MvPowerSeries.algebraMap_apply]

/-- Definitional unfolding of `bivToUnivarYZero`. -/
theorem bivToUnivarYZero_def (R : Type*) [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    bivToUnivarYZero R ψ = PowerSeries.map PowerSeries.constantCoeff (bivEquivIter R ψ) := by
  rfl

/-- The `n`-th coefficient of `ψ(x, 0)` is `[xⁿ y⁰] ψ`. -/
@[simp]
theorem coeff_bivToUnivarYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (bivToUnivarYZero R ψ) =
      MvPowerSeries.coeff (Finsupp.single 0 n) ψ := by
  rw [bivToUnivarYZero_def, PowerSeries.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_coeff_bivEquivIter, Finsupp.single_zero, add_zero]

/-- **Step 2 specialization identity:** evaluating `xCoeff ψ n` at `y = 0` gives the `n`-th
coefficient of `ψ(x, 0)`. -/
theorem coeff_bivToUnivarYZero_eq_constantCoeff_xCoeff (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (bivToUnivarYZero R ψ) = PowerSeries.constantCoeff (xCoeff ψ n) := by
  rw [coeff_bivToUnivarYZero, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_xCoeff,
    Finsupp.single_zero, add_zero]

@[simp] theorem bivToUnivarYZero_X_zero (R : Type*) [CommRing R] :
    bivToUnivarYZero R (MvPowerSeries.X 0) = PowerSeries.X := by simp [bivToUnivarYZero_def]

@[simp] theorem bivToUnivarYZero_X_one (R : Type*) [CommRing R] :
    bivToUnivarYZero R (MvPowerSeries.X 1) = 0 := by simp [bivToUnivarYZero_def]

@[simp] theorem bivToUnivarYZero_C (R : Type*) [CommRing R] (r : R) :
    bivToUnivarYZero R (MvPowerSeries.C r) = PowerSeries.C r := by simp [bivToUnivarYZero_def]

/-- Embedding `ψ(x, 0)` back into `MvPowerSeries (Fin 2) R` as a series independent of `y`. -/
noncomputable def bivEvalYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  (bivToUnivarYZero R ψ).toMvPowerSeries 0

/-- Definitional unfolding of `bivEvalYZero`. -/
theorem bivEvalYZero_def (R : Type*) [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    bivEvalYZero R ψ = (bivToUnivarYZero R ψ).toMvPowerSeries 0 := by
  rfl

private theorem finTwo_eq_single_zero_iff (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) ↔ d 1 = 0 := by
  constructor
  · intro h; rw [h]; simp
  · intro h; ext k; fin_cases k <;> simp [h]

/-- Coefficient formula for `bivEvalYZero R ψ`: it extracts `[x^(d 0) y⁰] ψ` when `d 1 = 0` and
vanishes otherwise. -/
@[simp]
theorem coeff_bivEvalYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivEvalYZero R ψ) =
      if d 1 = 0 then MvPowerSeries.coeff (Finsupp.single 0 (d 0)) ψ else 0 := by
  simp only [bivEvalYZero_def, PowerSeries.coeff_toMvPowerSeries, finTwo_eq_single_zero_iff,
    coeff_bivToUnivarYZero]

/-- Each `x`-coefficient of `bivEvalYZero R ψ` is the constant power series in `y` given by the
constant term of `xCoeff ψ n`. -/
@[simp]
theorem xCoeff_bivEvalYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    xCoeff (bivEvalYZero R ψ) n = PowerSeries.C (PowerSeries.constantCoeff (xCoeff ψ n)) := by
  ext m
  rw [coeff_xCoeff, coeff_bivEvalYZero, PowerSeries.coeff_C]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
  split_ifs with hm
  · subst hm
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_xCoeff, Finsupp.single_zero, add_zero]
  · rfl

@[simp] theorem bivToUnivarYZero_bivEvalYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    bivToUnivarYZero R (bivEvalYZero R ψ) = bivToUnivarYZero R ψ := by ext n; simp

@[simp] theorem bivEvalYZero_bivEvalYZero (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    bivEvalYZero R (bivEvalYZero R ψ) = bivEvalYZero R ψ := by ext d; simp

end BivariateIterated

/-! ### Part 2: General 4-variable functional equations and elimination polynomials -/

section FunctionalEquations

/-- Evaluation of a 4-variable polynomial `Q(ψ, g, x, y)` at `(ψ(x, y), ψ(x, 0), x, y)` in
`MvPowerSeries (Fin 2) R` (variable convention: `0 ↦ ψ`, `1 ↦ g`, `2 ↦ x`, `3 ↦ y`). -/
noncomputable def evalBivFE {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  MvPolynomial.aeval ![ψ, bivEvalYZero R ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] Q

/-- Definitional unfolding of `evalBivFE`. -/
theorem evalBivFE_def {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE Q ψ =
      MvPolynomial.aeval ![ψ, bivEvalYZero R ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] Q := by
  rfl

@[simp] theorem evalBivFE_C {R : Type*} [CommRing R] (r : R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (MvPolynomial.C r) ψ = MvPowerSeries.C r := by
  simp [evalBivFE_def, MvPowerSeries.algebraMap_apply]
@[simp] theorem evalBivFE_X_zero {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (MvPolynomial.X 0) ψ = ψ := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_X_one {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (MvPolynomial.X 1) ψ = bivEvalYZero R ψ := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_X_two {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (MvPolynomial.X 2) ψ = MvPowerSeries.X 0 := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_X_three {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (MvPolynomial.X 3) ψ = MvPowerSeries.X 1 := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_add {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (Q₁ + Q₂) ψ = evalBivFE Q₁ ψ + evalBivFE Q₂ ψ := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_sub {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (Q₁ - Q₂) ψ = evalBivFE Q₁ ψ - evalBivFE Q₂ ψ := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_mul {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (Q₁ * Q₂) ψ = evalBivFE Q₁ ψ * evalBivFE Q₂ ψ := by simp [evalBivFE_def]
@[simp] theorem evalBivFE_pow {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (k : ℕ) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (Q ^ k) ψ = evalBivFE Q ψ ^ k := by simp [evalBivFE_def]

/-- Predicate asserting that `ψ(x, y)` solves the functional equation
`Q(ψ(x, y), ψ(x, 0), x, y) = 0`. -/
def IsBivFESolution {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) : Prop :=
  evalBivFE Q ψ = 0

/-- Definitional unfolding of `IsBivFESolution`. -/
theorem isBivFESolution_def {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    IsBivFESolution Q ψ ↔ evalBivFE Q ψ = 0 :=
  Iff.rfl

/-- Evaluation of a 2-variable polynomial `P₁(g, x)` at `(g(x), x)` in `PowerSeries R`
(variable convention: `0 ↦ g`, `1 ↦ x`). -/
noncomputable def evalUnivarPoly2 {R : Type*} [CommRing R]
    (P₁ : MvPolynomial (Fin 2) R) (g : PowerSeries R) : PowerSeries R :=
  MvPolynomial.aeval ![g, PowerSeries.X] P₁

/-- Definitional unfolding of `evalUnivarPoly2`. -/
theorem evalUnivarPoly2_def {R : Type*} [CommRing R]
    (P₁ : MvPolynomial (Fin 2) R) (g : PowerSeries R) :
    evalUnivarPoly2 P₁ g = MvPolynomial.aeval ![g, PowerSeries.X] P₁ := by
  rfl

/-- Evaluation of a 3-variable polynomial `P₂(ψ, x, y)` at `(ψ(x, y), x, y)` in
`MvPowerSeries (Fin 2) R` (variable convention: `0 ↦ ψ`, `1 ↦ x`, `2 ↦ y`). -/
noncomputable def evalBivPoly3 {R : Type*} [CommRing R]
    (P₂ : MvPolynomial (Fin 3) R) (ψ : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  MvPolynomial.aeval ![ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] P₂

/-- Definitional unfolding of `evalBivPoly3`. -/
theorem evalBivPoly3_def {R : Type*} [CommRing R]
    (P₂ : MvPolynomial (Fin 3) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivPoly3 P₂ ψ = MvPolynomial.aeval ![ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] P₂ := by
  rfl

/-- Naturality of `bivEquivIter` under coefficientwise ring homomorphisms. -/
theorem map_bivEquivIter {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : MvPowerSeries (Fin 2) R) :
    PowerSeries.map (PowerSeries.map φ) (bivEquivIter R ψ) =
      bivEquivIter S (MvPowerSeries.map φ ψ) := by ext n m; simp

/-- Naturality of `xCoeff` under coefficientwise ring homomorphisms. -/
theorem map_xCoeff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.map φ (xCoeff ψ n) = xCoeff (MvPowerSeries.map φ ψ) n := by ext m; simp

/-- Naturality of `bivToUnivarYZero` under coefficientwise ring homomorphisms. -/
theorem map_bivToUnivarYZero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : MvPowerSeries (Fin 2) R) :
    PowerSeries.map φ (bivToUnivarYZero R ψ) = bivToUnivarYZero S (MvPowerSeries.map φ ψ) := by
  ext n; simp

/-- Naturality of `bivEvalYZero` under coefficientwise ring homomorphisms. -/
theorem map_bivEvalYZero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.map φ (bivEvalYZero R ψ) = bivEvalYZero S (MvPowerSeries.map φ ψ) := by
  ext d; simp [apply_ite φ]

/-- Functoriality of `evalBivFE` under coefficientwise ring homomorphisms. -/
theorem map_evalBivFE {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.map φ (evalBivFE Q ψ) =
      evalBivFE (MvPolynomial.map φ Q) (MvPowerSeries.map φ ψ) := by
  rw [evalBivFE_def, evalBivFE_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  have hbase : (MvPowerSeries.map φ).comp (algebraMap R (MvPowerSeries (Fin 2) R)) =
      (algebraMap S (MvPowerSeries (Fin 2) S)).comp φ := by
    ext r; simp [MvPowerSeries.algebraMap_apply]
  have hvars : (fun i ↦ MvPowerSeries.map φ
      (![ψ, bivEvalYZero R ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] i)) =
      ![MvPowerSeries.map φ ψ, bivEvalYZero S (MvPowerSeries.map φ ψ),
        MvPowerSeries.X 0, MvPowerSeries.X 1] :=
    funext fun i ↦ by fin_cases i <;> simp [map_bivEvalYZero]
  rw [hbase, hvars]

/-- Solutions of `Q = 0` push forward along coefficientwise ring homomorphisms. -/
theorem IsBivFESolution.map {R S : Type*} [CommRing R] [CommRing S]
    {Q : MvPolynomial (Fin 4) R} {ψ : MvPowerSeries (Fin 2) R}
    (hQ : IsBivFESolution Q ψ) (φ : R →+* S) :
    IsBivFESolution (MvPolynomial.map φ Q) (MvPowerSeries.map φ ψ) := by
  rw [isBivFESolution_def] at hQ ⊢
  rw [← map_evalBivFE, hQ, map_zero]

/-- Functoriality of `evalUnivarPoly2` under coefficientwise ring homomorphisms. -/
theorem map_evalUnivarPoly2 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P₁ : MvPolynomial (Fin 2) R) (g : PowerSeries R) :
    PowerSeries.map φ (evalUnivarPoly2 P₁ g) =
      evalUnivarPoly2 (MvPolynomial.map φ P₁) (PowerSeries.map φ g) := by
  rw [evalUnivarPoly2_def, evalUnivarPoly2_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  have hbase : (PowerSeries.map φ).comp (algebraMap R (PowerSeries R)) =
      (algebraMap S (PowerSeries S)).comp φ := by ext r; simp
  have hvars : (fun i ↦ PowerSeries.map φ (![g, PowerSeries.X] i)) =
      ![PowerSeries.map φ g, PowerSeries.X] :=
    funext fun i ↦ by fin_cases i <;> simp
  rw [hbase, hvars]

/-- Functoriality of `evalBivPoly3` under coefficientwise ring homomorphisms. -/
theorem map_evalBivPoly3 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P₂ : MvPolynomial (Fin 3) R) (ψ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.map φ (evalBivPoly3 P₂ ψ) =
      evalBivPoly3 (MvPolynomial.map φ P₂) (MvPowerSeries.map φ ψ) := by
  rw [evalBivPoly3_def, evalBivPoly3_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂, MvPolynomial.eval₂_map]
  have hbase : (MvPowerSeries.map φ).comp (algebraMap R (MvPowerSeries (Fin 2) R)) =
      (algebraMap S (MvPowerSeries (Fin 2) S)).comp φ := by
    ext r; simp [MvPowerSeries.algebraMap_apply]
  have hvars : (fun i ↦ MvPowerSeries.map φ (![ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] i)) =
      ![MvPowerSeries.map φ ψ, MvPowerSeries.X 0, MvPowerSeries.X 1] :=
    funext fun i ↦ by fin_cases i <;> simp
  rw [hbase, hvars]

end FunctionalEquations

/-! ### Part 3: Step 1 repaired theorem — rationality of `x`-coefficients in `y` -/

section Step1Rationality

/-- The `y`-power series `(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y)` governing the linear recursion for
`xCoeff ψ n` (`n ≥ 1`). -/
noncomputable def dQpsi {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) : PowerSeries R :=
  xCoeff (evalBivFE (MvPolynomial.pderiv 0 Q) ψ) 0

/-- Definitional unfolding of `dQpsi`. -/
theorem dQpsi_def {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi Q ψ = xCoeff (evalBivFE (MvPolynomial.pderiv 0 Q) ψ) 0 := by
  rfl

@[simp] theorem dQpsi_C {R : Type*} [CommRing R] (r : R) (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (MvPolynomial.C r) ψ = 0 := by simp [dQpsi_def, evalBivFE_def]
@[simp] theorem dQpsi_X_zero {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (MvPolynomial.X 0) ψ = 1 := by simp [dQpsi_def, evalBivFE_def]
@[simp] theorem dQpsi_X_one {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (MvPolynomial.X 1) ψ = 0 := by simp [dQpsi_def, evalBivFE_def]
@[simp] theorem dQpsi_X_two {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (MvPolynomial.X 2) ψ = 0 := by simp [dQpsi_def, evalBivFE_def]
@[simp] theorem dQpsi_X_three {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (MvPolynomial.X 3) ψ = 0 := by simp [dQpsi_def, evalBivFE_def]
@[simp] theorem dQpsi_add {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (Q₁ + Q₂) ψ = dQpsi Q₁ ψ + dQpsi Q₂ ψ := by simp [dQpsi_def]
@[simp] theorem dQpsi_sub {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (Q₁ - Q₂) ψ = dQpsi Q₁ ψ - dQpsi Q₂ ψ := by simp [dQpsi_def]
@[simp] theorem dQpsi_mul {R : Type*} [CommRing R]
    (Q₁ Q₂ : MvPolynomial (Fin 4) R) (ψ : MvPowerSeries (Fin 2) R) :
    dQpsi (Q₁ * Q₂) ψ =
      dQpsi Q₁ ψ * xCoeff (evalBivFE Q₂ ψ) 0 + xCoeff (evalBivFE Q₁ ψ) 0 * dQpsi Q₂ ψ := by
  simp [dQpsi_def, xCoeff_def]
  ring

private theorem powerSeries_C_mem_adjoin {K : Type*} [Field K]
    (S : Subalgebra K[X] (PowerSeries K)) (c : K) : PowerSeries.C c ∈ S := by
  simpa [PowerSeries.algebraMap_apply'] using S.algebraMap_mem (Polynomial.C c)

private theorem powerSeries_X_mem_adjoin {K : Type*} [Field K]
    (S : Subalgebra K[X] (PowerSeries K)) : (PowerSeries.X : PowerSeries K) ∈ S := by
  simpa [PowerSeries.algebraMap_apply'] using S.algebraMap_mem Polynomial.X

private theorem xCoeff_evalBivFE_zero_mem_adjoin {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K) (ψ : MvPowerSeries (Fin 2) K)
    {n : ℕ} (hn : 1 ≤ n) :
    xCoeff (evalBivFE Q ψ) 0 ∈ Algebra.adjoin K[X] {xCoeff ψ k | k < n} := by
  set S := Algebra.adjoin K[X] {xCoeff ψ k | k < n}
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [evalBivFE_C, xCoeff_C]; simp only [↓reduceIte]; exact powerSeries_C_mem_adjoin S a
  | add Q₁ Q₂ ih₁ ih₂ => rw [evalBivFE_add, xCoeff_add]; exact S.add_mem ih₁ ih₂
  | mul_X Q i ih =>
    rw [evalBivFE_mul, xCoeff_mul, PowerSeries.coeff_mul,
      Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    simp_rw [← xCoeff_def]
    refine S.mul_mem ih ?_
    fin_cases i <;> dsimp
    · rw [evalBivFE_X_zero]; exact Algebra.subset_adjoin ⟨0, hn, rfl⟩
    · rw [evalBivFE_X_one, xCoeff_bivEvalYZero]; exact powerSeries_C_mem_adjoin S _
    · rw [evalBivFE_X_two, xCoeff_X_zero]; exact S.zero_mem
    · rw [evalBivFE_X_three, xCoeff_X_one]; exact powerSeries_X_mem_adjoin S

private theorem xCoeff_mul_eq_add {K : Type*} [Field K]
    (F G : MvPowerSeries (Fin 2) K) {n : ℕ} (hn : 1 ≤ n) :
    xCoeff (F * G) n =
      xCoeff F n * xCoeff G 0 + xCoeff F 0 * xCoeff G n +
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal n).filter
          fun ij ↦ ij.1 ≠ n ∧ ij.1 ≠ 0,
        xCoeff F ij.1 * xCoeff G ij.2 := by
  rw [xCoeff_mul, PowerSeries.coeff_mul]
  have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
  have hn0 : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)
  have hne : (n, 0) ≠ (0, n) := fun h ↦ by have := congrArg Prod.fst h; omega
  rw [← Finset.add_sum_erase _ _ hn0]
  have h0n' : (0, n) ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0) :=
    Finset.mem_erase.mpr ⟨hne.symm, h0n⟩
  rw [← Finset.add_sum_erase _ _ h0n']
  have hfilt : ((Finset.HasAntidiagonal.antidiagonal n).erase (n, 0)).erase (0, n) =
      (Finset.HasAntidiagonal.antidiagonal n).filter fun ij ↦ ij.1 ≠ n ∧ ij.1 ≠ 0 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      ne_eq, Prod.mk.injEq, not_and]
    omega
  rw [hfilt, ← add_assoc]
  dsimp only
  simp_rw [← xCoeff_def]

private theorem exists_xCoeff_evalBivFE_eq_dQpsi_mul_add {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K) (ψ : MvPowerSeries (Fin 2) K) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ rem ∈ Algebra.adjoin K[X] {xCoeff ψ k | k < n},
        xCoeff (evalBivFE Q ψ) n = dQpsi Q ψ * xCoeff ψ n + rem := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro n hn
    refine ⟨0, Subalgebra.zero_mem _, ?_⟩
    rw [evalBivFE_C, xCoeff_C, dQpsi_C, zero_mul, add_zero, ite_eq_right (by omega)]
  | add Q₁ Q₂ ih₁ ih₂ =>
    intro n hn
    obtain ⟨rem₁, hrem₁, h₁⟩ := ih₁ n hn
    obtain ⟨rem₂, hrem₂, h₂⟩ := ih₂ n hn
    refine ⟨rem₁ + rem₂, Subalgebra.add_mem _ hrem₁ hrem₂, ?_⟩
    rw [evalBivFE_add, xCoeff_add, h₁, h₂, dQpsi_add]
    ring
  | mul_X Q i ih =>
    intro n hn
    set S := Algebra.adjoin K[X] {xCoeff ψ k | k < n}
    have hS_mono : ∀ k ≤ n, Algebra.adjoin K[X] {xCoeff ψ m | m < k} ≤ S := fun k hk ↦
      Algebra.adjoin_le fun x ⟨m, hm, hx⟩ ↦ Algebra.subset_adjoin ⟨m, lt_of_lt_of_le hm hk, hx⟩
    have hxCoeff_Q_lt : ∀ k < n, xCoeff (evalBivFE Q ψ) k ∈ S := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact xCoeff_evalBivFE_zero_mem_adjoin Q ψ hn
      · obtain ⟨remk, hremk, hk_eq⟩ := ih k (Nat.pos_of_ne_zero hk0)
        rw [hk_eq]
        refine S.add_mem (S.mul_mem ?_ (Algebra.subset_adjoin ⟨k, hk, rfl⟩))
          (hS_mono k hk.le hremk)
        rw [dQpsi_def]
        exact xCoeff_evalBivFE_zero_mem_adjoin (MvPolynomial.pderiv 0 Q) ψ hn
    obtain ⟨remQ, hremQ, hQ_eq⟩ := ih n hn
    let G : MvPowerSeries (Fin 2) K := evalBivFE (MvPolynomial.X i) ψ
    have hG_lt : ∀ k < n, xCoeff G k ∈ S := by
      intro k hk
      fin_cases i <;> dsimp [G]
      · rw [evalBivFE_X_zero]; exact Algebra.subset_adjoin ⟨k, hk, rfl⟩
      · rw [evalBivFE_X_one, xCoeff_bivEvalYZero]; exact powerSeries_C_mem_adjoin S _
      · rw [evalBivFE_X_two, xCoeff_X_zero]; split_ifs; exacts [S.one_mem, S.zero_mem]
      · rw [evalBivFE_X_three, xCoeff_X_one]; split_ifs
        exacts [powerSeries_X_mem_adjoin S, S.zero_mem]
    have hG_diff : xCoeff G n - dQpsi (MvPolynomial.X i) ψ * xCoeff ψ n ∈ S := by
      fin_cases i <;> dsimp [G]
      · simp
      · rw [evalBivFE_X_one, dQpsi_X_one, zero_mul, sub_zero, xCoeff_bivEvalYZero]
        exact powerSeries_C_mem_adjoin S _
      · rw [evalBivFE_X_two, dQpsi_X_two, zero_mul, sub_zero, xCoeff_X_zero]
        split_ifs; exacts [S.one_mem, S.zero_mem]
      · rw [evalBivFE_X_three, dQpsi_X_three, zero_mul, sub_zero, xCoeff_X_one]
        split_ifs; exacts [powerSeries_X_mem_adjoin S, S.zero_mem]
    let mid : PowerSeries K :=
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal n).filter fun ij ↦ ij.1 ≠ n ∧ ij.1 ≠ 0,
        xCoeff (evalBivFE Q ψ) ij.1 * xCoeff G ij.2
    have hmid_mem : mid ∈ S := by
      refine S.sum_mem fun ij hij ↦ ?_
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
      exact S.mul_mem (hxCoeff_Q_lt ij.1 (lt_of_le_of_ne (by omega) hij.2.1))
        (hG_lt ij.2 (by omega))
    refine ⟨remQ * xCoeff G 0 +
        xCoeff (evalBivFE Q ψ) 0 * (xCoeff G n - dQpsi (MvPolynomial.X i) ψ * xCoeff ψ n) + mid,
      S.add_mem (S.add_mem (S.mul_mem hremQ (hG_lt 0 hn))
        (S.mul_mem (xCoeff_evalBivFE_zero_mem_adjoin Q ψ hn) hG_diff)) hmid_mem, ?_⟩
    rw [evalBivFE_mul]
    change xCoeff (evalBivFE Q ψ * G) n = _
    rw [xCoeff_mul_eq_add (evalBivFE Q ψ) G hn, hQ_eq, dQpsi_mul]
    change (dQpsi Q ψ * xCoeff ψ n + remQ) * xCoeff G 0 + xCoeff (evalBivFE Q ψ) 0 * xCoeff G n +
      mid = _
    ring

private theorem isRational_of_mem_adjoin {K : Type*} [Field K] {n : ℕ}
    {ψ : MvPowerSeries (Fin 2) K} (hprev : ∀ k < n, PowerSeries.IsRational (xCoeff ψ k))
    {f : PowerSeries K} (hf : f ∈ Algebra.adjoin K[X] {xCoeff ψ k | k < n}) :
    PowerSeries.IsRational f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, hk, rfl⟩ := hx; exact hprev k hk
  | algebraMap p =>
    simpa [PowerSeries.algebraMap_apply'] using PowerSeries.isRational_polynomial p
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

/-- Over an integral domain `R`, if `D * f = H` with `D` and `H` rational power series and
`D ≠ 0`, then `f` is rational. -/
theorem isRational_of_mul_eq_of_isRational {R : Type*} [CommRing R] [IsDomain R]
    {D f H : PowerSeries R} (hD : PowerSeries.IsRational D) (hH : PowerSeries.IsRational H)
    (hD0 : D ≠ 0) (hmul : D * f = H) : PowerSeries.IsRational f := by
  obtain ⟨p₁, q₁, hq₁, hm₁⟩ := PowerSeries.isRational_def.mp hD
  obtain ⟨p₂, q₂, hq₂, hm₂⟩ := PowerSeries.isRational_def.mp hH
  have hp₁ : p₁ ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.coe_zero] at hm₁
    rcases mul_eq_zero.mp hm₁ with hq0 | hD0'
    · exact hq₁ (Polynomial.coe_injective R
        (by simpa using hq0 : (q₁ : R⟦X⟧) = ((0 : R[X]) : R⟦X⟧)))
    · exact hD0 hD0'
  refine PowerSeries.isRational_def.mpr ⟨q₁ * p₂, p₁ * q₂, mul_ne_zero hp₁ hq₂, ?_⟩
  push_cast
  calc
    (p₁ : R⟦X⟧) * (q₂ : R⟦X⟧) * f
      = (q₂ : R⟦X⟧) * ((p₁ : R⟦X⟧) * f) := by ring
    _ = (q₂ : R⟦X⟧) * (((q₁ : R⟦X⟧) * D) * f) := by rw [hm₁]
    _ = (q₁ : R⟦X⟧) * ((q₂ : R⟦X⟧) * (D * f)) := by ring
    _ = (q₁ : R⟦X⟧) * ((q₂ : R⟦X⟧) * H) := by rw [hmul]
    _ = (q₁ : R⟦X⟧) * (p₂ : R⟦X⟧) := by rw [hm₂]

/-- **Step 1 theorem (rationality of `x`-coefficients in `y`).** If `ψ(x, y)` solves
`Q(ψ(x, y), ψ(x, 0), x, y) = 0`, `[x⁰] ψ(x, y)` is rational in `y`, and
`(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y) ≠ 0`, then every coefficient `[xⁿ] ψ(x, y)` is rational in `y`. -/
theorem isRational_xCoeff_of_isBivFESolution {K : Type*} [Field K]
    {Q : MvPolynomial (Fin 4) K} {ψ : MvPowerSeries (Fin 2) K}
    (hQ : IsBivFESolution Q ψ) (h0 : PowerSeries.IsRational (xCoeff ψ 0))
    (hd : dQpsi Q ψ ≠ 0) (n : ℕ) : PowerSeries.IsRational (xCoeff ψ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact h0
    · obtain ⟨rem, hrem, heq⟩ :=
        exists_xCoeff_evalBivFE_eq_dQpsi_mul_add Q ψ n (Nat.pos_of_ne_zero hn0)
      have hzero : xCoeff (evalBivFE Q ψ) n = 0 := by
        rw [(isBivFESolution_def Q ψ).mp hQ, xCoeff_zero]
      have hmul : dQpsi Q ψ * xCoeff ψ n = -rem :=
        eq_neg_of_add_eq_zero_left (heq.symm.trans hzero)
      have hd_rat : PowerSeries.IsRational (dQpsi Q ψ) := by
        rw [dQpsi_def]
        exact isRational_of_mem_adjoin ih
          (xCoeff_evalBivFE_zero_mem_adjoin (MvPolynomial.pderiv 0 Q) ψ (Nat.pos_of_ne_zero hn0))
      have hrem_rat : PowerSeries.IsRational (-rem) := (isRational_of_mem_adjoin ih hrem).neg
      exact isRational_of_mul_eq_of_isRational hd_rat hrem_rat hd hmul

private theorem pderiv_zero_aeval_x_zero {K : Type*} [Field K] (Q : MvPolynomial (Fin 4) K) :
    MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K[X]),
          MvPolynomial.C Polynomial.X] (MvPolynomial.pderiv 0 Q) =
      MvPolynomial.pderiv 0 (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K[X]),
          MvPolynomial.C Polynomial.X] Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add Q₁ Q₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X Q i ih =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, ih]
    fin_cases i <;> dsimp <;> simp

private theorem eval_x_zero_eq_xCoeff_zero {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K) (ψ : MvPowerSeries (Fin 2) K) :
    MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := K))
        ![xCoeff ψ 0, PowerSeries.C (PowerSeries.constantCoeff (xCoeff ψ 0))]
        (MvPolynomial.aeval
          ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K[X]),
            MvPolynomial.C Polynomial.X] Q) =
      xCoeff (evalBivFE Q ψ) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add Q₁ Q₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X Q i ih =>
    rw [map_mul, MvPolynomial.eval₂_mul, evalBivFE_mul, xCoeff_mul, PowerSeries.coeff_mul,
      Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    simp_rw [← xCoeff_def]
    rw [ih]
    congr 1
    fin_cases i <;> dsimp <;> simp

/-- **Step 1 linear-at-`x = 0` corollary.** If `ψ` solves `Q(ψ(x, y), ψ(x, 0), x, y) = 0` and at
`x = 0` the polynomial `Q` specializes to `A(y) ψ(0, y) - B(y)` with `A(y) ≠ 0`, then
`[x⁰] ψ(x, y)` is rational, `(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y) = A(y) ≠ 0`, and every
`x`-coefficient `[xⁿ] ψ(x, y)` is rational in `y`. -/
theorem isRational_xCoeff_of_linear_at_x_zero {K : Type*} [Field K]
    {Q : MvPolynomial (Fin 4) K} {ψ : MvPowerSeries (Fin 2) K}
    (hQ : IsBivFESolution Q ψ) {A B : K[X]} (hA : A ≠ 0)
    (hlin : MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K[X]),
        MvPolynomial.C Polynomial.X] Q =
      MvPolynomial.C A * MvPolynomial.X 0 - MvPolynomial.C B) :
    PowerSeries.IsRational (xCoeff ψ 0) ∧ dQpsi Q ψ = (A : PowerSeries K) ∧
      dQpsi Q ψ ≠ 0 ∧ ∀ n : ℕ, PowerSeries.IsRational (xCoeff ψ n) := by
  have h0_eq : (A : PowerSeries K) * xCoeff ψ 0 - (B : PowerSeries K) = 0 := by
    have h1 := eval_x_zero_eq_xCoeff_zero Q ψ
    rw [hlin, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] at h1
    simpa [(isBivFESolution_def Q ψ).mp hQ] using h1
  have h0 : PowerSeries.IsRational (xCoeff ψ 0) :=
    PowerSeries.isRational_def.mpr ⟨B, A, hA, sub_eq_zero.mp h0_eq⟩
  have hd_eq : dQpsi Q ψ = (A : PowerSeries K) := by
    rw [dQpsi_def, ← eval_x_zero_eq_xCoeff_zero, pderiv_zero_aeval_x_zero, hlin, map_sub,
      MvPolynomial.pderiv_C, sub_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.eval₂_C]
    rfl
  have hd_ne : dQpsi Q ψ ≠ 0 := by
    rw [hd_eq]
    intro h0A
    exact hA (Polynomial.coe_injective K
      (by simpa using h0A : (A : K⟦X⟧) = ((0 : K[X]) : K⟦X⟧)))
  exact ⟨h0, hd_eq, hd_ne, isRational_xCoeff_of_isBivFESolution hQ h0 hd_ne⟩

end Step1Rationality

end Papers.arxiv_2403_07009
