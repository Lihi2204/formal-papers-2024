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

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import PaperLib.RingTheory.PowerSeries.DFinite
public import Papers.arxiv_2403_07009.TutteEquation
public import Papers.arxiv_2403_07009.ZeroCertificates

import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Holonomic Closure, Bidirectional PDEs, Higher `y`-Coefficients, and `tutteP2` Uniqueness

This module completes the algebraic and holonomic closure analysis for bivariate algebraic
functional equations `Q(ψ(x, y), ψ(x, 0), x, y) = 0` (`arXiv:2403.07009v1`, Section "Our General
Approach"), establishing:

1. Extraction of `y`-coefficients `yCoeff ψ m = [yᵐ] ψ(x, y)` in `PowerSeries R` and the Taylor
   derivative identity connecting `ψ(x, 0)` of `(∂_y)^m ψ` to `m! • yCoeff ψ m`.
2. Direct algebraic closure for Step 3: if `ψ(x, y)` and `ψ(x, 0)` satisfy nonzero polynomial
   equations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`, then `Q(ψ(x, y), ψ(x, 0), x, y)`
   satisfies a nontrivial bivariate polynomial relation `P₄(Q, x, y) = 0`, yielding the
   algebraic zero-certificate threshold theorem.
3. Existence of nontrivial bivariate polynomial-coefficient linear ODEs in both `∂_x`
   (`MvPowerSeries.pderiv 0`) and `∂_y` (`MvPowerSeries.pderiv 1`) for solutions `ψ`, functional
   evaluations `evalBivFE Q ψ`, and `tutteSeries K`.
4. Algebraicity over `K[x]` and P-recursiveness of every higher `y`-coefficient `[yᵐ] ψ(x, y)`,
   specialized to `tutteSeries K`.
5. Uniqueness of `tutteSeries R` as a formal power series solution to the eliminated bivariate
   algebraic equation `tutteP2(ψ, x, y) = 0` over any integral domain `R`.
6. End-to-end Step-3 verification connecting Eqs. (1)–(3) and `y = 0` specialization, plus a
   non-polynomial rational witness instantiating `isRational_xCoeff_of_linear_at_x_zero`.

## Main declarations

* `Papers.«arxiv-2403.07009».yCoeff`, `Papers.«arxiv-2403.07009».yCoeff_def`,
  `Papers.«arxiv-2403.07009».coeff_yCoeff`, `Papers.«arxiv-2403.07009».ext_yCoeff`,
  `Papers.«arxiv-2403.07009».yCoeff_zero_eq_bivToUnivarYZero`,
  `Papers.«arxiv-2403.07009».map_yCoeff`,
  `Papers.«arxiv-2403.07009».bivToUnivarYZero_iterate_pderiv_one`.
* `Papers.«arxiv-2403.07009».exists_threshold_algebraic_certificate`.
* `Papers.«arxiv-2403.07009».exists_pderiv_zero_ode_of_bivPoly3`,
  `Papers.«arxiv-2403.07009».exists_pderiv_one_ode_of_bivPoly3`,
  `Papers.«arxiv-2403.07009».exists_pderiv_zero_ode_evalBivFE`,
  `Papers.«arxiv-2403.07009».exists_pderiv_one_ode_evalBivFE`,
  `Papers.«arxiv-2403.07009».exists_pderiv_zero_ode_tutteSeries`,
  `Papers.«arxiv-2403.07009».exists_pderiv_one_ode_tutteSeries`.
* `Papers.«arxiv-2403.07009».isAlgebraic_yCoeff_of_bivPoly3`,
  `Papers.«arxiv-2403.07009».pRecursive_yCoeff_of_bivPoly3`,
  `Papers.«arxiv-2403.07009».pRecursive_yCoeff_tutteSeries`.
* `Papers.«arxiv-2403.07009».eq_tutteSeries_of_evalBivPoly3_tutteP2`,
  `Papers.«arxiv-2403.07009».existsUnique_evalBivPoly3_tutteP2`.
* `Papers.«arxiv-2403.07009».exists_threshold_algebraic_tutteQ`,
  `Papers.«arxiv-2403.07009».evalUnivarPoly2_eval_y_zero_of_evalBivPoly3`,
  `Papers.«arxiv-2403.07009».exists_threshold_step3_verification`,
  `Papers.«arxiv-2403.07009».exists_threshold_step3_verification_holonomic`,
  `Papers.«arxiv-2403.07009».step3_tutte_verification`,
  `Papers.«arxiv-2403.07009».linear_x_zero_geom_witness`: end-to-end Step-3 verification
  theorems and concrete non-polynomial rational witness for Step 1.

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Section
  "Our General Approach" (Step 3 algebraic and holonomic closure, and higher `y`-coefficients) and
  Section "W.T. Tutte's functional equation" / "Our Way".
-/

public section

namespace Papers.arxiv_2403_07009

open scoped Polynomial PowerSeries LaurentSeries

/-! ### Part 1: Extraction of `[y^m] ψ(x, y)` and iterated `y`-derivatives -/

section YCoefficients

/-- The coefficient of `yᵐ` in a bivariate formal power series `ψ(x, y)`, viewed as a univariate
formal power series in `x`. -/
noncomputable def yCoeff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (m : ℕ) : PowerSeries R :=
  xCoeff (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) m

/-- Definitional unfolding of `yCoeff`. -/
theorem yCoeff_def {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) (m : ℕ) :
    yCoeff ψ m = xCoeff (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) m := by
  rfl

/-- The `n`-th coefficient of `yCoeff ψ m` is `[xⁿ yᵐ] ψ`. -/
@[simp]
theorem coeff_yCoeff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (m n : ℕ) :
    PowerSeries.coeff n (yCoeff ψ m) =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m) ψ := by
  rw [yCoeff_def, coeff_xCoeff]
  rw [show Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n =
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.single 0 n + Finsupp.single 1 m) by
    ext k; fin_cases k <;> simp [Finsupp.embDomain_eq_mapDomain]]
  exact MvPowerSeries.coeff_embDomain_rename _ ψ _

/-- Extensionality for bivariate formal power series in terms of `yCoeff`. -/
theorem ext_yCoeff {R : Type*} [CommRing R] {ψ φ : MvPowerSeries (Fin 2) R}
    (h : ∀ m : ℕ, yCoeff ψ m = yCoeff φ m) : ψ = φ :=
  (MvPowerSeries.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).injective (ext_xCoeff h)

/-- The `y⁰`-coefficient of `ψ(x, y)` equals the `y = 0` specialization `ψ(x, 0)`. -/
@[simp]
theorem yCoeff_zero_eq_bivToUnivarYZero {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    yCoeff ψ 0 = bivToUnivarYZero R ψ := by
  ext n; simp

/-- Coefficientwise ring homomorphisms commute with `yCoeff`. -/
theorem map_yCoeff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : MvPowerSeries (Fin 2) R) (m : ℕ) :
    PowerSeries.map φ (yCoeff ψ m) = yCoeff (MvPowerSeries.map φ ψ) m := by
  ext n; simp

private theorem coeff_iterate_pderiv_one {R : Type*} [CommRing R]
    (m : ℕ) (ψ : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.pderiv 1)^[m] ψ) =
      ((d 1 + m).descFactorial m : R) * MvPowerSeries.coeff (d + Finsupp.single 1 m) ψ := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (MvPowerSeries.pderiv 1 ψ), MvPowerSeries.coeff_pderiv]
    have hd : d + Finsupp.single (1 : Fin 2) m + Finsupp.single 1 1 =
        d + Finsupp.single 1 (m + 1) := by
      rw [add_assoc, ← Finsupp.single_add]
    have hidx : (d + Finsupp.single (1 : Fin 2) m) 1 = d 1 + m := by simp
    rw [hd, hidx, ← add_assoc (d 1) m 1, Nat.succ_descFactorial_succ]
    push_cast
    ring

/-- Evaluating `(∂_y)^[m] ψ` at `y = 0` yields `m! • yCoeff ψ m`. -/
theorem bivToUnivarYZero_iterate_pderiv_one {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (m : ℕ) :
    bivToUnivarYZero R ((MvPowerSeries.pderiv 1)^[m] ψ) = (m.factorial : R) • yCoeff ψ m := by
  ext n
  rw [coeff_bivToUnivarYZero, coeff_iterate_pderiv_one, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_yCoeff]
  have h0 : (Finsupp.single (0 : Fin 2) n) 1 = 0 := by simp
  rw [h0, zero_add, Nat.descFactorial_self]

end YCoefficients

/-! ### Part 2: Algebraic zero-certificate for Step 3 -/

section AlgebraicClosure

private theorem finSuccEquiv_C' (R : Type*) [CommRing R] (n : ℕ) (c : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simpa [MvPolynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv R n).commutes c

/-- **Algebraic zero-certificate for Step 3.** Given a functional equation `Q` and nonzero
polynomial relations `P₂(ψ(x, y), x, y) = 0` and `P₁(ψ(x, 0), x) = 0`, there exists a uniform
finite cutoff `N₀ : ℕ` (depending solely on `(Q, P₂, P₁)`) such that for every `(P₂, P₁)`-solution
`ψ`, vanishing of `xCoeff (evalBivFE Q ψ) n` for `n < N₀` implies `IsBivFESolution Q ψ`. -/
theorem exists_threshold_algebraic_certificate {K : Type*} [Field K] (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₂ ψ = 0 →
      evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) → IsBivFESolution Q ψ := by
  obtain ⟨P₄, hP₄, hcert⟩ := exists_bivPoly3_evalBivFE_eq_zero Q hP₂ hP₁
  obtain ⟨N₀, hN₀⟩ := isBivFESolution_of_algebraic_certificate Q hP₄
  exact ⟨N₀, fun ψ hψ hg hinit ↦ hN₀ ψ (hcert ψ hψ hg) hinit⟩

end AlgebraicClosure

/-! ### Part 3: Bivariate polynomial-coefficient linear ODEs in both `x` and `y` -/

section BidirectionalODEs

private noncomputable def bivToIterLaurent (K : Type*) [Field K] :
    MvPowerSeries (Fin 2) K →+* PowerSeries (LaurentSeries K) :=
  (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).comp (bivEquivIter K).toRingEquiv.toRingHom

private theorem bivToIterLaurent_injective (K : Type*) [Field K] :
    Function.Injective (bivToIterLaurent K) :=
  (PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
    HahnSeries.ofPowerSeries_injective).comp (bivEquivIter K).injective

private theorem bivToIterLaurent_C {K : Type*} [Field K] (c : K) :
    bivToIterLaurent K (MvPowerSeries.C c) = PowerSeries.C (HahnSeries.C c) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.C c)) = _
  rw [bivEquivIter_C, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]

private theorem bivToIterLaurent_X_zero {K : Type*} [Field K] :
    bivToIterLaurent K (MvPowerSeries.X 0) = PowerSeries.X := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.X 0)) = _
  rw [bivEquivIter_X_zero, PowerSeries.map_X]

private theorem bivToIterLaurent_X_one {K : Type*} [Field K] :
    bivToIterLaurent K (MvPowerSeries.X 1) =
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.X 1)) = _
  rw [bivEquivIter_X_one, PowerSeries.map_C]

private theorem bivEquivIter_pderiv_zero {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    bivEquivIter R (MvPowerSeries.pderiv 0 ψ) = d⁄dX (bivEquivIter R ψ) := by
  ext n m
  rw [coeff_coeff_bivEquivIter, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative]
  have h1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m) + Finsupp.single 0 1 =
      Finsupp.single 0 (n + 1) + Finsupp.single 1 m := by
    ext k; fin_cases k <;> simp
  have h2 : (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) m) 0 = n := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  rw [h1, h2, ← coeff_coeff_bivEquivIter, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by push_cast; ring,
    mul_comm _ (((n + 1 : ℕ) : R)), ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,
    mul_comm (((n + 1 : ℕ) : PowerSeries R)) _]
  push_cast
  rfl

private theorem bivToIterLaurent_pderiv_zero {K : Type*} [Field K]
    (ψ : MvPowerSeries (Fin 2) K) :
    bivToIterLaurent K (MvPowerSeries.pderiv 0 ψ) = d⁄dX (bivToIterLaurent K ψ) := by
  change PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.pderiv 0 ψ)) =
    d⁄dX (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivEquivIter K ψ))
  rw [bivEquivIter_pderiv_zero, PowerSeries.derivative_map]

private theorem bivToIterLaurent_iterate_pderiv_zero {K : Type*} [Field K]
    (ψ : MvPowerSeries (Fin 2) K) (i : ℕ) :
    bivToIterLaurent K ((MvPowerSeries.pderiv 0)^[i] ψ) = (d⁄dX)^[i] (bivToIterLaurent K ψ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      bivToIterLaurent_pderiv_zero, ih]

private noncomputable def bivPolyEquivIter (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃+* (K[X])[X] :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

private theorem bivPolyEquivIter_C {K : Type*} [Field K] (c : K) :
    bivPolyEquivIter K (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C c)) = _
  rw [finSuccEquiv_C']; simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem bivPolyEquivIter_X_zero {K : Type*} [Field K] :
    bivPolyEquivIter K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private theorem bivPolyEquivIter_X_one {K : Type*} [Field K] :
    bivPolyEquivIter K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 1)) = _
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private noncomputable def evalXYRat (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K →+* (RatFunc K)[X] :=
  (Polynomial.mapRingHom (algebraMap K[X] (RatFunc K))).comp (bivPolyEquivIter K).toRingHom

private theorem evalXYRat_injective (K : Type*) [Field K] :
    Function.Injective (evalXYRat K) :=
  (Polynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))).comp
    (bivPolyEquivIter K).injective

private theorem algebraMap_evalXYRat {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K) :
    algebraMap (RatFunc K)[X] (PowerSeries (LaurentSeries K)) (evalXYRat K p) =
      bivToIterLaurent K (p : MvPowerSeries (Fin 2) K) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [evalXYRat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bivPolyEquivIter_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C, MvPolynomial.coe_C,
      bivToIterLaurent_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K),
      Polynomial.algebraMap_hahnSeries_apply ℤ, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  | add p q ihp ihq => simp only [map_add, MvPolynomial.coe_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.coe_mul] at ih ⊢; rw [ih]; congr 1
    fin_cases i <;> dsimp
    · simp [evalXYRat, bivPolyEquivIter_X_zero, PowerSeries.algebraMap_apply',
        bivToIterLaurent_X_zero]
    · rw [evalXYRat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        bivPolyEquivIter_X_one, Polynomial.coe_mapRingHom, Polynomial.map_C,
        PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C, MvPolynomial.coe_X,
        bivToIterLaurent_X_one, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K),
        Polynomial.algebraMap_hahnSeries_apply ℤ, Polynomial.coe_X]

private theorem aeval_bivToIterLaurent_of_bivPoly3 {K : Type*} [Field K]
    (p : MvPolynomial (Fin 3) K) (ψ : MvPowerSeries (Fin 2) K) :
    Polynomial.aeval (bivToIterLaurent K ψ)
        ((MvPolynomial.finSuccEquiv K 2 p).map (evalXYRat K)) =
      bivToIterLaurent K (evalBivPoly3 p ψ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [finSuccEquiv_C', Polynomial.map_C, Polynomial.aeval_C, algebraMap_evalXYRat,
      MvPolynomial.coe_C, evalBivPoly3_def, MvPolynomial.aeval_C]
    rfl
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.map_add, evalBivPoly3_def] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.map_mul, evalBivPoly3_def] at ih ⊢; rw [ih]; congr 1
    fin_cases i <;> dsimp
    · rw [MvPolynomial.finSuccEquiv_X_zero]; simp [bivToIterLaurent]
    · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [algebraMap_evalXYRat]
    · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [algebraMap_evalXYRat]

private theorem isAlgebraic_bivToIterLaurent_of_bivPoly3 {K : Type*} [Field K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) :
    IsAlgebraic (RatFunc K)[X] (bivToIterLaurent K ψ) := by
  refine ⟨(MvPolynomial.finSuccEquiv K 2 P₂).map (evalXYRat K), fun h0 ↦ ?_, ?_⟩
  · have hR0 : MvPolynomial.finSuccEquiv K 2 P₂ = 0 :=
      Polynomial.map_injective (evalXYRat K) (evalXYRat_injective K) (by simpa using h0)
    exact hP₂ ((MvPolynomial.finSuccEquiv K 2).injective (by simpa using hR0))
  · rw [aeval_bivToIterLaurent_of_bivPoly3, hψ, map_zero]

private theorem clear_ratFunc_poly_denoms {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (p : ι → (RatFunc K)[X]) :
    ∃ (D : K[X]) (q : ι → (K[X])[X]), D ≠ 0 ∧
      ∀ i ∈ s, (q i).map (algebraMap K[X] (RatFunc K)) =
        Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i := by
  classical
  let S : Finset (Σ _ : ι, ℕ) := s.sigma fun i ↦ (p i).support
  let denomOf : (Σ _ : ι, ℕ) → K[X] := fun x ↦ ((p x.1).coeff x.2).denom
  let D : K[X] := ∏ x ∈ S, denomOf x
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ RatFunc.denom_ne_zero _
  let q : ι → (K[X])[X] := fun i ↦
    ∑ j ∈ (p i).support, Polynomial.monomial j
      ((∏ y ∈ S.erase ⟨i, j⟩, denomOf y) * ((p i).coeff j).num)
  refine ⟨D, q, hD_ne, fun i hi ↦ ?_⟩
  have hmul : Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i =
      ∑ j ∈ (p i).support, Polynomial.monomial j
        (algebraMap K[X] (RatFunc K) D * (p i).coeff j) := by
    conv_lhs => rw [(p i).as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmul, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.map_monomial]
  congr 1
  have hij : (⟨i, j⟩ : Σ _ : ι, ℕ) ∈ S := Finset.mem_sigma.mpr ⟨hi, hj⟩
  have hD_fac : D = (∏ y ∈ S.erase ⟨i, j⟩, denomOf y) * denomOf ⟨i, j⟩ := by
    rw [mul_comm, Finset.mul_prod_erase S denomOf hij]
  have hden_ne : algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) ≠ 0 :=
    ((IsFractionRing.injective K[X] (RatFunc K)).ne_iff' (map_zero _)).mpr
      (RatFunc.denom_ne_zero _)
  rw [map_mul, hD_fac, map_mul, mul_assoc]
  congr 1
  calc
    algebraMap K[X] (RatFunc K) ((p i).coeff j).num
      = algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) *
          (algebraMap K[X] (RatFunc K) ((p i).coeff j).num /
            algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩)) := (mul_div_cancel₀ _ hden_ne).symm
    _ = algebraMap K[X] (RatFunc K) (denomOf ⟨i, j⟩) * (p i).coeff j := by
        rw [RatFunc.num_div_denom]

/-- **Bivariate `x`-ODE for algebraic power series.** If `ψ(x, y)` satisfies a nonzero polynomial
equation `P₂(ψ, x, y) = 0` over any field `K`, then `ψ` satisfies a nontrivial linear differential
equation in `∂_x = MvPowerSeries.pderiv 0` with bivariate polynomial coefficients in
`MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_zero_ode_of_bivPoly3 {K : Type*} [Field K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) :
    ∃ (r : ℕ) (a : Fin (r + 1) → MvPolynomial (Fin 2) K), a (Fin.last r) ≠ 0 ∧
      ∑ i, (a i : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 0)^[i] ψ = 0 := by
  have hdf : PowerSeries.IsDFinite (RatFunc K) (bivToIterLaurent K ψ) :=
    PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_bivToIterLaurent_of_bivPoly3 hP₂ hψ)
  obtain ⟨r, p, hp_last, hode⟩ := PowerSeries.isDFinite_def.mp hdf
  obtain ⟨D, q, hD_ne, hq⟩ := clear_ratFunc_poly_denoms (Finset.univ : Finset (Fin (r + 1))) p
  let a : Fin (r + 1) → MvPolynomial (Fin 2) K := fun i ↦ (bivPolyEquivIter K).symm (q i)
  have ha_last : a (Fin.last r) ≠ 0 := by
    intro h0
    have hq0 : q (Fin.last r) = 0 := by simpa [a] using congrArg (bivPolyEquivIter K) h0
    have hmul0 := hq (Fin.last r) (Finset.mem_univ _)
    rw [hq0, Polynomial.map_zero] at hmul0
    have hCD : Polynomial.C (algebraMap K[X] (RatFunc K) D) ≠ 0 :=
      Polynomial.C_ne_zero.mpr
        (((IsFractionRing.injective K[X] (RatFunc K)).ne_iff' (map_zero _)).mpr hD_ne)
    exact (mul_ne_zero hCD hp_last) hmul0.symm
  refine ⟨r, a, ha_last, ?_⟩
  apply bivToIterLaurent_injective K
  rw [map_zero, map_sum]
  have hterm : ∀ i : Fin (r + 1),
      bivToIterLaurent K
          ((a i : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 0)^[i] ψ) =
        Polynomial.C (algebraMap K[X] (RatFunc K) D) •
          (p i • (d⁄dX)^[i] (bivToIterLaurent K ψ)) := fun i ↦ by
    rw [map_mul, bivToIterLaurent_iterate_pderiv_zero, ← algebraMap_evalXYRat]
    have hev : evalXYRat K (a i) = Polynomial.C (algebraMap K[X] (RatFunc K) D) * p i := by
      simpa [evalXYRat, Polynomial.coe_mapRingHom, a] using hq i (Finset.mem_univ i)
    rw [hev, ← Algebra.smul_def, mul_smul]
  simp_rw [hterm, ← Finset.smul_sum, hode, smul_zero]

private theorem evalBivPoly3_rename_swap {R : Type*} [CommRing R]
    (P₂ : MvPolynomial (Fin 3) R) (ψ : MvPowerSeries (Fin 2) R) :
    evalBivPoly3 (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) P₂)
        (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) =
      MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (evalBivPoly3 P₂ ψ) := by
  induction P₂ using MvPolynomial.induction_on with
  | C c => simp [evalBivPoly3_def, MvPowerSeries.algebraMap_apply]
  | add p q ihp ihq => simp only [map_add, evalBivPoly3_def] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.rename_X, evalBivPoly3_def] at ih ⊢; rw [ih]; congr 1
    fin_cases i <;> dsimp <;> simp [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]

private theorem rename_swap_pderiv_one {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (MvPowerSeries.pderiv 1 ψ) =
      MvPowerSeries.pderiv 0 (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) := by
  ext d
  have hd : d = Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding d) := by
    ext k; fin_cases k <;> simp [Finsupp.embDomain_eq_mapDomain]
  have hd1 : d + Finsupp.single (0 : Fin 2) 1 =
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding d + Finsupp.single 1 1) := by
    ext k; fin_cases k <;> simp [Finsupp.embDomain_eq_mapDomain]
  have hL := MvPowerSeries.coeff_embDomain_rename
    (Equiv.swap (0 : Fin 2) 1).toEmbedding (MvPowerSeries.pderiv 1 ψ)
    (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding d)
  have hR := MvPowerSeries.coeff_embDomain_rename
    (Equiv.swap (0 : Fin 2) 1).toEmbedding ψ
    (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding d + Finsupp.single 1 1)
  dsimp only [Equiv.coe_toEmbedding] at hL hR
  conv_lhs => rw [hd]
  rw [hL, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hd1, hR]
  simp [Finsupp.embDomain_eq_mapDomain]

private theorem iterate_pderiv_zero_rename_swap {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) (j : ℕ) :
    (MvPowerSeries.pderiv 0)^[j] (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ) =
      MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ((MvPowerSeries.pderiv 1)^[j] ψ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rename_swap_pderiv_one]

private theorem rename_swap_coe_mvPolynomial {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) :
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (p : MvPowerSeries (Fin 2) R) =
      ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p : MvPolynomial (Fin 2) R) :
        MvPowerSeries (Fin 2) R) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.rename_X, ih]
    fin_cases i <;> simp

/-- **Bivariate `y`-ODE for algebraic power series.** If `ψ(x, y)` satisfies a nonzero polynomial
equation `P₂(ψ, x, y) = 0` over any field `K`, then `ψ` satisfies a nontrivial linear differential
equation in `∂_y = MvPowerSeries.pderiv 1` with bivariate polynomial coefficients in
`MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_one_ode_of_bivPoly3 {K : Type*} [Field K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) :
    ∃ (s : ℕ) (b : Fin (s + 1) → MvPolynomial (Fin 2) K), b (Fin.last s) ≠ 0 ∧
      ∑ j, (b j : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 1)^[j] ψ = 0 := by
  let P₂' : MvPolynomial (Fin 3) K := MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) P₂
  let ψ' : MvPowerSeries (Fin 2) K := MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) ψ
  have hP₂' : P₂' ≠ 0 := fun h0 ↦ hP₂ ((MvPolynomial.renameEquiv K (Equiv.swap 1 2)).injective
    (by simpa [P₂'] using h0))
  have hψ' : evalBivPoly3 P₂' ψ' = 0 := by rw [evalBivPoly3_rename_swap, hψ, map_zero]
  obtain ⟨s, a, ha_last, hode⟩ := exists_pderiv_zero_ode_of_bivPoly3 hP₂' hψ'
  let b : Fin (s + 1) → MvPolynomial (Fin 2) K :=
    fun j ↦ MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (a j)
  have hb_last : b (Fin.last s) ≠ 0 := fun h0 ↦
    ha_last ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).injective
      (by simpa [b] using h0))
  refine ⟨s, b, hb_last, ?_⟩
  apply (MvPowerSeries.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).injective
  change MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)
      (∑ j, (b j : MvPowerSeries (Fin 2) K) * (MvPowerSeries.pderiv 1)^[j] ψ) =
    MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) 0
  rw [map_zero, map_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hode
  rw [map_mul, rename_swap_coe_mvPolynomial, ← iterate_pderiv_zero_rename_swap]
  have hswap : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (b j) = a j := by
    dsimp only [b]
    rw [MvPolynomial.rename_rename, show (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘
      Equiv.swap (0 : Fin 2) 1 = id from funext (fun x ↦ by fin_cases x <;> decide),
      MvPolynomial.rename_id, AlgHom.id_apply]
  rw [hswap]

/-- Under nonzero polynomial relations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`,
`evalBivFE Q ψ` satisfies a nontrivial linear ODE in `∂_x` with coefficients in
`MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_zero_ode_evalBivFE {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0)
    (hg : evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0) :
    ∃ (r : ℕ) (a : Fin (r + 1) → MvPolynomial (Fin 2) K), a (Fin.last r) ≠ 0 ∧
      ∑ i, (a i : MvPowerSeries (Fin 2) K) *
        (MvPowerSeries.pderiv 0)^[i] (evalBivFE Q ψ) = 0 := by
  obtain ⟨P₄, hP₄, hcert⟩ := exists_bivPoly3_evalBivFE_eq_zero Q hP₂ hP₁
  exact exists_pderiv_zero_ode_of_bivPoly3 hP₄ (hcert ψ hψ hg)

/-- Under nonzero polynomial relations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0`,
`evalBivFE Q ψ` satisfies a nontrivial linear ODE in `∂_y` with coefficients in
`MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_one_ode_evalBivFE {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0)
    (hg : evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0) :
    ∃ (s : ℕ) (b : Fin (s + 1) → MvPolynomial (Fin 2) K), b (Fin.last s) ≠ 0 ∧
      ∑ j, (b j : MvPowerSeries (Fin 2) K) *
        (MvPowerSeries.pderiv 1)^[j] (evalBivFE Q ψ) = 0 := by
  obtain ⟨P₄, hP₄, hcert⟩ := exists_bivPoly3_evalBivFE_eq_zero Q hP₂ hP₁
  exact exists_pderiv_one_ode_of_bivPoly3 hP₄ (hcert ψ hψ hg)

/-- Over any field `K`, `tutteSeries K` satisfies a nontrivial linear ODE in `∂_x` with bivariate
polynomial coefficients in `MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_zero_ode_tutteSeries (K : Type*) [Field K] :
    ∃ (r : ℕ) (a : Fin (r + 1) → MvPolynomial (Fin 2) K), a (Fin.last r) ≠ 0 ∧
      ∑ i, (a i : MvPowerSeries (Fin 2) K) *
        (MvPowerSeries.pderiv 0)^[i] (tutteSeries K) = 0 :=
  exists_pderiv_zero_ode_of_bivPoly3 (tutteP2_ne_zero K) (algebraic_tutteSeries K)

/-- Over any field `K`, `tutteSeries K` satisfies a nontrivial linear ODE in `∂_y` with bivariate
polynomial coefficients in `MvPolynomial (Fin 2) K`. -/
theorem exists_pderiv_one_ode_tutteSeries (K : Type*) [Field K] :
    ∃ (s : ℕ) (b : Fin (s + 1) → MvPolynomial (Fin 2) K), b (Fin.last s) ≠ 0 ∧
      ∑ j, (b j : MvPowerSeries (Fin 2) K) *
        (MvPowerSeries.pderiv 1)^[j] (tutteSeries K) = 0 :=
  exists_pderiv_one_ode_of_bivPoly3 (tutteP2_ne_zero K) (algebraic_tutteSeries K)

end BidirectionalODEs

/-! ### Part 4: Algebraicity and P-recursiveness of higher `y`-coefficients `[y^m] ψ(x, y)` -/

section HigherYCoefficients

private theorem charZero_laurentSeries (K : Type*) [Field K] [CharZero K] :
    CharZero (LaurentSeries K) :=
  charZero_of_inj_zero fun n hn ↦ by
    rw [← map_natCast (HahnSeries.C : K →+* LaurentSeries K) n,
      ← map_zero (HahnSeries.C : K →+* LaurentSeries K)] at hn
    exact Nat.cast_eq_zero.mp (HahnSeries.C_injective hn)

private theorem isAlgebraic_iterate_derivative {k K : Type*} [Field k] [Field K] [Algebra k K]
    [CharZero K] {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) (m : ℕ) :
    IsAlgebraic k[X] ((d⁄dX)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact PowerSeries.isAlgebraic_derivative_of_isAlgebraic ih

private theorem coeff_iterate_divX {A : Type*} [Semiring A]
    (s : ℕ) (p : A[X]) (k : ℕ) :
    ((Polynomial.divX)^[s] p).coeff k = p.coeff (k + s) := by
  induction s generalizing p k with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply, ih, Polynomial.coeff_divX]; ring_nf

private theorem X_pow_mul_iterate_divX {A : Type*} [CommRing A]
    (s : ℕ) (p : A[X]) (hp : ∀ k < s, p.coeff k = 0) :
    Polynomial.X ^ s * (Polynomial.divX)^[s] p = p := by
  induction s generalizing p with
  | zero => simp
  | succ s ih =>
    have hp0 : p.coeff 0 = 0 := hp 0 (Nat.zero_lt_succ s)
    have hdiv : ∀ k < s, p.divX.coeff k = 0 := fun k hk ↦ by
      rw [Polynomial.coeff_divX]; exact hp (k + 1) (Nat.succ_lt_succ hk)
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih p.divX hdiv]
    have hx := Polynomial.X_mul_divX_add p
    rwa [hp0, map_zero, add_zero] at hx

private theorem constantCoeff_algebraMap_ratFunc_poly {K : Type*} [Field K]
    (c : (K[X])[X]) :
    PowerSeries.constantCoeff
        (algebraMap (RatFunc K)[X] (PowerSeries (LaurentSeries K))
          (c.map (algebraMap K[X] (RatFunc K)))) =
      algebraMap K[X] (LaurentSeries K) (c.coeff 0) := by
  rw [PowerSeries.algebraMap_apply', ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]

private theorem constantCoeff_bivToIterLaurent_rename_swap {K : Type*} [Field K]
    (φ : MvPowerSeries (Fin 2) K) :
    PowerSeries.constantCoeff
        (bivToIterLaurent K (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) φ)) =
      (bivToUnivarYZero K φ : LaurentSeries K) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0 (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
      (bivEquivIter K (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) φ))) = _
  rw [PowerSeries.coeff_map, ← xCoeff_def, ← yCoeff_def, yCoeff_zero_eq_bivToUnivarYZero]

/-- **Algebraicity of higher `y`-coefficients.** Over any field `K` of characteristic zero, if
`ψ(x, y)` satisfies a nonzero bivariate algebraic equation `P₂(ψ, x, y) = 0`, then every
coefficient `yCoeff ψ m = [yᵐ] ψ(x, y)` is algebraic over `K[X]`. -/
theorem isAlgebraic_yCoeff_of_bivPoly3 {K : Type*} [Field K] [CharZero K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) (m : ℕ) :
    IsAlgebraic K[X] (yCoeff ψ m) := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let P₂' : MvPolynomial (Fin 3) K := MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) P₂
  let ψ' : MvPowerSeries (Fin 2) K := MvPowerSeries.rename σ ψ
  have hP₂' : P₂' ≠ 0 := fun h0 ↦ hP₂ ((MvPolynomial.renameEquiv K (Equiv.swap 1 2)).injective
    (by simpa [P₂'] using h0))
  have hψ' : evalBivPoly3 P₂' ψ' = 0 := by rw [evalBivPoly3_rename_swap, hψ, map_zero]
  have halg0 := isAlgebraic_bivToIterLaurent_of_bivPoly3 hP₂' hψ'
  have : CharZero (LaurentSeries K) := charZero_laurentSeries K
  let F : PowerSeries (LaurentSeries K) := (d⁄dX)^[m] (bivToIterLaurent K ψ')
  obtain ⟨P, hP_ne, hP_eval⟩ := isAlgebraic_iterate_derivative halg0 m
  obtain ⟨D, q, hD_ne, hq⟩ := clear_ratFunc_poly_denoms P.support P.coeff
  let ι_y : (K[X])[X] →+* (RatFunc K)[X] := Polynomial.mapRingHom (algebraMap K[X] (RatFunc K))
  let Q : Polynomial (K[X])[X] := ∑ j ∈ P.support, Polynomial.monomial j (q j)
  have hQ_map : Q.map ι_y = Polynomial.C (Polynomial.C (algebraMap K[X] (RatFunc K) D)) * P := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.coe_mapRingHom, hq j hj, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hC_ne : Polynomial.C (Polynomial.C (algebraMap K[X] (RatFunc K) D)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr
        (((IsFractionRing.injective K[X] (RatFunc K)).ne_iff' (map_zero _)).mpr hD_ne))
    exact mul_ne_zero hC_ne hP_ne (by simpa [h0] using hQ_map.symm)
  have hQ_eval : Polynomial.aeval F (Q.map ι_y) = 0 := by rw [hQ_map, map_mul, hP_eval, mul_zero]
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image Q.support
    (fun j ↦ (Q.coeff j).natTrailingDegree) (Polynomial.support_nonempty.mpr hQ_ne)
  let s : ℕ := (Q.coeff j₀).natTrailingDegree
  let Q₀ : Polynomial (K[X])[X] :=
    ∑ j ∈ Q.support, Polynomial.monomial j ((Polynomial.divX)^[s] (Q.coeff j))
  have hQ_fac : Q = Polynomial.C (Polynomial.X ^ s) * Q₀ := by
    rw [Finset.mul_sum]
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial]
    congr 1
    exact (X_pow_mul_iterate_divX s (Q.coeff j) fun k hk ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hk (hj₀_min j hj))).symm
  have hQ₀_eval : Polynomial.aeval F (Q₀.map ι_y) = 0 := by
    have hmul0 : (PowerSeries.X : PowerSeries (LaurentSeries K)) ^ s *
        Polynomial.aeval F (Q₀.map ι_y) = 0 := by
      have hXpow : algebraMap (RatFunc K)[X] (PowerSeries (LaurentSeries K))
          (ι_y (Polynomial.X ^ s)) = (PowerSeries.X : PowerSeries (LaurentSeries K)) ^ s := by
        simp [ι_y, PowerSeries.algebraMap_apply']
      rw [← hXpow, ← Polynomial.aeval_C (R := (RatFunc K)[X]) F, ← map_mul, ← Polynomial.map_C,
        ← Polynomial.map_mul, ← hQ_fac]
      exact hQ_eval
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero s PowerSeries.X_ne_zero)
  let ev0 : (K[X])[X] →+* K[X] := Polynomial.evalRingHom 0
  let R₀ : Polynomial K[X] := Q₀.map ev0
  have hR₀_ne : R₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun r : Polynomial K[X] ↦ r.coeff j₀) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero] at hc
    have hQ₀_j₀ : Q₀.coeff j₀ = (Polynomial.divX)^[s] (Q.coeff j₀) := by
      simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hj₀_mem h),
        ite_eq_left rfl]
    rw [hQ₀_j₀, coeff_iterate_divX, zero_add] at hc
    exact (Polynomial.trailingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀_mem)) hc
  have hR₀_eval : Polynomial.aeval (PowerSeries.constantCoeff F) R₀ = 0 := by
    have hconst := congrArg PowerSeries.constantCoeff hQ₀_eval
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂] at hconst
    rw [← hconst, Polynomial.aeval_def, Polynomial.eval₂_map]
    refine Polynomial.eval₂_congr (RingHom.ext fun c ↦ ?_) rfl rfl
    simp [ev0, ι_y, constantCoeff_algebraMap_ratFunc_poly, Polynomial.coeff_zero_eq_eval_zero]
  have hF_const : PowerSeries.constantCoeff F =
      (((m.factorial : K) • yCoeff ψ m : PowerSeries K) : LaurentSeries K) := by
    have hF_eq : F = bivToIterLaurent K
        (MvPowerSeries.rename σ ((MvPowerSeries.pderiv 1)^[m] ψ)) := by
      dsimp only [F, ψ']
      rw [← bivToIterLaurent_iterate_pderiv_zero, iterate_pderiv_zero_rename_swap]
    rw [hF_eq, constantCoeff_bivToIterLaurent_rename_swap, bivToUnivarYZero_iterate_pderiv_one]
  have halg_smul : IsAlgebraic (RatFunc K)
      (((m.factorial : K) • yCoeff ψ m : PowerSeries K) : LaurentSeries K) :=
    IsAlgebraic.extendScalars (IsFractionRing.injective K[X] (RatFunc K))
      ⟨R₀, hR₀_ne, by rwa [← hF_const]⟩
  have hfac_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hy_eq : (yCoeff ψ m : LaurentSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K) (RatFunc.C (m.factorial : K)⁻¹) *
        (((m.factorial : K) • yCoeff ψ m : PowerSeries K) : LaurentSeries K) := by
    have hC_inv : algebraMap (RatFunc K) (LaurentSeries K) (RatFunc.C (m.factorial : K)⁻¹) =
        HahnSeries.C (m.factorial : K)⁻¹ := by
      rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
        (LaurentSeries K)]
      simp [Polynomial.algebraMap_hahnSeries_apply, HahnSeries.ofPowerSeries_C]
    have hsmul : (((m.factorial : K) • yCoeff ψ m : PowerSeries K) : LaurentSeries K) =
        HahnSeries.C (m.factorial : K) * (yCoeff ψ m : LaurentSeries K) := by
      rw [Algebra.smul_def, PowerSeries.algebraMap_eq, PowerSeries.coe_mul, PowerSeries.coe_C]
    rw [hC_inv, hsmul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_mul]
  rw [← PowerSeries.isAlgebraic_coe_iff (k := K), hy_eq]
  exact (isAlgebraic_algebraMap _).mul halg_smul

/-- **P-recursiveness of higher `y`-coefficients.** Over any field `K` of characteristic zero, if
`ψ(x, y)` satisfies a nonzero bivariate algebraic equation `P₂(ψ, x, y) = 0`, then every
coefficient `yCoeff ψ m = [yᵐ] ψ(x, y)` is D-finite over `K` and its `x`-coefficients satisfy a
nontrivial polynomial recurrence over `K[X]`. -/
theorem pRecursive_yCoeff_of_bivPoly3 {K : Type*} [Field K] [CharZero K]
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 P₂ ψ = 0) (m : ℕ) :
    PowerSeries.IsDFinite K (yCoeff ψ m) ∧
      ∃ (r : ℕ) (q : Fin (r + 1) → K[X]), q (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ, ∑ i, (q i).eval (n : K) • PowerSeries.coeff (n + i) (yCoeff ψ m) = 0 :=
  have hdf := PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_yCoeff_of_bivPoly3 hP₂ hψ m)
  ⟨hdf, PowerSeries.isDFinite_iff_pRecursive.mp hdf⟩

/-- Over any field `K` of characteristic zero, every `yᵐ`-coefficient `yCoeff (tutteSeries K) m`
of Tutte's triangulation series is D-finite over `K` and satisfies a nontrivial polynomial
recurrence over `K[X]`. -/
theorem pRecursive_yCoeff_tutteSeries (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    PowerSeries.IsDFinite K (yCoeff (tutteSeries K) m) ∧
      ∃ (r : ℕ) (q : Fin (r + 1) → K[X]), q (Fin.last r) ≠ 0 ∧
        ∀ n : ℕ,
          ∑ i, (q i).eval (n : K) • PowerSeries.coeff (n + i) (yCoeff (tutteSeries K) m) = 0 :=
  pRecursive_yCoeff_of_bivPoly3 (tutteP2_ne_zero K) (algebraic_tutteSeries K) m

end HigherYCoefficients

/-! ### Part 5: Uniqueness of `tutteP2` for Tutte's equation -/

section TutteP2Uniqueness

private noncomputable def evalXZeroHom (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →+* PowerSeries R :=
  PowerSeries.constantCoeff.comp (bivEquivIter R).toRingEquiv.toRingHom

private theorem evalXZeroHom_apply {R : Type*} [CommRing R] (ψ : MvPowerSeries (Fin 2) R) :
    evalXZeroHom R ψ = xCoeff ψ 0 := by
  dsimp only [evalXZeroHom]
  simp [xCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem evalXZeroHom_X_zero {R : Type*} [CommRing R] :
    evalXZeroHom R (MvPowerSeries.X 0) = 0 := by
  rw [evalXZeroHom_apply, xCoeff_X_zero]; simp

private theorem evalXZeroHom_X_one {R : Type*} [CommRing R] :
    evalXZeroHom R (MvPowerSeries.X 1) = PowerSeries.X := by
  rw [evalXZeroHom_apply, xCoeff_X_one]; simp

private theorem xCoeff_zero_eq_one_of_evalBivPoly3_tutteP2 {R : Type*} [CommRing R] [IsDomain R]
    {ψ : MvPowerSeries (Fin 2) R} (hψ : evalBivPoly3 (tutteP2 R) ψ = 0) :
    xCoeff ψ 0 = 1 := by
  let ψ₀ : PowerSeries R := xCoeff ψ 0
  let Y : PowerSeries R := PowerSeries.X
  have hx0 := congrArg (evalXZeroHom R) hψ
  rw [tutteP2_def, evalBivPoly3_def, map_zero] at hx0
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalXZeroHom_X_zero,
    evalXZeroHom_X_one] at hx0
  rw [evalXZeroHom_apply] at hx0
  set A₀ : PowerSeries R := Y ^ 2 * ψ₀ ^ 2 + (0 - Y - Y ^ 2) * ψ₀ + Y
  set B₀ : PowerSeries R := 1 - Y * ψ₀
  have hfac : Y * (Y * ψ₀ - 1) ^ 4 * (ψ₀ - 1) * (Y * ψ₀ - Y - 1) ^ 3 = 0 := by
    have hA : A₀ = Y * (Y * ψ₀ - 1) * (ψ₀ - 1) := by dsimp [A₀]; ring
    have hAB : A₀ + B₀ = (Y * ψ₀ - 1) * (Y * ψ₀ - Y - 1) := by dsimp [A₀, B₀]; ring
    have hpol : A₀ ^ 4 + 3 * B₀ * A₀ ^ 3 + (8 * 0 + 3) * B₀ ^ 2 * A₀ ^ 2 +
        (1 - 20 * 0) * B₀ ^ 3 * A₀ + 0 * (16 * 0 - 1) * B₀ ^ 4 = A₀ * (A₀ + B₀) ^ 3 := by ring
    rw [hpol, hAB, hA] at hx0
    linear_combination hx0
  have hY : Y ≠ 0 := PowerSeries.X_ne_zero
  have h1 : Y * ψ₀ - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 0) h0; simp [Y] at hc
  have h2 : Y * ψ₀ - Y - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 0) h0; simp [Y] at hc
  rcases mul_eq_zero.mp hfac with hL | h3
  · rcases mul_eq_zero.mp hL with hLL | hψ1
    · rcases mul_eq_zero.mp hLL with hY0 | h1'
      · exact absurd hY0 hY
      · exact absurd (eq_zero_of_pow_eq_zero h1') h1
    · exact sub_eq_zero.mp hψ1
  · exact absurd (eq_zero_of_pow_eq_zero h3) h2

private theorem aeval_powerSeries_sub_eq_mul_of_coeff_zero_eq {S : Type*} [CommRing S]
    (F : Polynomial (PowerSeries S)) {u v : PowerSeries S}
    (h0 : PowerSeries.coeff 0 u = PowerSeries.coeff 0 v) :
    ∃ W : PowerSeries S, F.eval u - F.eval v = (u - v) * W ∧
      PowerSeries.coeff 0 W = PowerSeries.coeff 0 (F.derivative.eval v) := by
  induction F using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨WP, hWP, hWP0⟩ := ihP
    obtain ⟨WQ, hWQ, hWQ0⟩ := ihQ
    exact ⟨WP + WQ, by simp only [Polynomial.eval_add]; linear_combination hWP + hWQ,
      by simp only [Polynomial.eval_add, map_add, hWP0, hWQ0]⟩
  | monomial m c =>
    refine ⟨c * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j), ?_, ?_⟩
    · simp only [Polynomial.eval_monomial]
      rw [← mul_sub, ← mul_assoc, mul_comm (u - v) c, mul_assoc]
      congr 1; clear c
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
        have hsum : (u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - j) =
            v * ((u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < m := Finset.mem_range.mp hj
          rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hsum, ← ih]; ring
    · rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      have h0' : PowerSeries.constantCoeff u = PowerSeries.constantCoeff v := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sum, map_pow,
        map_natCast, h0']
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ]
        have hsum0 : ∑ j ∈ Finset.range (m + 1),
            PowerSeries.constantCoeff v ^ j * PowerSeries.constantCoeff v ^ (m - j) =
            ((m + 1 : ℕ) : S) * PowerSeries.constantCoeff v ^ m := by
          have hterm : ∀ j ∈ Finset.range (m + 1),
              PowerSeries.constantCoeff v ^ j * PowerSeries.constantCoeff v ^ (m - j) =
                PowerSeries.constantCoeff v ^ m := fun j hj ↦ by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum0]
        push_cast
        ring

private theorem coeff_mul_eq_zero_imp_eq {S : Type*} [CommRing S] [IsDomain S]
    {z W : PowerSeries S} (hW0 : PowerSeries.coeff 0 W ≠ 0) (hmul : z * W = 0) : z = 0 := by
  classical
  by_contra hz0
  have hex : ∃ k : ℕ, PowerSeries.coeff k z ≠ 0 := by
    by_contra h; push Not at h; exact hz0 (PowerSeries.ext h)
  let k : ℕ := Nat.find hex
  have hk_ne : PowerSeries.coeff k z ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ a < k, PowerSeries.coeff a z = 0 := fun a ha ↦
    not_not.mp (Nat.find_min hex ha)
  have hc := congrArg (PowerSeries.coeff k) hmul
  rw [map_zero, PowerSeries.coeff_mul] at hc
  have hmem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)
  rw [Finset.sum_eq_single (k, 0)] at hc
  · exact mul_ne_zero hk_ne hW0 hc
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : a < k := by
      have hab_ne : a ≠ k ∨ b ≠ 0 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      omega
    dsimp only; rw [hk_lt a ha, zero_mul]
  · intro hnot; exact absurd hmem hnot

private theorem evalXY_bivEquivIter_evalBivPoly3 {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3) R) (ψ : MvPowerSeries (Fin 2) R) :
    let evalXY : MvPolynomial (Fin 2) R →+* PowerSeries (PowerSeries R) :=
      (bivEquivIter R).toRingEquiv.toRingHom.comp
        (MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1]).toRingHom
    ((MvPolynomial.finSuccEquiv R 2 P).map evalXY).eval (bivEquivIter R ψ) =
      bivEquivIter R (evalBivPoly3 P ψ) := by
  intro evalXY
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [finSuccEquiv_C', Polynomial.map_C, Polynomial.eval_C, evalBivPoly3_def,
      MvPolynomial.aeval_C]
    dsimp only [evalXY]
    simp [MvPowerSeries.algebraMap_apply]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, evalBivPoly3_def] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, evalBivPoly3_def] at ih ⊢
    rw [ih]; congr 1
    fin_cases i <;> dsimp
    · rw [MvPolynomial.finSuccEquiv_X_zero]; simp
    · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [evalXY]
    · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
      simp [evalXY]

private theorem deriv_tutteP2_at_tutteSeries_x_zero {R : Type*} [CommRing R] :
    let evalXY : MvPolynomial (Fin 2) R →+* PowerSeries (PowerSeries R) :=
      (bivEquivIter R).toRingEquiv.toRingHom.comp
        (MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1]).toRingHom
    PowerSeries.coeff 0
        ((((MvPolynomial.finSuccEquiv R 2 (tutteP2 R)).map evalXY).derivative).eval
          (bivEquivIter R (tutteSeries R))) =
      -PowerSeries.X * (1 - PowerSeries.X) ^ 4 := by
  intro evalXY
  have hderiv : ∀ P : MvPolynomial (Fin 3) R,
      ((MvPolynomial.finSuccEquiv R 2 P).map evalXY).derivative =
        (MvPolynomial.finSuccEquiv R 2 (MvPolynomial.pderiv 0 P)).map evalXY := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [finSuccEquiv_C']; simp
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.pderiv_mul, Polynomial.map_mul,
        Polynomial.derivative_mul, ih]
      fin_cases i <;> dsimp
      · have h0 : MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X 0) = Polynomial.X :=
          MvPolynomial.finSuccEquiv_X_zero
        simp [h0]
      · have h1 : MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X 1) =
            Polynomial.C (MvPolynomial.X 0) := by
          rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [h1, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      · have h2 : MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X 2) =
            Polynomial.C (MvPolynomial.X 1) := by
          rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
        simp [h2, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  rw [hderiv, evalXY_bivEquivIter_evalBivPoly3, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change evalXZeroHom R (evalBivPoly3 (MvPolynomial.pderiv 0 (tutteP2 R)) (tutteSeries R)) = _
  rw [tutteP2_def]
  simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    evalBivPoly3_def, map_zero, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    evalXZeroHom_X_zero, evalXZeroHom_X_one]
  rw [evalXZeroHom_apply, xCoeff_tutteSeries_zero]
  ring

/-- **Uniqueness of `tutteP2` for Tutte's equation.** Over any integral domain `R`, `tutteSeries R`
is the unique bivariate formal power series `ψ(x, y)` satisfying `tutteP2(ψ, x, y) = 0`. -/
theorem eq_tutteSeries_of_evalBivPoly3_tutteP2 {R : Type*} [CommRing R] [IsDomain R]
    {ψ : MvPowerSeries (Fin 2) R} (hψ : evalBivPoly3 (tutteP2 R) ψ = 0) :
    ψ = tutteSeries R := by
  let evalXY : MvPolynomial (Fin 2) R →+* PowerSeries (PowerSeries R) :=
    (bivEquivIter R).toRingEquiv.toRingHom.comp
      (MvPolynomial.aeval ![MvPowerSeries.X 0, MvPowerSeries.X 1]).toRingHom
  let F : Polynomial (PowerSeries (PowerSeries R)) :=
    (MvPolynomial.finSuccEquiv R 2 (tutteP2 R)).map evalXY
  let u : PowerSeries (PowerSeries R) := bivEquivIter R ψ
  let v : PowerSeries (PowerSeries R) := bivEquivIter R (tutteSeries R)
  have hu0 : PowerSeries.coeff 0 u = 1 := by
    dsimp only [u]; rw [← xCoeff_def]; exact xCoeff_zero_eq_one_of_evalBivPoly3_tutteP2 hψ
  have hv0 : PowerSeries.coeff 0 v = 1 := by
    dsimp only [v]; rw [← xCoeff_def]; exact xCoeff_tutteSeries_zero R
  obtain ⟨W, hW_eq, hW0⟩ := aeval_powerSeries_sub_eq_mul_of_coeff_zero_eq F (hu0.trans hv0.symm)
  have hFu : F.eval u = 0 := by
    dsimp only [F, u]; rw [evalXY_bivEquivIter_evalBivPoly3, hψ, map_zero]
  have hFv : F.eval v = 0 := by
    dsimp only [F, v]; rw [evalXY_bivEquivIter_evalBivPoly3, algebraic_tutteSeries R, map_zero]
  have hmul : (u - v) * W = 0 := by rw [← hW_eq, hFu, hFv, sub_self]
  have hW0_eq : PowerSeries.coeff 0 W = -PowerSeries.X * (1 - PowerSeries.X) ^ 4 :=
    hW0.trans deriv_tutteP2_at_tutteSeries_x_zero
  have hW0_ne : PowerSeries.coeff 0 W ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) (hW0_eq.symm.trans h0); simp at hc
  exact (bivEquivIter R).injective (sub_eq_zero.mp (coeff_mul_eq_zero_imp_eq hW0_ne hmul))

/-- Existence and uniqueness of the formal power series solution to the eliminated bivariate
algebraic equation `tutteP2(ψ, x, y) = 0` over any integral domain `R`. -/
theorem existsUnique_evalBivPoly3_tutteP2 (R : Type*) [CommRing R] [IsDomain R] :
    ∃! ψ : MvPowerSeries (Fin 2) R, evalBivPoly3 (tutteP2 R) ψ = 0 :=
  ⟨tutteSeries R, algebraic_tutteSeries R, fun _ hψ ↦ eq_tutteSeries_of_evalBivPoly3_tutteP2 hψ⟩

end TutteP2Uniqueness

/-! ### Part 6: End-to-end Step-3 verification and linear-at-`x = 0` witness -/

section EndToEndStep3

/-- Step-3 algebraic verification certificate for Tutte's functional equation: over any field
`K`, there exists a uniform finite cutoff `N₀ : ℕ` such that every candidate series `ψ` solving
`tutteP2(ψ(x, y), x, y) = 0` and `tutteP1(ψ(x, 0), x) = 0` solves `tutteQ` identically once the
first `N₀` initial `x`-coefficients of `evalBivFE (tutteQ K) ψ` vanish. -/
theorem exists_threshold_algebraic_tutteQ (K : Type*) [Field K] :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 (tutteP2 K) ψ = 0 →
      evalUnivarPoly2 (tutteP1 K) (bivToUnivarYZero K ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE (tutteQ K) ψ) n = 0) →
      IsBivFESolution (tutteQ K) ψ :=
  exists_threshold_algebraic_certificate (tutteQ K) (tutteP2_ne_zero K) (tutteP1_ne_zero K)

/-- Specializing `y = 0` in `P₂(ψ(x, y), x, y) = 0` yields the univariate algebraic equation
`P₂(ψ(x, 0), x, 0) = 0` (`main.tex:136`). -/
theorem evalUnivarPoly2_eval_y_zero_of_evalBivPoly3 {R : Type*} [CommRing R]
    (P₂ : MvPolynomial (Fin 3) R) {ψ : MvPowerSeries (Fin 2) R}
    (hψ : evalBivPoly3 P₂ ψ = 0) :
    evalUnivarPoly2
      (MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) R)] P₂)
      (bivToUnivarYZero R ψ) = 0 := by
  have hhom : ∀ p : MvPolynomial (Fin 3) R,
      evalUnivarPoly2
          (MvPolynomial.aeval
            ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) R)] p)
          (bivToUnivarYZero R ψ) =
        bivToUnivarYZero R (evalBivPoly3 p ψ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [evalUnivarPoly2_def, evalBivPoly3_def, MvPowerSeries.algebraMap_apply]
    | add p q ihp ihq =>
      simp only [map_add, evalUnivarPoly2_def, evalBivPoly3_def] at ihp ihq ⊢; rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [map_mul, evalUnivarPoly2_def, evalBivPoly3_def] at ih ⊢; rw [ih]; congr 1
      fin_cases i <;> dsimp <;> simp
  rw [hhom P₂, hψ, map_zero]

/-- **End-to-end Step-3 verification (algebraic ansatz).** When `Q` uniquely determines its
solution `ψ_sol` and nonzero polynomial relations `P₂(ψ, x, y) = 0` and `P₁(ψ(x, 0), x) = 0` are
given, there exists a uniform cutoff `N₀ : ℕ` (depending solely on `(Q, P₂, P₁)`) such that for
every `(P₂, P₁)`-solution `ψ`, vanishing of the first `N₀` `x`-coefficients of `evalBivFE Q ψ`
implies `IsBivFESolution Q ψ`, `ψ = ψ_sol`, and `evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ_sol) = 0`.
-/
theorem exists_threshold_step3_verification {K : Type*} [Field K]
    (Q : MvPolynomial (Fin 4) K) {ψ_sol : MvPowerSeries (Fin 2) K}
    (huniq : ∀ φ : MvPowerSeries (Fin 2) K, IsBivFESolution Q φ → φ = ψ_sol)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₂ ψ = 0 →
      evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) →
      IsBivFESolution Q ψ ∧ ψ = ψ_sol ∧ evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ_sol) = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_algebraic_certificate Q hP₂ hP₁
  refine ⟨N₀, fun ψ hψ hg hinit ↦ ?_⟩
  have hQ := hN₀ ψ hψ hg hinit
  have heq := huniq ψ hQ
  exact ⟨hQ, heq, heq ▸ hg⟩

/-- **End-to-end Step-3 verification (holonomic ansatz).** Characteristic-zero holonomic
counterpart of `exists_threshold_step3_verification` via `exists_threshold_holonomic_certificate`.
-/
theorem exists_threshold_step3_verification_holonomic {K : Type*} [Field K] [CharZero K]
    (Q : MvPolynomial (Fin 4) K) {ψ_sol : MvPowerSeries (Fin 2) K}
    (huniq : ∀ φ : MvPowerSeries (Fin 2) K, IsBivFESolution Q φ → φ = ψ_sol)
    {P₂ : MvPolynomial (Fin 3) K} (hP₂ : P₂ ≠ 0)
    {P₁ : MvPolynomial (Fin 2) K} (hP₁ : P₁ ≠ 0) :
    ∃ N₀ : ℕ, ∀ ψ : MvPowerSeries (Fin 2) K,
      evalBivPoly3 P₂ ψ = 0 →
      evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ) = 0 →
      (∀ n < N₀, xCoeff (evalBivFE Q ψ) n = 0) →
      IsBivFESolution Q ψ ∧ ψ = ψ_sol ∧ evalUnivarPoly2 P₁ (bivToUnivarYZero K ψ_sol) = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_holonomic_certificate Q hP₂ hP₁
  refine ⟨N₀, fun ψ hψ hg hinit ↦ ?_⟩
  have hQ := hN₀ ψ hψ hg hinit
  have heq := huniq ψ hQ
  exact ⟨hQ, heq, heq ▸ hg⟩

/-- **End-to-end Step-3 verification for Tutte's equation.** Over any field `K`, any bivariate
series `ψ` solving `tutteP2(ψ, x, y) = 0` equals `tutteSeries K`, solves `tutteQ K`, and has
`y = 0` slice solving `tutteP1 K`. -/
theorem step3_tutte_verification (K : Type*) [Field K]
    {ψ : MvPowerSeries (Fin 2) K} (hψ : evalBivPoly3 (tutteP2 K) ψ = 0) :
    ψ = tutteSeries K ∧ IsBivFESolution (tutteQ K) ψ ∧
      evalUnivarPoly2 (tutteP1 K) (bivToUnivarYZero K ψ) = 0 := by
  have heq : ψ = tutteSeries K := eq_tutteSeries_of_evalBivPoly3_tutteP2 hψ
  subst heq
  exact ⟨rfl, isBivFESolution_tutteQ K, algebraic_tutteSeries_yZero K⟩

/-- Joint non-vacuity witness for `isRational_xCoeff_of_linear_at_x_zero`: the functional equation
`(1 - y) ψ(x, y) - x ψ(x, 0) - 1 = 0` admits the non-polynomial rational bivariate solution
`ψ(x, y) = ∑_{n, m} xⁿ yᵐ`, verifying all Step-1 conclusions simultaneously. -/
theorem linear_x_zero_geom_witness (K : Type*) [Field K] :
    let Q : MvPolynomial (Fin 4) K :=
      (1 - MvPolynomial.X 3) * MvPolynomial.X 0 - MvPolynomial.X 2 * MvPolynomial.X 1 - 1
    let ψ : MvPowerSeries (Fin 2) K :=
      (bivEquivIter K).symm (PowerSeries.mk fun _ ↦ PowerSeries.mk fun _ ↦ (1 : K))
    IsBivFESolution Q ψ ∧
      PowerSeries.IsRational (xCoeff ψ 0) ∧
      (∀ p : K[X], (p : PowerSeries K) ≠ xCoeff ψ 0) ∧
      dQpsi Q ψ = ((1 - Polynomial.X : K[X]) : PowerSeries K) ∧
      dQpsi Q ψ ≠ 0 ∧
      ∀ n : ℕ, PowerSeries.IsRational (xCoeff ψ n) := by
  intro Q ψ
  let A : K[X] := 1 - Polynomial.X
  let B : K[X] := 1
  have hA : A ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    simp [A] at hc
  have h1y : (1 - PowerSeries.X) * PowerSeries.mk (fun _ ↦ (1 : K)) = 1 := by
    ext m; cases m <;> simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  have hy0 : bivEvalYZero K ψ =
      (bivEquivIter K).symm (PowerSeries.mk fun _ ↦ (1 : PowerSeries K)) := by
    ext d
    rw [coeff_bivEvalYZero]
    conv_rhs => rw [coeff_bivEquivIter_symm, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hd
    · simp [ψ, coeff_bivEquivIter_symm]
    · rfl
  have hQ : IsBivFESolution Q ψ := by
    have hev1 : evalBivFE (1 : MvPolynomial (Fin 4) K) ψ = 1 := by
      rw [← MvPolynomial.C_1, evalBivFE_C, map_one]
    rw [isBivFESolution_def]
    apply (bivEquivIter K).injective
    rw [map_zero]
    simp only [Q, evalBivFE_sub, evalBivFE_mul, evalBivFE_X_zero, evalBivFE_X_one,
      evalBivFE_X_two, evalBivFE_X_three, hev1, map_sub, map_mul, map_one, bivEquivIter_X_zero,
      bivEquivIter_X_one]
    rw [hy0]
    simp only [ψ, AlgEquiv.apply_symm_apply]
    rw [sub_mul, one_mul]
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_zero, map_sub, map_sub, map_sub, PowerSeries.coeff_one]
    have hc1 : PowerSeries.coeff n
        (PowerSeries.C (PowerSeries.X : PowerSeries K) *
          PowerSeries.mk (fun _ ↦ PowerSeries.mk fun _ ↦ (1 : K))) =
        PowerSeries.X * PowerSeries.mk (fun _ ↦ (1 : K)) := by
      rw [PowerSeries.coeff_mul]
      refine (Finset.sum_eq_single (0, n) ?_ ?_).trans ?_
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have ha : a ≠ 0 := fun ha0 ↦ hne (Prod.ext ha0 (by omega))
        simp [PowerSeries.coeff_C, ha]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hnot
      · simp
    rw [hc1]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, ↓reduceIte, sub_zero]
      linear_combination h1y
    | succ m =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, Nat.succ_ne_zero,
        ↓reduceIte, sub_zero]
      linear_combination h1y
  have hlin : MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) K[X]),
        MvPolynomial.C Polynomial.X] Q =
      MvPolynomial.C A * MvPolynomial.X 0 - MvPolynomial.C B := by
    simp [Q, A, B, MvPolynomial.C_sub]
  obtain ⟨h0, hd_eq, hd_ne, hrat⟩ := isRational_xCoeff_of_linear_at_x_zero hQ hA hlin
  refine ⟨hQ, h0, fun p hp ↦ ?_, hd_eq, hd_ne, hrat⟩
  have hc := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    show xCoeff ψ 0 = PowerSeries.mk fun _ ↦ (1 : K) by simp [ψ, xCoeff_def],
    PowerSeries.coeff_mk] at hc
  exact zero_ne_one hc

end EndToEndStep3

end Papers.arxiv_2403_07009
