module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.LinearODE
public import PaperLib.RingTheory.PowerSeries.LogDeterminant
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2406_00175.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log

/-!
# The $q$-Riccati Equation and All-Order WKB Asymptotic Series

This module formalizes the $q$-Riccati reformulation and all-order WKB expansion of involutive
second-order $q$-difference equations from Sections 2.5--2.6 of Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`):

* the analytic $q$-Riccati ratio `qRiccatiRatio` and equation `IsQRiccatiSolution`, together with
  its equivalence `isQRiccatiSolution_qRiccatiRatio_iff` to `IsInvolutiveQDE` for
  nowhere-vanishing solutions;
* the formal $q$-shift automorphism `formalShift` / `formalShiftAlgEquiv` representing
  $\sigma_\hbar = \exp(\hbar D)$ on `PowerSeries A` for any differential $\mathbb{Q}$-algebra
  $(A, D)$, constructed via `PowerSeries.expDerivationAlgEquiv`;
* the formal $q$-Riccati equation `IsFormalQRiccatiSol`, its shifted form
  `isFormalQRiccatiSol_iff_shifted`, the exact all-order recursive formal solution
  `qRiccatiCoeff` / `qRiccatiSeries`, existence (`qRiccatiSeries_isFormalQRiccatiSol`),
  uniqueness (`qRiccatiSeries_unique`), and the exact first-order ratio identity
  `qRiccatiCoeff_one_div_zero`;
* the all-order formal logarithm coefficients `logRiccatiCoeff` expressed via the
  Littlewood--Cadogan Hessenberg determinant `PowerSeries.coeff_logOf_eq_det`
  (`logRiccatiCoeff_eq_det`), the $\phi_1(\hbar D)$ shift-averaging operator `formalLogShiftOp`,
  and the exact all-order WKB series `wkbS` / `wkbSeries` satisfying `formalLogShiftOp_wkbSeries`
  and `formalLogShiftOp_unique`;
* the total-derivative correction series `wkbChi`, the exact decomposition
  `logR_eq_hbarS_add_deriv_chi`, invariance of all higher WKB orders `wkbS_shift_const` and
  `wkbChi_shift_const` under logarithmic branch shifts $2\pi i (m - n)$, the formal and analytic
  wavefunction factorizations (`wkb_primitive_sub_eq`, `wkb_formal_exp_factorization`,
  `theorem_wkb_solution_analytic`), and the $q$-periodicity relation between logarithmic branches
  (`corollary_log_index_q_periodicity`, `corollary_log_index_linear_dep`);
* concrete non-vacuity witnesses on the non-constant differential $\mathbb{Q}$-algebra
  `(ℚ⟦X⟧, x ∂_x)` and on analytic complex solutions.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2406_00175

open PowerSeries
open scoped PowerSeries

public section

/-! ### 1. Analytic $q$-Riccati Equation -/

/-- The $q$-Riccati ratio $\mathcal{R}(x, q) = \psi(qx) / \psi(x)$ attached to a function
`ψ : ℂ → ℂ` and shift parameter `q : ℂ`. -/
noncomputable def qRiccatiRatio (q : ℂ) (ψ : ℂ → ℂ) (x : ℂ) : ℂ :=
  ψ (q * x) / ψ x

/-- Definitional equation for `qRiccatiRatio`. -/
theorem qRiccatiRatio_def (q : ℂ) (ψ : ℂ → ℂ) :
    qRiccatiRatio q ψ = fun x ↦ ψ (q * x) / ψ x := by rfl

/-- Pointwise evaluation of `qRiccatiRatio`. -/
@[simp]
theorem qRiccatiRatio_apply (q : ℂ) (ψ : ℂ → ℂ) (x : ℂ) :
    qRiccatiRatio q ψ x = ψ (q * x) / ψ x := by rfl

/-- A function `R : ℂ → ℂ` satisfies the analytic $q$-Riccati equation with potential `T` and shift
parameter `q` if `R x * R (q⁻¹ * x) - 2 * T x * R (q⁻¹ * x) + 1 = 0` for all `x : ℂ`. -/
def IsQRiccatiSolution (q : ℂ) (T R : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, R x * R (q⁻¹ * x) - 2 * T x * R (q⁻¹ * x) + 1 = 0

/-- Unfolding characterization of `IsQRiccatiSolution`. -/
@[simp]
theorem isQRiccatiSolution_iff (q : ℂ) (T R : ℂ → ℂ) :
    IsQRiccatiSolution q T R ↔
      ∀ x : ℂ, R x * R (q⁻¹ * x) - 2 * T x * R (q⁻¹ * x) + 1 = 0 := by rfl

/-- For nonzero `q`, the analytic $q$-Riccati equation is equivalent to its $q$-shifted form
`R x * (R (q * x) - 2 * T (q * x)) + 1 = 0`. -/
theorem isQRiccatiSolution_iff_shifted {q : ℂ} (hq : q ≠ 0) (T R : ℂ → ℂ) :
    IsQRiccatiSolution q T R ↔
      ∀ x : ℂ, R x * (R (q * x) - 2 * T (q * x)) + 1 = 0 := by
  simp only [isQRiccatiSolution_iff]
  constructor
  · intro h x
    have hx := h (q * x)
    rw [inv_mul_cancel_left₀ hq] at hx
    linear_combination hx
  · intro h x
    have hx := h (q⁻¹ * x)
    rw [mul_inv_cancel_left₀ hq] at hx
    linear_combination hx

/-- For nonzero `q` and a nowhere-vanishing function `ψ : ℂ → ℂ`, the $q$-Riccati ratio
`qRiccatiRatio q ψ` solves the $q$-Riccati equation with potential `T` if and only if `ψ` solves
the involutive second-order $q$-difference equation `IsInvolutiveQDE q T ψ`. -/
theorem isQRiccatiSolution_qRiccatiRatio_iff {q : ℂ} (hq : q ≠ 0) {T ψ : ℂ → ℂ}
    (hψ : ∀ x : ℂ, ψ x ≠ 0) :
    IsQRiccatiSolution q T (qRiccatiRatio q ψ) ↔ IsInvolutiveQDE q T ψ := by
  simp only [isQRiccatiSolution_iff, isInvolutiveQDE_iff, qRiccatiRatio_apply]
  refine forall_congr' fun x ↦ ?_
  rw [mul_inv_cancel_left₀ hq]
  set a := ψ (q * x)
  set b := ψ x
  set c := ψ (q⁻¹ * x)
  have hb : b ≠ 0 := hψ x
  have hc : c ≠ 0 := hψ (q⁻¹ * x)
  have hrew : a / b * (b / c) - 2 * T x * (b / c) + 1 = (a - 2 * T x * b + c) / c := by
    field_simp [hb, hc]
  rw [hrew, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linear_combination h
    · exact absurd h hc
  · intro h
    left
    linear_combination h

/-- Multiplying `ψ` by a nowhere-vanishing $q$-periodic function leaves its $q$-Riccati ratio
invariant. -/
theorem qRiccatiRatio_mul_qPeriodic {q : ℂ} {θ ψ : ℂ → ℂ} (hθ : IsQPeriodic q θ)
    (hθ0 : ∀ x : ℂ, θ x ≠ 0) (x : ℂ) :
    qRiccatiRatio q (θ * ψ) x = qRiccatiRatio q ψ x := by
  simp only [qRiccatiRatio_apply, Pi.mul_apply, (isQPeriodic_iff q θ).mp hθ x]
  exact mul_div_mul_left _ _ (hθ0 x)

/-! ### 2. Formal $q$-Shift Automorphism on Differential $\mathbb{Q}$-Algebras -/

section FormalShift

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma Ico_one_succ (n : ℕ) : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
  ext k; simp

private lemma liftLinear_deriv_mul (D : Derivation ℚ A A) (F G : A⟦X⟧) :
    liftLinear D.toLinearMap (F * G) =
      F * liftLinear D.toLinearMap G + G * liftLinear D.toLinearMap F := by
  ext n
  simp only [coeff_liftLinear, coeff_mul, map_add, map_sum, Derivation.coeFn_coe, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ ↦ by simp
  · rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ coeff p.1 G * D (coeff p.2 F))]
    refine Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]

private lemma liftLinear_deriv_algebraMap (D : Derivation ℚ A A) (c : ℚ⟦X⟧) :
    liftLinear D.toLinearMap (algebraMap ℚ⟦X⟧ A⟦X⟧ c) = 0 := by
  ext n
  rw [coeff_liftLinear, map_zero]
  change D (coeff n (map (algebraMap ℚ A) c)) = 0
  rw [coeff_map, Derivation.map_algebraMap]

private noncomputable def liftDeriv (D : Derivation ℚ A A) :
    Derivation ℚ⟦X⟧ A⟦X⟧ A⟦X⟧ where
  toFun := liftLinear D.toLinearMap
  map_add' F G := map_add (liftLinear D.toLinearMap) F G
  map_smul' c F := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, liftLinear_deriv_mul,
      liftLinear_deriv_algebraMap, mul_zero, add_zero]
  map_one_eq_zero' := by
    ext n
    change coeff n (liftLinear D.toLinearMap 1) = coeff n 0
    rw [coeff_liftLinear, map_zero, coeff_one]
    split_ifs
    · exact D.map_one_eq_zero
    · exact map_zero D
  leibniz' F G := by simpa [smul_eq_mul] using liftLinear_deriv_mul D F G

private noncomputable def shiftDeriv (D : Derivation ℚ A A) :
    Derivation ℚ⟦X⟧ A⟦X⟧ A⟦X⟧ :=
  (X : A⟦X⟧) • liftDeriv D

private lemma shiftDeriv_neg (D : Derivation ℚ A A) :
    shiftDeriv (-D) = -shiftDeriv D := by
  ext F n
  change coeff n (X * liftLinear (-D).toLinearMap F) = coeff n (-(X * liftLinear D.toLinearMap F))
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ m => simp [coeff_succ_X_mul]

private lemma isOrderIncreasing_shiftDeriv (D : Derivation ℚ A A) :
    IsOrderIncreasing ℚ (restrictDerivationLinear (shiftDeriv D)) := by
  rw [isOrderIncreasing_def]
  intro n F hF
  rw [moduleCoeff_eq_coeff]
  change coeff n (X * liftLinear D.toLinearMap F) = 0
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_liftLinear]
    have hm : coeff m F = 0 := by simpa [moduleCoeff_eq_coeff] using hF m (Nat.lt_succ_self m)
    rw [hm, map_zero]

private lemma pow_restrictDerivationLinear_shiftDeriv (D : Derivation ℚ A A) (r : ℕ) (F : A⟦X⟧) :
    ((restrictDerivationLinear (shiftDeriv D)) ^ r) F =
      X ^ r * mk (fun k ↦ D^[r] (coeff k F)) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul, Function.iterate_zero, id_eq]
    ext k; simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change X * liftLinear D.toLinearMap (X ^ r * mk (fun k ↦ D^[r] (coeff k F))) =
      X ^ (r + 1) * mk (fun k ↦ D^[r + 1] (coeff k F))
    ext n
    cases n with
    | zero => simp [coeff_zero_X_mul, pow_succ', mul_assoc]
    | succ m =>
      rw [coeff_succ_X_mul, coeff_liftLinear, pow_succ', mul_assoc, coeff_succ_X_mul,
        coeff_X_pow_mul', coeff_X_pow_mul']
      split_ifs
      · simp [Function.iterate_succ_apply']
      · simp

private lemma coeff_pow_restrictDerivationLinear_shiftDeriv (D : Derivation ℚ A A)
    (r n : ℕ) (F : A⟦X⟧) :
    coeff n (((restrictDerivationLinear (shiftDeriv D)) ^ r) F) =
      if r ≤ n then D^[r] (coeff (n - r) F) else 0 := by
  rw [pow_restrictDerivationLinear_shiftDeriv, coeff_X_pow_mul']
  split_ifs <;> simp

/-- The formal $q$-shift operator $\sigma_\hbar = \exp(\hbar D)$ on `PowerSeries A`, acting on
$F = \sum_{n=0}^\infty F_n \hbar^n$ by
$[\hbar^n](\sigma_\hbar F) = \sum_{l=0}^n \frac{1}{l!} D^l(F_{n-l})$. -/
noncomputable def formalShift (D : Derivation ℚ A A) (F : PowerSeries A) : PowerSeries A :=
  mk fun n ↦ ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℚ)⁻¹ : ℚ) • D^[l] (coeff (n - l) F)

/-- Definitional equation for `formalShift`. -/
theorem formalShift_def (D : Derivation ℚ A A) (F : PowerSeries A) :
    formalShift D F =
      mk fun n ↦
        ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℚ)⁻¹ : ℚ) • D^[l] (coeff (n - l) F) := by rfl

/-- Coefficient formula for `formalShift`. -/
@[simp]
theorem coeff_formalShift (D : Derivation ℚ A A) (F : PowerSeries A) (n : ℕ) :
    coeff n (formalShift D F) =
      ∑ l ∈ Finset.range (n + 1), ((l.factorial : ℚ)⁻¹ : ℚ) • D^[l] (coeff (n - l) F) := by
  rw [formalShift_def, coeff_mk]

/-- The formal $q$-shift preserves the constant term of every formal power series. -/
@[simp]
theorem constantCoeff_formalShift (D : Derivation ℚ A A) (F : PowerSeries A) :
    constantCoeff (formalShift D F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalShift]
  simp [coeff_zero_eq_constantCoeff_apply]

private lemma formalShift_eq_expDerivationAlgEquiv (D : Derivation ℚ A A) (F : A⟦X⟧) :
    formalShift D F = expDerivationAlgEquiv (shiftDeriv D) (isOrderIncreasing_shiftDeriv D) F := by
  ext n
  rw [coeff_formalShift]
  change _ = coeff n (evalSeriesEndo (exp ℚ) (restrictDerivationLinear (shiftDeriv D)) F)
  rw [← moduleCoeff_eq_coeff (R := ℚ), moduleCoeff_evalSeriesEndo]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [moduleCoeff_eq_coeff, coeff_pow_restrictDerivationLinear_shiftDeriv, coeff_exp, one_div]
  simp [hln]

/-- The formal $q$-shift $\sigma_\hbar = \exp(\hbar D)$ as a `ℚ⟦X⟧`-algebra automorphism of
`A⟦X⟧`, with inverse `formalShift (-D)`. -/
noncomputable def formalShiftAlgEquiv (D : Derivation ℚ A A) : A⟦X⟧ ≃ₐ[ℚ⟦X⟧] A⟦X⟧ :=
  expDerivationAlgEquiv (shiftDeriv D) (isOrderIncreasing_shiftDeriv D)

/-- Applying `formalShiftAlgEquiv D` agrees with `formalShift D`. -/
@[simp]
theorem formalShiftAlgEquiv_apply (D : Derivation ℚ A A) (F : A⟦X⟧) :
    formalShiftAlgEquiv D F = formalShift D F :=
  (formalShift_eq_expDerivationAlgEquiv D F).symm

/-- Applying the inverse of `formalShiftAlgEquiv D` agrees with `formalShift (-D)`. -/
@[simp]
theorem formalShiftAlgEquiv_symm_apply (D : Derivation ℚ A A) (F : A⟦X⟧) :
    (formalShiftAlgEquiv D).symm F = formalShift (-D) F := by
  have hneg :
      restrictDerivationLinear (shiftDeriv (-D)) = -restrictDerivationLinear (shiftDeriv D) := by
    ext G n
    change coeff n (shiftDeriv (-D) G) = coeff n (-(shiftDeriv D G))
    rw [shiftDeriv_neg]; rfl
  rw [formalShift_eq_expDerivationAlgEquiv (-D) F]
  change evalSeriesEndo (exp ℚ) (-restrictDerivationLinear (shiftDeriv D)) F =
    evalSeriesEndo (exp ℚ) (restrictDerivationLinear (shiftDeriv (-D))) F
  rw [hneg]

/-- `formalShift D` is multiplicative on `PowerSeries A`. -/
@[simp]
theorem formalShift_mul (D : Derivation ℚ A A) (F G : PowerSeries A) :
    formalShift D (F * G) = formalShift D F * formalShift D G := by
  rw [← formalShiftAlgEquiv_apply, map_mul, formalShiftAlgEquiv_apply, formalShiftAlgEquiv_apply]

/-- `formalShift D` is additive on `PowerSeries A`. -/
@[simp]
theorem formalShift_add (D : Derivation ℚ A A) (F G : PowerSeries A) :
    formalShift D (F + G) = formalShift D F + formalShift D G := by
  rw [← formalShiftAlgEquiv_apply, map_add, formalShiftAlgEquiv_apply, formalShiftAlgEquiv_apply]

/-- `formalShift D` preserves subtraction on `PowerSeries A`. -/
@[simp]
theorem formalShift_sub (D : Derivation ℚ A A) (F G : PowerSeries A) :
    formalShift D (F - G) = formalShift D F - formalShift D G := by
  rw [← formalShiftAlgEquiv_apply, map_sub, formalShiftAlgEquiv_apply, formalShiftAlgEquiv_apply]

/-- `formalShift D` preserves `1`. -/
@[simp]
theorem formalShift_one (D : Derivation ℚ A A) : formalShift D (1 : PowerSeries A) = 1 := by
  rw [← formalShiftAlgEquiv_apply, map_one]

/-- `formalShift D` preserves `0`. -/
@[simp]
theorem formalShift_zero (D : Derivation ℚ A A) : formalShift D (0 : PowerSeries A) = 0 := by
  rw [← formalShiftAlgEquiv_apply, map_zero]

/-- `formalShift D` and `formalShift (-D)` are mutual inverses: `σ_ħ (σ_{-ħ} F) = F`. -/
@[simp]
theorem formalShift_comp_neg (D : Derivation ℚ A A) (F : PowerSeries A) :
    formalShift D (formalShift (-D) F) = F := by
  rw [← formalShiftAlgEquiv_symm_apply D, ← formalShiftAlgEquiv_apply D, AlgEquiv.apply_symm_apply]

/-- `formalShift (-D)` and `formalShift D` are mutual inverses: `σ_{-ħ} (σ_ħ F) = F`. -/
@[simp]
theorem formalShift_neg_comp (D : Derivation ℚ A A) (F : PowerSeries A) :
    formalShift (-D) (formalShift D F) = F := by
  rw [← formalShiftAlgEquiv_symm_apply D, ← formalShiftAlgEquiv_apply D, AlgEquiv.symm_apply_apply]

/-- `formalShift D` commutes with scalar multiplication by `2 : A`. -/
theorem formalShift_two_smul (D : Derivation ℚ A A) (F : PowerSeries A) :
    formalShift D ((2 : A) • F) = (2 : A) • formalShift D F := by
  have htwo : ∀ G : PowerSeries A, (2 : A) • G = G + G := fun G ↦ by ext n; simp [two_mul]
  rw [htwo, formalShift_add, ← htwo]

/-! ### 3. Formal $q$-Riccati Equation and All-Order Recursive Solution -/

/-- A formal power series `R : PowerSeries A` solves the formal $q$-Riccati equation associated
to derivation `D` and potential series `T` if
`R * formalShift (-D) R - (2 : A) • T * formalShift (-D) R + 1 = 0`. -/
def IsFormalQRiccatiSol (D : Derivation ℚ A A) (T R : PowerSeries A) : Prop :=
  R * formalShift (-D) R - (2 : A) • T * formalShift (-D) R + 1 = 0

/-- Unfolding characterization of `IsFormalQRiccatiSol`. -/
@[simp]
theorem isFormalQRiccatiSol_iff (D : Derivation ℚ A A) (T R : PowerSeries A) :
    IsFormalQRiccatiSol D T R ↔
      R * formalShift (-D) R - (2 : A) • T * formalShift (-D) R + 1 = 0 := by rfl

/-- Applying the formal shift automorphism `formalShift D` transforms the formal $q$-Riccati
equation into `R * (formalShift D R - (2 : A) • formalShift D T) + 1 = 0`. -/
theorem isFormalQRiccatiSol_iff_shifted (D : Derivation ℚ A A) (T R : PowerSeries A) :
    IsFormalQRiccatiSol D T R ↔
      R * (formalShift D R - (2 : A) • formalShift D T) + 1 = 0 := by
  rw [isFormalQRiccatiSol_iff]
  constructor
  · intro h
    have h1 := congrArg (formalShift D) h
    rw [formalShift_add, formalShift_sub, formalShift_mul, formalShift_mul, formalShift_two_smul,
      formalShift_comp_neg, formalShift_one, formalShift_zero] at h1
    linear_combination h1
  · intro h
    have h1 := congrArg (formalShift (-D)) h
    rw [formalShift_add, formalShift_mul, formalShift_sub, formalShift_two_smul,
      formalShift_neg_comp, formalShift_neg_comp, formalShift_one, formalShift_zero] at h1
    linear_combination h1

/-- Reindexed coefficient expansion of `R * formalShift D U`. -/
theorem coeff_mul_formalShift (D : Derivation ℚ A A) (R U : PowerSeries A) (n : ℕ) :
    coeff n (R * formalShift D U) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (m + 1),
          ((l.factorial : ℚ)⁻¹ : ℚ) • (coeff (m - l) R * D^[l] (coeff (n - m) U)) := by
  rw [coeff_mul]
  have hL :
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 R * coeff p.2 (formalShift D U) =
        ∑ x ∈ (Finset.antidiagonal n).sigma (fun p ↦ Finset.range (p.2 + 1)),
          ((x.2.factorial : ℚ)⁻¹ : ℚ) • (coeff x.1.1 R * D^[x.2] (coeff (x.1.2 - x.2) U)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_formalShift, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_smul_comm _ _ _
  have hR :
      ∑ m ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (m + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) • (coeff (m - l) R * D^[l] (coeff (n - m) U)) =
        ∑ y ∈ (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (m + 1)),
          ((y.2.factorial : ℚ)⁻¹ : ℚ) • (coeff (y.1 - y.2) R * D^[y.2] (coeff (n - y.1) U)) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun m ↦ Finset.range (m + 1)) fun y ↦
      ((y.2.factorial : ℚ)⁻¹ : ℚ) • (coeff (y.1 - y.2) R * D^[y.2] (coeff (n - y.1) U))).symm
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun x ↦ ⟨x.1.1 + x.2, x.2⟩)
    (fun y ↦ ⟨(y.1 - y.2, n - y.1 + y.2), y.2⟩)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hy ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
    refine Sigma.ext ?_ (heq_of_eq rfl)
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx
    dsimp only
    have h1 : x.1.1 + x.2 - x.2 = x.1.1 := by omega
    have h2 : n - (x.1.1 + x.2) = x.1.2 - x.2 := by omega
    rw [h1, h2]

private lemma coeff_formalQRiccati_shifted_pos (D : Derivation ℚ A A) (T R : PowerSeries A)
    {n : ℕ} (hn : 1 ≤ n) :
    coeff n (R * (formalShift D R - (2 : A) • formalShift D T) + 1) =
      2 * (constantCoeff R - constantCoeff T) * coeff n R +
        (∑ m ∈ Finset.Ico 1 n,
          ∑ l ∈ Finset.range (m + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) •
              (coeff (m - l) R * D^[l] (coeff (n - m) R - 2 * coeff (n - m) T)) +
        ∑ l ∈ Finset.Icc 1 n,
          ((l.factorial : ℚ)⁻¹ : ℚ) •
            (coeff (n - l) R * D^[l] (constantCoeff R - 2 * constantCoeff T)) -
        2 * constantCoeff R * coeff n T) := by
  have hsub : formalShift D R - (2 : A) • formalShift D T = formalShift D (R - (2 : A) • T) := by
    rw [formalShift_sub, formalShift_two_smul]
  have h1 : coeff n (1 : PowerSeries A) = 0 := by rw [coeff_one]; simp [show n ≠ 0 by omega]
  rw [map_add, h1, add_zero, hsub, coeff_mul_formalShift]
  let f : ℕ → A := fun m ↦
    ∑ l ∈ Finset.range (m + 1),
      ((l.factorial : ℚ)⁻¹ : ℚ) • (coeff (m - l) R * D^[l] (coeff (n - m) (R - (2 : A) • T)))
  change ∑ m ∈ Finset.range (n + 1), f m = _
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hn]
  have hf0 : f 0 = constantCoeff R * coeff n R - 2 * constantCoeff R * coeff n T := by
    simp only [f, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id_eq, map_sub, coeff_smul,
      smul_eq_mul, coeff_zero_eq_constantCoeff_apply]
    ring
  have hfn : f n =
      coeff n R * (constantCoeff R - 2 * constantCoeff T) +
        ∑ l ∈ Finset.Icc 1 n,
          ((l.factorial : ℚ)⁻¹ : ℚ) •
            (coeff (n - l) R * D^[l] (constantCoeff R - 2 * constantCoeff T)) := by
    simp only [f, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_smul,
      smul_eq_mul]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Ico_one_succ]
    simp
  have hmid :
      ∑ m ∈ Finset.Ico 1 n, f m =
        ∑ m ∈ Finset.Ico 1 n,
          ∑ l ∈ Finset.range (m + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) •
              (coeff (m - l) R * D^[l] (coeff (n - m) R - 2 * coeff (n - m) T)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_sub, coeff_smul, smul_eq_mul]
  rw [hf0, hfn, hmid]
  ring

/-- Recursive coefficients `R_n` of the formal power series solution to the formal $q$-Riccati
equation, given leading branch root `R₀` and inverse discriminant `invDisc` satisfying
`2 * (R₀ - constantCoeff T) * invDisc = 1`. -/
noncomputable def qRiccatiCoeff (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) :
    ℕ → A
  | 0 => R₀
  | n + 1 =>
    -invDisc *
      ((Finset.Ico 1 (n + 1)).attach.sum (fun m ↦
        (Finset.range (m.1 + 1)).attach.sum (fun l ↦
          have _ := Finset.mem_Ico.mp m.2
          have _ := Finset.mem_range.mp l.2
          ((l.1.factorial : ℚ)⁻¹ : ℚ) •
            (qRiccatiCoeff D T R₀ invDisc (m.1 - l.1) *
              D^[l.1] (qRiccatiCoeff D T R₀ invDisc (n + 1 - m.1) -
                2 * coeff (n + 1 - m.1) T)))) +
      (Finset.Icc 1 (n + 1)).attach.sum (fun l ↦
        have _ := Finset.mem_Icc.mp l.2
        ((l.1.factorial : ℚ)⁻¹ : ℚ) •
          (qRiccatiCoeff D T R₀ invDisc (n + 1 - l.1) *
            D^[l.1] (R₀ - 2 * constantCoeff T))) -
      2 * R₀ * coeff (n + 1) T)
termination_by n => n
decreasing_by all_goals (simp_wf; omega)

/-- Leading-order (`n = 0`) coefficient of `qRiccatiCoeff`. -/
@[simp]
theorem qRiccatiCoeff_zero (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) :
    qRiccatiCoeff D T R₀ invDisc 0 = R₀ := by
  rw [qRiccatiCoeff]

/-- Recursive formula for `qRiccatiCoeff` at positive index `n + 1`. -/
theorem qRiccatiCoeff_succ (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) (n : ℕ) :
    qRiccatiCoeff D T R₀ invDisc (n + 1) =
      -invDisc *
        (∑ m ∈ Finset.Ico 1 (n + 1),
          ∑ l ∈ Finset.range (m + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) •
              (qRiccatiCoeff D T R₀ invDisc (m - l) *
                D^[l] (qRiccatiCoeff D T R₀ invDisc (n + 1 - m) -
                  2 * coeff (n + 1 - m) T)) +
        ∑ l ∈ Finset.Icc 1 (n + 1),
          ((l.factorial : ℚ)⁻¹ : ℚ) •
            (qRiccatiCoeff D T R₀ invDisc (n + 1 - l) *
              D^[l] (R₀ - 2 * constantCoeff T)) -
        2 * R₀ * coeff (n + 1) T) := by
  conv_lhs => rw [qRiccatiCoeff]
  congr 1; congr 1; congr 1
  · refine (Finset.sum_attach (Finset.Ico 1 (n + 1)) fun m ↦
      ∑ l ∈ Finset.range (m + 1),
        ((l.factorial : ℚ)⁻¹ : ℚ) •
          (qRiccatiCoeff D T R₀ invDisc (m - l) *
            D^[l] (qRiccatiCoeff D T R₀ invDisc (n + 1 - m) - 2 * coeff (n + 1 - m) T))) ▸ ?_
    refine Finset.sum_congr rfl fun m _ ↦
      Finset.sum_attach (Finset.range (m.1 + 1)) fun l ↦
        ((l.factorial : ℚ)⁻¹ : ℚ) •
          (qRiccatiCoeff D T R₀ invDisc (m.1 - l) *
            D^[l] (qRiccatiCoeff D T R₀ invDisc (n + 1 - m.1) - 2 * coeff (n + 1 - m.1) T))
  · exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun l ↦
      ((l.factorial : ℚ)⁻¹ : ℚ) •
        (qRiccatiCoeff D T R₀ invDisc (n + 1 - l) * D^[l] (R₀ - 2 * constantCoeff T))

/-- The formal $q$-Riccati power series `∑ R_n ħ^n` constructed from `qRiccatiCoeff`. -/
noncomputable def qRiccatiSeries (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) :
    PowerSeries A :=
  mk (qRiccatiCoeff D T R₀ invDisc)

/-- Definitional equation for `qRiccatiSeries`. -/
theorem qRiccatiSeries_def (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) :
    qRiccatiSeries D T R₀ invDisc = mk (qRiccatiCoeff D T R₀ invDisc) := by rfl

/-- Coefficient evaluation of `qRiccatiSeries`. -/
@[simp]
theorem coeff_qRiccatiSeries (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) (n : ℕ) :
    coeff n (qRiccatiSeries D T R₀ invDisc) = qRiccatiCoeff D T R₀ invDisc n := by
  rw [qRiccatiSeries_def, coeff_mk]

/-- Constant coefficient of `qRiccatiSeries`. -/
@[simp]
theorem constantCoeff_qRiccatiSeries (D : Derivation ℚ A A) (T : PowerSeries A) (R₀ invDisc : A) :
    constantCoeff (qRiccatiSeries D T R₀ invDisc) = R₀ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qRiccatiSeries, qRiccatiCoeff_zero]

/-- Existence of the all-order recursive formal $q$-Riccati solution: if `R₀` lies on the
classical curve `R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0` and `2 * (R₀ - constantCoeff T)` has
inverse `invDisc`, then `qRiccatiSeries D T R₀ invDisc` solves `IsFormalQRiccatiSol D T`. -/
theorem qRiccatiSeries_isFormalQRiccatiSol (D : Derivation ℚ A A) (T : PowerSeries A)
    {R₀ invDisc : A} (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1) :
    IsFormalQRiccatiSol D T (qRiccatiSeries D T R₀ invDisc) := by
  rw [isFormalQRiccatiSol_iff_shifted]
  ext n
  rw [map_zero]
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_sub, constantCoeff_smul,
      smul_eq_mul, constantCoeff_formalShift, constantCoeff_qRiccatiSeries, map_one]
    linear_combination hR₀
  | succ k =>
    rw [coeff_formalQRiccati_shifted_pos D T (qRiccatiSeries D T R₀ invDisc) (Nat.succ_pos k)]
    simp only [constantCoeff_qRiccatiSeries, coeff_qRiccatiSeries]
    set S : A :=
      ∑ m ∈ Finset.Ico 1 (k + 1),
        ∑ l ∈ Finset.range (m + 1),
          ((l.factorial : ℚ)⁻¹ : ℚ) •
            (qRiccatiCoeff D T R₀ invDisc (m - l) *
              D^[l] (qRiccatiCoeff D T R₀ invDisc (k + 1 - m) - 2 * coeff (k + 1 - m) T)) +
      ∑ l ∈ Finset.Icc 1 (k + 1),
        ((l.factorial : ℚ)⁻¹ : ℚ) •
          (qRiccatiCoeff D T R₀ invDisc (k + 1 - l) * D^[l] (R₀ - 2 * constantCoeff T)) -
      2 * R₀ * coeff (k + 1) T
    rw [qRiccatiCoeff_succ D T R₀ invDisc k]
    linear_combination -S * hdisc

/-- Uniqueness of the formal $q$-Riccati solution with prescribed leading branch root `R₀` away
from branch points (`2 * (R₀ - constantCoeff T) * invDisc = 1`). -/
theorem qRiccatiSeries_unique (D : Derivation ℚ A A) (T R : PowerSeries A)
    {R₀ invDisc : A} (hconst : constantCoeff R = R₀)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1)
    (hsol : IsFormalQRiccatiSol D T R) :
    R = qRiccatiSeries D T R₀ invDisc := by
  rw [isFormalQRiccatiSol_iff_shifted] at hsol
  ext n
  rw [coeff_qRiccatiSeries]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, hconst, qRiccatiCoeff_zero]
    | succ k =>
      have hcoeff : coeff (k + 1) (R * (formalShift D R - (2 : A) • formalShift D T) + 1) = 0 := by
        rw [hsol, map_zero]
      rw [coeff_formalQRiccati_shifted_pos D T R (Nat.succ_pos k), hconst] at hcoeff
      have hmid :
          ∑ m ∈ Finset.Ico 1 (k + 1),
            ∑ l ∈ Finset.range (m + 1),
              ((l.factorial : ℚ)⁻¹ : ℚ) •
                (coeff (m - l) R * D^[l] (coeff (k + 1 - m) R - 2 * coeff (k + 1 - m) T)) =
          ∑ m ∈ Finset.Ico 1 (k + 1),
            ∑ l ∈ Finset.range (m + 1),
              ((l.factorial : ℚ)⁻¹ : ℚ) •
                (qRiccatiCoeff D T R₀ invDisc (m - l) *
                  D^[l] (qRiccatiCoeff D T R₀ invDisc (k + 1 - m) - 2 * coeff (k + 1 - m) T)) := by
        refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have := Finset.mem_Ico.mp hm
        have := Finset.mem_range.mp hl
        rw [ih (m - l) (by omega), ih (k + 1 - m) (by omega)]
      have htail :
          ∑ l ∈ Finset.Icc 1 (k + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) •
              (coeff (k + 1 - l) R * D^[l] (R₀ - 2 * constantCoeff T)) =
          ∑ l ∈ Finset.Icc 1 (k + 1),
            ((l.factorial : ℚ)⁻¹ : ℚ) •
              (qRiccatiCoeff D T R₀ invDisc (k + 1 - l) * D^[l] (R₀ - 2 * constantCoeff T)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have := Finset.mem_Icc.mp hl
        rw [ih (k + 1 - l) (by omega)]
      rw [hmid, htail] at hcoeff
      rw [qRiccatiCoeff_succ]
      linear_combination invDisc * hcoeff - coeff (k + 1) R * hdisc

omit [Algebra ℚ A] in
/-- Any root `R₀` of the classical WKB curve equation `R₀ ^ 2 - 2 * T₀ * R₀ + 1 = 0` is a unit
with explicit inverse `2 * T₀ - R₀`. -/
theorem qRiccati_leading_mul_inv {T₀ R₀ : A} (hR₀ : R₀ ^ 2 - 2 * T₀ * R₀ + 1 = 0) :
    R₀ * (2 * T₀ - R₀) = 1 := by
  linear_combination -hR₀

/-- Differentiating the classical curve equation yields `D R₀ = 2 * invDisc * R₀ * D T₀`. -/
theorem deriv_qRiccati_leading (D : Derivation ℚ A A) (T : PowerSeries A) {R₀ invDisc : A}
    (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1) :
    D R₀ = 2 * invDisc * R₀ * D (constantCoeff T) := by
  have hD := congrArg D hR₀
  have h2 : D (2 : A) = 0 := by
    rw [show (2 : A) = algebraMap ℚ A 2 by rw [map_ofNat], Derivation.map_algebraMap]
  rw [map_zero, map_add, map_sub, D.map_one_eq_zero, add_zero, sq, D.leibniz, D.leibniz,
    D.leibniz, h2] at hD
  simp only [smul_eq_mul, mul_zero, add_zero] at hD
  linear_combination invDisc * hD - D R₀ * hdisc

/-- Logarithmic derivative of the leading $q$-Riccati coefficient:
`R₀Inv * D R₀ = 2 * invDisc * D (constantCoeff T)`. -/
theorem inv_mul_deriv_qRiccati_leading (D : Derivation ℚ A A) (T : PowerSeries A)
    {R₀ invDisc R₀Inv : A} (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1) (hinv : R₀ * R₀Inv = 1) :
    R₀Inv * D R₀ = 2 * invDisc * D (constantCoeff T) := by
  rw [deriv_qRiccati_leading D T hR₀ hdisc]
  linear_combination 2 * invDisc * D (constantCoeff T) * hinv

/-- Exact first-order $q$-Riccati ratio `R₁ * R₀Inv` expressed in terms of `T₀`, `T₁`, `D T₀`, and
`invDisc = (2 * Δ)⁻¹` (where `Δ = R₀ - T₀` satisfies `Δ ^ 2 = T₀ ^ 2 - 1`):
`R₁ * R₀Inv = (2 * invDisc) * T₁ - invDisc ^ 2 * (2 * T₀ * D T₀) + invDisc * D T₀`. -/
theorem qRiccatiCoeff_one_div_zero (D : Derivation ℚ A A) (T : PowerSeries A)
    {R₀ invDisc R₀Inv : A} (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1) (hinv : R₀ * R₀Inv = 1) :
    qRiccatiCoeff D T R₀ invDisc 1 * R₀Inv =
      (2 * invDisc) * coeff 1 T -
        invDisc ^ 2 * (2 * constantCoeff T * D (constantCoeff T)) +
        invDisc * D (constantCoeff T) := by
  have h1 : qRiccatiCoeff D T R₀ invDisc 1 =
      -invDisc * (R₀ * D (R₀ - 2 * constantCoeff T) - 2 * R₀ * coeff 1 T) := by
    rw [qRiccatiCoeff_succ D T R₀ invDisc 0]; simp
  have hD2 : D (2 * constantCoeff T) = 2 * D (constantCoeff T) := by
    rw [show (2 : A) * constantCoeff T = (2 : ℚ) • constantCoeff T by
      rw [Algebra.smul_def, map_ofNat]]
    rw [D.map_smul, Algebra.smul_def, map_ofNat]
  rw [h1, map_sub, hD2, deriv_qRiccati_leading D T hR₀ hdisc]
  linear_combination
    (2 * invDisc * coeff 1 T + 2 * invDisc * D (constantCoeff T) -
      2 * invDisc ^ 2 * R₀ * D (constantCoeff T)) * hinv -
    invDisc * D (constantCoeff T) * hdisc

/-! ### 4. All-Order WKB Series $S(x; \hbar)$ and Hessenberg Determinant -/

/-- Normalized $q$-Riccati series `C R₀Inv * R`, having constant term `1` when
`constantCoeff R * R₀Inv = 1`. -/
noncomputable def normalizedRiccati (R : PowerSeries A) (R₀Inv : A) : PowerSeries A :=
  C R₀Inv * R

omit [Algebra ℚ A] in
/-- Definitional equation for `normalizedRiccati`. -/
theorem normalizedRiccati_def (R : PowerSeries A) (R₀Inv : A) :
    normalizedRiccati R R₀Inv = C R₀Inv * R := by rfl

omit [Algebra ℚ A] in
/-- Coefficient evaluation of `normalizedRiccati`. -/
@[simp]
theorem coeff_normalizedRiccati (R : PowerSeries A) (R₀Inv : A) (n : ℕ) :
    coeff n (normalizedRiccati R R₀Inv) = R₀Inv * coeff n R := by
  rw [normalizedRiccati_def, coeff_C_mul]

omit [Algebra ℚ A] in
/-- The normalized $q$-Riccati series has unit constant term whenever
`constantCoeff R * R₀Inv = 1`. -/
theorem constantCoeff_normalizedRiccati (R : PowerSeries A) {R₀Inv : A}
    (hinv : constantCoeff R * R₀Inv = 1) :
    constantCoeff (normalizedRiccati R R₀Inv) = 1 := by
  rw [normalizedRiccati_def, map_mul, constantCoeff_C, mul_comm, hinv]

/-- The `n`-th formal power series coefficient `D_n` of `log (R / R₀)`. -/
noncomputable def logRiccatiCoeff (R : PowerSeries A) (R₀Inv : A) (n : ℕ) : A :=
  coeff n (logOf (normalizedRiccati R R₀Inv))

/-- Definitional equation for `logRiccatiCoeff`. -/
theorem logRiccatiCoeff_def (R : PowerSeries A) (R₀Inv : A) :
    logRiccatiCoeff R R₀Inv = fun n ↦ coeff n (logOf (normalizedRiccati R R₀Inv)) := by rfl

/-- Evaluation of `logRiccatiCoeff`. -/
@[simp]
theorem logRiccatiCoeff_apply (R : PowerSeries A) (R₀Inv : A) (n : ℕ) :
    logRiccatiCoeff R R₀Inv n = coeff n (logOf (normalizedRiccati R R₀Inv)) := by rfl

/-- The degree-`0` coefficient of `log (R / R₀)` vanishes when `constantCoeff R * R₀Inv = 1`. -/
theorem logRiccatiCoeff_zero (R : PowerSeries A) {R₀Inv : A}
    (hinv : constantCoeff R * R₀Inv = 1) : logRiccatiCoeff R R₀Inv 0 = 0 := by
  rw [logRiccatiCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_logOf (constantCoeff_normalizedRiccati R hinv)

/-- The degree-`1` coefficient of `log (R / R₀)` equals `R₀Inv * coeff 1 R`. -/
theorem logRiccatiCoeff_one (R : PowerSeries A) {R₀Inv : A}
    (hinv : constantCoeff R * R₀Inv = 1) : logRiccatiCoeff R R₀Inv 1 = R₀Inv * coeff 1 R := by
  rw [logRiccatiCoeff_apply, coeff_one_logOf _ (constantCoeff_normalizedRiccati R hinv),
    coeff_normalizedRiccati]

/-- Hessenberg determinant formula for `logRiccatiCoeff`: for every `n ≥ 1`, the `n`-th coefficient
of `log (R / R₀)` equals `((-1) ^ (n - 1) / n) * det (logHessenbergMatrix (C R₀Inv * R) n)`. -/
theorem logRiccatiCoeff_eq_det (R : PowerSeries A) {R₀Inv : A}
    (hinv : constantCoeff R * R₀Inv = 1) {n : ℕ} (hn : 1 ≤ n) :
    logRiccatiCoeff R R₀Inv n =
      algebraMap ℚ A ((-1 : ℚ) ^ (n - 1) / n) *
        (logHessenbergMatrix (normalizedRiccati R R₀Inv) n).det := by
  rw [logRiccatiCoeff_apply]
  exact coeff_logOf_eq_det _ (constantCoeff_normalizedRiccati R hinv) hn

/-- Recursive coefficients of the all-order WKB series $\hbar S(x; \hbar) = \sum_{n=0}^\infty
S_{n-1} \hbar^n$, where index `0` represents `S_{-1} = logR₀` and index `n ≥ 1` represents
`S_{n-1} = Dn n - ∑_{k=1}^n ((k + 1)!)⁻¹ D^k (S_{n - k - 1})`. -/
noncomputable def wkbS (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) : ℕ → A
  | 0 => logR₀
  | n + 1 =>
    Dn (n + 1) -
      (Finset.Icc 1 (n + 1)).attach.sum fun k ↦
        have _ := Finset.mem_Icc.mp k.2
        (((k.1 + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k.1] (wkbS D logR₀ Dn (n + 1 - k.1))
termination_by n => n
decreasing_by simp_wf; omega

/-- Leading-order (`n = 0`, representing `S_{-1}`) coefficient of `wkbS`. -/
@[simp]
theorem wkbS_zero (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    wkbS D logR₀ Dn 0 = logR₀ := by rw [wkbS]

/-- Recursive formula for `wkbS` at positive index `n + 1` (representing `S_n`). -/
theorem wkbS_succ (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) (n : ℕ) :
    wkbS D logR₀ Dn (n + 1) =
      Dn (n + 1) -
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (n + 1 - k)) := by
  conv_lhs => rw [wkbS]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (n + 1 - k))

/-- The formal WKB power series $\hbar S(x; \hbar) = \sum_{n=0}^\infty S_{n-1} \hbar^n$. -/
noncomputable def wkbSeries (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) : PowerSeries A :=
  mk (wkbS D logR₀ Dn)

/-- Definitional equation for `wkbSeries`. -/
theorem wkbSeries_def (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    wkbSeries D logR₀ Dn = mk (wkbS D logR₀ Dn) := by rfl

/-- Coefficient evaluation of `wkbSeries`. -/
@[simp]
theorem coeff_wkbSeries (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) (n : ℕ) :
    coeff n (wkbSeries D logR₀ Dn) = wkbS D logR₀ Dn n := by rw [wkbSeries_def, coeff_mk]

/-- Constant term of `wkbSeries` (representing `S_{-1} = logR₀`). -/
@[simp]
theorem constantCoeff_wkbSeries (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    constantCoeff (wkbSeries D logR₀ Dn) = logR₀ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wkbSeries, wkbS_zero]

/-- The $\phi_1(\hbar D) = \frac{e^{\hbar D} - 1}{\hbar D}$ shift-averaging operator on
`PowerSeries A`, mapping $F$ to $\sum_{k=0}^\infty \frac{\hbar^k}{(k+1)!} D^k F$. -/
noncomputable def formalLogShiftOp (D : Derivation ℚ A A) (F : PowerSeries A) : PowerSeries A :=
  mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (coeff (n - k) F)

/-- Definitional equation for `formalLogShiftOp`. -/
theorem formalLogShiftOp_def (D : Derivation ℚ A A) (F : PowerSeries A) :
    formalLogShiftOp D F =
      mk fun n ↦
        ∑ k ∈ Finset.range (n + 1), (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (coeff (n - k) F) := by
  rfl

/-- Coefficient formula for `formalLogShiftOp`. -/
@[simp]
theorem coeff_formalLogShiftOp (D : Derivation ℚ A A) (F : PowerSeries A) (n : ℕ) :
    coeff n (formalLogShiftOp D F) =
      ∑ k ∈ Finset.range (n + 1), (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (coeff (n - k) F) := by
  rw [formalLogShiftOp_def, coeff_mk]

/-- `formalLogShiftOp` preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_formalLogShiftOp (D : Derivation ℚ A A) (F : PowerSeries A) :
    constantCoeff (formalLogShiftOp D F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalLogShiftOp]
  simp [coeff_zero_eq_constantCoeff_apply]

private lemma formalLogShiftOp_eq_evalSeriesEndo (D : Derivation ℚ A A) (F : A⟦X⟧) :
    formalLogShiftOp D F =
      evalSeriesEndo (phiOneSeries ℚ) (restrictDerivationLinear (shiftDeriv D)) F := by
  ext n
  rw [coeff_formalLogShiftOp, ← moduleCoeff_eq_coeff (R := ℚ), moduleCoeff_evalSeriesEndo]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [moduleCoeff_eq_coeff, coeff_pow_restrictDerivationLinear_shiftDeriv, coeff_phiOneSeries]
  simp [hkn]

/-- Formal integration identity $\hbar D(\phi_1(\hbar D)(F)) = (\sigma_\hbar - 1)(F)$, connecting
the $q$-shift difference of a primitive to `formalLogShiftOp`. -/
theorem shiftDeriv_formalLogShiftOp (D : Derivation ℚ A A) (F : PowerSeries A) :
    X * liftLinear D.toLinearMap (formalLogShiftOp D F) = formalShift D F - F := by
  let T := restrictDerivationLinear (shiftDeriv D)
  have hT : IsOrderIncreasing ℚ T := isOrderIncreasing_shiftDeriv D
  have h1 : X * liftLinear D.toLinearMap (formalLogShiftOp D F) =
      evalSeriesEndo (X : ℚ⟦X⟧) T (formalLogShiftOp D F) := by
    rw [evalSeriesEndo_X hT]; rfl
  rw [h1, formalLogShiftOp_eq_evalSeriesEndo, ← LinearMap.comp_apply, ← evalSeriesEndo_mul hT,
    X_mul_phiOneSeries, sub_eq_add_neg, evalSeriesEndo_add,
    show (-1 : ℚ⟦X⟧) = (-1 : ℚ) • (1 : ℚ⟦X⟧) by simp, evalSeriesEndo_smul, evalSeriesEndo_one]
  change evalSeriesEndo (exp ℚ) T F + (-1 : ℚ) • F = formalShift D F - F
  rw [neg_one_smul, ← sub_eq_add_neg, formalShift_eq_expDerivationAlgEquiv]
  rfl

/-- `wkbSeries D logR₀ Dn` solves `formalLogShiftOp D F = logR₀ + ∑_{n ≥ 1} Dn n ħ^n`. -/
theorem formalLogShiftOp_wkbSeries (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    formalLogShiftOp D (wkbSeries D logR₀ Dn) = mk (fun n ↦ if n = 0 then logR₀ else Dn n) := by
  ext n
  rw [coeff_formalLogShiftOp, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), Ico_one_succ]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Function.iterate_zero, id_eq, Nat.sub_zero, coeff_wkbSeries]
    rw [wkbS_succ]
    ring

/-- Application of `formalLogShiftOp_wkbSeries` to the formal logarithm of a normalized $q$-Riccati
series: `logOf (C R₀Inv * R) + C logR₀ = formalLogShiftOp D (wkbSeries D logR₀ ...)`. -/
theorem formalLogShiftOp_wkbSeries_logOf (D : Derivation ℚ A A) (R : PowerSeries A)
    {R₀Inv : A} (hinv : constantCoeff R * R₀Inv = 1) (logR₀ : A) :
    logOf (normalizedRiccati R R₀Inv) + C logR₀ =
      formalLogShiftOp D (wkbSeries D logR₀ (logRiccatiCoeff R R₀Inv)) := by
  rw [formalLogShiftOp_wkbSeries]
  ext n
  rw [map_add, coeff_C, coeff_mk]
  cases n with
  | zero =>
    have h0 : coeff 0 (logOf (normalizedRiccati R R₀Inv)) = 0 := logRiccatiCoeff_zero R hinv
    simp [h0]
  | succ m => simp [logRiccatiCoeff_apply]

/-- Uniqueness of the formal WKB series solving `formalLogShiftOp D F = G`. -/
theorem formalLogShiftOp_unique (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A)
    (F : PowerSeries A)
    (hF : formalLogShiftOp D F = mk (fun n ↦ if n = 0 then logR₀ else Dn n)) :
    F = wkbSeries D logR₀ Dn := by
  ext n
  rw [coeff_wkbSeries]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrArg (coeff n) hF
    rw [coeff_formalLogShiftOp, coeff_mk] at hn
    cases n with
    | zero => simpa using hn
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), Ico_one_succ] at hn
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        Function.iterate_zero, id_eq, Nat.sub_zero] at hn
      have hsum :
          ∑ k ∈ Finset.Icc 1 (m + 1),
              (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (coeff (m + 1 - k) F) =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (((k + 1).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (m + 1 - k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Finset.mem_Icc.mp hk
        rw [ih (m + 1 - k) (by omega)]
      rw [hsum] at hn
      rw [wkbS_succ]
      exact eq_sub_of_add_eq hn

/-- Explicit subleading WKB coefficient `S₀ = wkbS ... 1`: when `D logR₀ = R₀Inv * D R₀`, the
logarithmic-derivative contribution cancels and leaves
`S₀ = (2 * invDisc) * T₁ - invDisc ^ 2 * (2 * T₀ * D T₀)`. -/
theorem wkbS_one_qRiccati (D : Derivation ℚ A A) (T : PowerSeries A)
    {R₀ invDisc R₀Inv logR₀ : A}
    (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1)
    (hinv : R₀ * R₀Inv = 1) (hlog : D logR₀ = R₀Inv * D R₀) :
    wkbS D logR₀ (logRiccatiCoeff (qRiccatiSeries D T R₀ invDisc) R₀Inv) 1 =
      (2 * invDisc) * coeff 1 T - invDisc ^ 2 * (2 * constantCoeff T * D (constantCoeff T)) := by
  have hconst : constantCoeff (qRiccatiSeries D T R₀ invDisc) * R₀Inv = 1 := by
    rwa [constantCoeff_qRiccatiSeries]
  rw [wkbS_succ D logR₀ _ 0, logRiccatiCoeff_one _ hconst, coeff_qRiccatiSeries, mul_comm R₀Inv,
    qRiccatiCoeff_one_div_zero D T hR₀ hdisc hinv]
  have hIcc : Finset.Icc 1 (0 + 1) = {1} := Finset.Icc_self 1
  rw [hIcc, Finset.sum_singleton, Function.iterate_one, Nat.sub_self, wkbS_zero, hlog,
    inv_mul_deriv_qRiccati_leading D T hR₀ hdisc hinv, Algebra.smul_def]
  have hhalf : algebraMap ℚ A (((1 + 1).factorial : ℚ)⁻¹) * (2 : A) = 1 := by
    rw [show (2 : A) = algebraMap ℚ A 2 by rw [map_ofNat], ← map_mul]
    norm_num
  linear_combination -(invDisc * D (constantCoeff T)) * hhalf

/-- Repaired leading-order WKB prefactor identity (`\eqref{eq:psi-leading-order}`): for any inverse
fourth-root discriminant `P` satisfying `4 * ((constantCoeff T) ^ 2 - 1) * D P +
(2 * constantCoeff T * D (constantCoeff T)) * P = 0` with inverse `P * PInv = 1`, the `O(ħ^0)` WKB
integrand `S₀ = wkbS ... 1` equals `PInv * D P + (2 * invDisc) * coeff 1 T` (with zero extra
`R₀Inv * D R₀` term from `T₀ ∓ √(T₀² - 1)` and with positive sign `+(2 * invDisc)` on `T₁`). -/
theorem wkb_leading_order_prefactor_deriv (D : Derivation ℚ A A) (T : PowerSeries A)
    {R₀ invDisc R₀Inv logR₀ P PInv : A}
    (hR₀ : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0)
    (hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1)
    (hinv : R₀ * R₀Inv = 1) (hlog : D logR₀ = R₀Inv * D R₀)
    (hP : 4 * (constantCoeff T ^ 2 - 1) * D P +
      (2 * constantCoeff T * D (constantCoeff T)) * P = 0)
    (hPinv : P * PInv = 1) :
    wkbS D logR₀ (logRiccatiCoeff (qRiccatiSeries D T R₀ invDisc) R₀Inv) 1 =
      PInv * D P + (2 * invDisc) * coeff 1 T := by
  rw [wkbS_one_qRiccati D T hR₀ hdisc hinv hlog]
  have hdisc_sq : 4 * (constantCoeff T ^ 2 - 1) * invDisc ^ 2 = 1 := by
    linear_combination -4 * invDisc ^ 2 * hR₀ +
      (2 * (R₀ - constantCoeff T) * invDisc + 1) * hdisc
  linear_combination -invDisc ^ 2 * PInv * hP + PInv * D P * hdisc_sq +
    invDisc ^ 2 * (2 * constantCoeff T * D (constantCoeff T)) * hPinv

/-! ### 5. Single-Valuedness, WKB Factorization, and Logarithmic-Shift Periodicity -/

/-- The total-derivative correction series
$\chi(x; \hbar) = \sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{1}{(k+2)!} D^k(S_{n-k-1})\right)
\hbar^n$ linking $\log \mathcal{R}$ and $\hbar S$ via $\log \mathcal{R} = \hbar S + \hbar D\chi$. -/
noncomputable def wkbChi (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) : PowerSeries A :=
  mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (((k + 2).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (n - k))

/-- Definitional equation for `wkbChi`. -/
theorem wkbChi_def (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    wkbChi D logR₀ Dn =
      mk fun n ↦
        ∑ k ∈ Finset.range (n + 1),
          (((k + 2).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (n - k)) := by rfl

/-- Coefficient formula for `wkbChi`. -/
@[simp]
theorem coeff_wkbChi (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) (n : ℕ) :
    coeff n (wkbChi D logR₀ Dn) =
      ∑ k ∈ Finset.range (n + 1),
        (((k + 2).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (n - k)) := by
  rw [wkbChi_def, coeff_mk]

/-- Constant term of `wkbChi`: `constantCoeff (wkbChi D logR₀ Dn) = (2 : ℚ)⁻¹ • logR₀`. -/
@[simp]
theorem constantCoeff_wkbChi (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    constantCoeff (wkbChi D logR₀ Dn) = (2 : ℚ)⁻¹ • logR₀ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wkbChi]; norm_num

/-- Exact total-derivative decomposition:
$\log \mathcal{R} = \hbar S + \hbar D(\chi)$ as formal power series in `PowerSeries A`. -/
theorem logR_eq_hbarS_add_deriv_chi (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A) :
    mk (fun n ↦ if n = 0 then logR₀ else Dn n) =
      wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap (wkbChi D logR₀ Dn) := by
  ext n
  rw [coeff_mk, map_add, coeff_wkbSeries]
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), coeff_succ_X_mul,
      coeff_liftLinear, coeff_wkbChi, Derivation.coeFn_coe, map_sum, wkbS_succ]
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
            D ((((k + 2).factorial : ℚ)⁻¹ : ℚ) • D^[k] (wkbS D logR₀ Dn (m - k))) =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            (((j + 1).factorial : ℚ)⁻¹ : ℚ) • D^[j] (wkbS D logR₀ Dn (m + 1 - j)) := by
      refine Finset.sum_nbij' (· + 1) (· - 1)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
        (fun k _ ↦ by omega)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun k _ ↦ ?_)
      rw [D.map_smul, ← Function.iterate_succ_apply' D k, Nat.succ_sub_succ_eq_sub]
    rw [hsum]
    ring

/-- Decomposition of `logOf (C R₀Inv * R) + C logR₀` as `wkbSeries + X * D(wkbChi)`. -/
theorem logOf_add_C_eq_hbarS_add_deriv_chi (D : Derivation ℚ A A) (R : PowerSeries A)
    {R₀Inv : A} (hinv : constantCoeff R * R₀Inv = 1) (logR₀ : A) :
    logOf (normalizedRiccati R R₀Inv) + C logR₀ =
      wkbSeries D logR₀ (logRiccatiCoeff R R₀Inv) +
        X * liftLinear D.toLinearMap (wkbChi D logR₀ (logRiccatiCoeff R R₀Inv)) := by
  rw [formalLogShiftOp_wkbSeries_logOf D R hinv logR₀, formalLogShiftOp_wkbSeries,
    logR_eq_hbarS_add_deriv_chi]

private lemma iterate_deriv_add (D : Derivation ℚ A A) (k : ℕ) (a b : A) :
    D^[k] (a + b) = D^[k] a + D^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

private lemma iterate_deriv_eq_zero_of_apply_eq_zero (D : Derivation ℚ A A) {c : A}
    (hc : D c = 0) {k : ℕ} (hk : 1 ≤ k) : D^[k] c = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply, hc]
    clear hc hk
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Shifting `logR₀` by an additive constant `c` shifts `wkbS ... 0` (`S_{-1}`) by `c`. -/
theorem wkbS_shift_const_zero (D : Derivation ℚ A A) (logR₀ c : A) (Dn : ℕ → A) :
    wkbS D (logR₀ + c) Dn 0 = wkbS D logR₀ Dn 0 + c := by simp

/-- Every higher-order WKB coefficient `S_{n-1}` (`n ≥ 1`) is strictly invariant under shifting
`logR₀` by any constant `c` (`D c = 0`, such as $2\pi i (m - n)$). -/
theorem wkbS_shift_const (D : Derivation ℚ A A) (logR₀ : A) {c : A} (hc : D c = 0)
    (Dn : ℕ → A) {n : ℕ} (hn : 1 ≤ n) :
    wkbS D (logR₀ + c) Dn n = wkbS D logR₀ Dn n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [wkbS_succ, wkbS_succ]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      by_cases hkeq : k = m + 1
      · subst hkeq
        rw [Nat.sub_self, wkbS_zero, wkbS_zero, iterate_deriv_add,
          iterate_deriv_eq_zero_of_apply_eq_zero D hc hk1, add_zero]
      · rw [ih (m + 1 - k) (by omega) (by omega)]

/-- Shifting `logR₀` by a constant `c` (`D c = 0`) adds `C c` to `wkbSeries`. -/
theorem wkbSeries_shift_const (D : Derivation ℚ A A) (logR₀ : A) {c : A} (hc : D c = 0)
    (Dn : ℕ → A) : wkbSeries D (logR₀ + c) Dn = wkbSeries D logR₀ Dn + C c := by
  ext n
  rw [map_add, coeff_wkbSeries, coeff_wkbSeries, coeff_C]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), add_zero]
    exact wkbS_shift_const D logR₀ hc Dn (Nat.succ_pos m)

/-- Shifting `logR₀` by `c` shifts the degree-`0` coefficient of `wkbChi` by `(1/2) • c`. -/
theorem coeff_zero_wkbChi_shift_const (D : Derivation ℚ A A) (logR₀ c : A) (Dn : ℕ → A) :
    coeff 0 (wkbChi D (logR₀ + c) Dn) = coeff 0 (wkbChi D logR₀ Dn) + (2 : ℚ)⁻¹ • c := by
  simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_wkbChi, smul_add]

/-- Every positive-degree coefficient `coeff n (wkbChi ...)` (`n ≥ 1`) is strictly invariant under
shifting `logR₀` by any constant `c` (`D c = 0`). -/
theorem wkbChi_shift_const (D : Derivation ℚ A A) (logR₀ : A) {c : A} (hc : D c = 0)
    (Dn : ℕ → A) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (wkbChi D (logR₀ + c) Dn) = coeff n (wkbChi D logR₀ Dn) := by
  rw [coeff_wkbChi, coeff_wkbChi]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkeq : k = n
  · subst hkeq
    rw [Nat.sub_self, wkbS_zero, wkbS_zero, iterate_deriv_add,
      iterate_deriv_eq_zero_of_apply_eq_zero D hc hn, add_zero]
  · rw [wkbS_shift_const D logR₀ hc Dn (by omega)]

/-- As a formal power series, shifting `logR₀` by a constant `c` (`D c = 0`) adds the constant
series `C ((2 : ℚ)⁻¹ • c)` to `wkbChi`. -/
theorem wkbChi_shift_const_series (D : Derivation ℚ A A) (logR₀ : A) {c : A} (hc : D c = 0)
    (Dn : ℕ → A) : wkbChi D (logR₀ + c) Dn = wkbChi D logR₀ Dn + C ((2 : ℚ)⁻¹ • c) := by
  ext n
  rw [map_add, coeff_C]
  cases n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact coeff_zero_wkbChi_shift_const D logR₀ c Dn
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), add_zero]
    exact wkbChi_shift_const D logR₀ hc Dn (Nat.succ_pos m)

/-- Differential form of the WKB primitive identity: if `W_S` and `W_logR` are formal primitives of
`wkbSeries` and `logR` under `D`, then `W_logR - W_S - X * wkbChi` has zero `D`-derivative. -/
theorem wkb_primitive_deriv_eq (D : Derivation ℚ A A) (logR₀ : A) (Dn : ℕ → A)
    {W_S W_logR : PowerSeries A}
    (hW_S : liftLinear D.toLinearMap W_S = wkbSeries D logR₀ Dn)
    (hW_logR : liftLinear D.toLinearMap W_logR = mk (fun n ↦ if n = 0 then logR₀ else Dn n)) :
    liftLinear D.toLinearMap (W_logR - W_S - X * wkbChi D logR₀ Dn) = 0 := by
  have hX : liftLinear D.toLinearMap (X * wkbChi D logR₀ Dn) =
      X * liftLinear D.toLinearMap (wkbChi D logR₀ Dn) := by
    ext n
    cases n with
    | zero => simp [coeff_liftLinear, coeff_zero_X_mul]
    | succ m => simp [coeff_liftLinear, coeff_succ_X_mul]
  rw [map_sub, map_sub, hW_logR, hW_S, hX, logR_eq_hbarS_add_deriv_chi]
  abel

/-- Basepoint-normalized primitive identity: over a coefficient ring `K` with a basepoint
evaluation `ev₀ : A →+* K` characterizing constants (`D a = 0 → a = algebraMap K A (ev₀ a)`),
primitives `W_S` and `W_logR` vanishing at `ev₀` satisfy
`W_logR - W_S = X * (wkbChi - map (algebraMap K A ∘ ev₀) wkbChi)`. -/
theorem wkb_primitive_sub_eq {K : Type*} [CommRing K] [Algebra K A]
    (D : Derivation ℚ A A) (ev₀ : A →+* K)
    (hconst : ∀ a : A, D a = 0 → a = algebraMap K A (ev₀ a))
    (logR₀ : A) (Dn : ℕ → A) {W_S W_logR : PowerSeries A}
    (hW_S : liftLinear D.toLinearMap W_S = wkbSeries D logR₀ Dn)
    (hW_logR : liftLinear D.toLinearMap W_logR = mk (fun n ↦ if n = 0 then logR₀ else Dn n))
    (hW_S0 : map ev₀ W_S = 0) (hW_logR0 : map ev₀ W_logR = 0) :
    W_logR - W_S =
      X * (wkbChi D logR₀ Dn - map ((algebraMap K A).comp ev₀) (wkbChi D logR₀ Dn)) := by
  have hker := wkb_primitive_deriv_eq D logR₀ Dn hW_S hW_logR
  ext n
  have hDn : D (coeff n (W_logR - W_S - X * wkbChi D logR₀ Dn)) = 0 := by
    simpa [coeff_liftLinear] using congrArg (coeff n) hker
  have hval := hconst _ hDn
  have h1 : ev₀ (coeff n W_logR) = 0 := by simpa [coeff_map] using congrArg (coeff n) hW_logR0
  have h2 : ev₀ (coeff n W_S) = 0 := by simpa [coeff_map] using congrArg (coeff n) hW_S0
  have hev :
      ev₀ (coeff n (W_logR - W_S - X * wkbChi D logR₀ Dn)) =
        -coeff n (X * map ev₀ (wkbChi D logR₀ Dn)) := by
    rw [map_sub, map_sub, map_sub, map_sub, h1, h2, sub_self, zero_sub, ← coeff_map, map_mul,
      map_X]
  rw [hev, map_neg] at hval
  have hmap :
      algebraMap K A (coeff n (X * map ev₀ (wkbChi D logR₀ Dn))) =
        coeff n (X * map ((algebraMap K A).comp ev₀) (wkbChi D logR₀ Dn)) := by
    have hcomp : map (algebraMap K A) (map ev₀ (wkbChi D logR₀ Dn)) =
        map ((algebraMap K A).comp ev₀) (wkbChi D logR₀ Dn) := by
      ext k
      simp [coeff_map]
    rw [← coeff_map, map_mul, map_X, hcomp]
  rw [hmap] at hval
  rw [mul_sub, map_sub, map_sub]
  simp only [map_sub] at hval
  linear_combination hval

/-- Basepoint-normalized `wkbChi` is strictly invariant at every order (including `n = 0`) under
shifting `logR₀` by any constant `c` (`D c = 0`). -/
theorem wkbChi_sub_basepoint_shift_const {K : Type*} [CommRing K] [Algebra K A]
    (D : Derivation ℚ A A) (ev₀ : A →+* K)
    (hconst : ∀ a : A, D a = 0 → a = algebraMap K A (ev₀ a))
    (logR₀ : A) {c : A} (hc : D c = 0) (Dn : ℕ → A) :
    wkbChi D (logR₀ + c) Dn - map ((algebraMap K A).comp ev₀) (wkbChi D (logR₀ + c) Dn) =
      wkbChi D logR₀ Dn - map ((algebraMap K A).comp ev₀) (wkbChi D logR₀ Dn) := by
  rw [wkbChi_shift_const_series D logR₀ hc Dn, map_add, map_C]
  have hDc2 : D ((2 : ℚ)⁻¹ • c) = 0 := by rw [D.map_smul, hc, smul_zero]
  rw [RingHom.comp_apply, ← hconst _ hDc2]
  abel

private lemma subst_exp_add {f g : PowerSeries A} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp A).subst (f + g) = (exp A).subst f * (exp A).subst g := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have h1 : constantCoeff ((exp A).subst (f + g)) = 1 := constantCoeff_subst_exp hfg
  have h2 : constantCoeff ((exp A).subst f * (exp A).subst g) = 1 := by
    rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hg, mul_one]
  rw [← logOf_inj h1 h2, logOf_subst_exp hfg,
    logOf_mul (constantCoeff_subst_exp hf) (constantCoeff_subst_exp hg),
    logOf_subst_exp hf, logOf_subst_exp hg]

/-- Formal exponential factorization of the WKB primitive relation `W_logR - W_S = X * χ_rel`:
the leading (`O(ħ^0)`) primitives coincide, the regular (`O(ħ^1)` and higher) shifted series satisfy
`W_S_reg = -χ_rel + W_logR_reg`, and the zero-constant-term formal exponentials factor as
`exp(W_S - C W_S₀) = exp(-(X * χ_rel)) * exp(W_logR - C W_logR₀)` and
`exp(W_S_reg - C W_S_reg₀) = exp(-(χ_rel - C χ_rel₀)) * exp(W_logR_reg - C W_logR_reg₀)`. -/
theorem wkb_formal_exp_factorization {W_S W_logR χ_rel : PowerSeries A}
    (hrel : W_logR - W_S = X * χ_rel) :
    constantCoeff W_logR = constantCoeff W_S ∧
      (exp A).subst (W_S - C (constantCoeff W_S)) =
        (exp A).subst (-(X * χ_rel)) * (exp A).subst (W_logR - C (constantCoeff W_logR)) ∧
      let W_S_reg : PowerSeries A := mk fun n ↦ coeff (n + 1) W_S
      let W_logR_reg : PowerSeries A := mk fun n ↦ coeff (n + 1) W_logR
      W_S_reg = -χ_rel + W_logR_reg ∧
        (exp A).subst (W_S_reg - C (constantCoeff W_S_reg)) =
          (exp A).subst (-(χ_rel - C (constantCoeff χ_rel))) *
            (exp A).subst (W_logR_reg - C (constantCoeff W_logR_reg)) := by
  have hconst : constantCoeff W_logR = constantCoeff W_S := by
    have h0 := congrArg constantCoeff hrel
    simp only [map_sub, map_mul, constantCoeff_X, zero_mul] at h0
    exact sub_eq_zero.mp h0
  have hexp1 :
      (exp A).subst (W_S - C (constantCoeff W_S)) =
        (exp A).subst (-(X * χ_rel)) * (exp A).subst (W_logR - C (constantCoeff W_logR)) := by
    have hsum :
        W_S - C (constantCoeff W_S) = -(X * χ_rel) + (W_logR - C (constantCoeff W_logR)) := by
      rw [hconst]; linear_combination -hrel
    rw [hsum]
    exact subst_exp_add (by simp) (by simp)
  dsimp only
  set fS : PowerSeries A := mk fun n ↦ coeff (n + 1) W_S
  set fR : PowerSeries A := mk fun n ↦ coeff (n + 1) W_logR
  have hreg : fS = -χ_rel + fR := by
    ext n
    have h := congrArg (coeff (n + 1)) hrel
    rw [map_sub, coeff_succ_X_mul] at h
    simp only [fS, fR, map_add, map_neg, coeff_mk]
    linear_combination -h
  have hexp2 :
      (exp A).subst (fS - C (constantCoeff fS)) =
        (exp A).subst (-(χ_rel - C (constantCoeff χ_rel))) *
          (exp A).subst (fR - C (constantCoeff fR)) := by
    have hc : constantCoeff fS = -constantCoeff χ_rel + constantCoeff fR := by
      simpa using congrArg constantCoeff hreg
    have hsum : fS - C (constantCoeff fS) =
        -(χ_rel - C (constantCoeff χ_rel)) + (fR - C (constantCoeff fR)) := by
      rw [hc, hreg, map_add, map_neg]; ring
    rw [hsum]
    exact subst_exp_add (by simp) (by simp)
  exact ⟨hconst, hexp1, hreg, hexp2⟩

end FormalShift

/-! ### 6. Analytic WKB Wavefunctions and Logarithmic-Index $q$-Periodicity -/

/-- Analytic WKB wavefunction on the logarithmic universal cover (`x = e^u`, `x₀ = e^{u₀}`) with
logarithmic branch index `n : ℤ`, defined by
$\psi_n(u) = e^{-(\chi(u) - \chi(u_0))} \exp\!\left(\frac{1}{\hbar}(W_{\log\mathcal{R}}(u) +
2\pi i n (u - u_0))\right)$. -/
noncomputable def wkbWavefunctionOnCover (ħ u₀ : ℂ) (χ W_logR : ℂ → ℂ) (n : ℤ) (u : ℂ) : ℂ :=
  Complex.exp (-(χ u - χ u₀)) *
    Complex.exp ((W_logR u + 2 * Real.pi * Complex.I * (n : ℂ) * (u - u₀)) / ħ)

/-- Definitional equation for `wkbWavefunctionOnCover`. -/
theorem wkbWavefunctionOnCover_def (ħ u₀ : ℂ) (χ W_logR : ℂ → ℂ) (n : ℤ) :
    wkbWavefunctionOnCover ħ u₀ χ W_logR n = fun u ↦
      Complex.exp (-(χ u - χ u₀)) *
        Complex.exp ((W_logR u + 2 * Real.pi * Complex.I * (n : ℂ) * (u - u₀)) / ħ) := by rfl

/-- Pointwise evaluation of `wkbWavefunctionOnCover`. -/
@[simp]
theorem wkbWavefunctionOnCover_apply (ħ u₀ : ℂ) (χ W_logR : ℂ → ℂ) (n : ℤ) (u : ℂ) :
    wkbWavefunctionOnCover ħ u₀ χ W_logR n u =
      Complex.exp (-(χ u - χ u₀)) *
        Complex.exp ((W_logR u + 2 * Real.pi * Complex.I * (n : ℂ) * (u - u₀)) / ħ) := by rfl

/-- Analytic WKB wavefunction representation: if `W_logR u - W_S u = ħ * (χ u - χ u₀)` and `ħ ≠ 0`,
then the WKB exponential `exp ((W_S u + 2πi n (u - u₀)) / ħ)` equals
`wkbWavefunctionOnCover ħ u₀ χ W_logR n u`. -/
theorem theorem_wkb_solution_analytic {ħ u₀ u : ℂ} (hħ : ħ ≠ 0) {χ W_S W_logR : ℂ → ℂ}
    (hrel : W_logR u - W_S u = ħ * (χ u - χ u₀)) (n : ℤ) :
    Complex.exp ((W_S u + 2 * Real.pi * Complex.I * (n : ℂ) * (u - u₀)) / ħ) =
      wkbWavefunctionOnCover ħ u₀ χ W_logR n u := by
  rw [wkbWavefunctionOnCover_apply, ← Complex.exp_add]
  congr 1
  field_simp [hħ]
  linear_combination -hrel

/-- Logarithmic-index shift identity: changing the logarithmic branch index from `n` to `m`
multiplies the WKB wavefunction on the universal cover by `(logShiftXi ħ u₀ u) ^ (m - n)`. -/
theorem corollary_log_index_q_periodicity {ħ : ℂ} (hħ : ħ ≠ 0) (u₀ : ℂ) (χ W_logR : ℂ → ℂ)
    (m n : ℤ) (u : ℂ) :
    wkbWavefunctionOnCover ħ u₀ χ W_logR m u =
      wkbWavefunctionOnCover ħ u₀ χ W_logR n u * (logShiftXi ħ u₀ u) ^ (m - n) := by
  simp only [wkbWavefunctionOnCover_apply, logShiftXi_apply, ← Complex.exp_int_mul, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hħ]
  ring

/-- WKB wavefunctions labeled by distinct logarithmic branch indices `m, n : ℤ` differ by a
nowhere-vanishing `ħ`-periodic function on the universal cover and are therefore linearly dependent
over the ring of $q$-periodic functions. -/
theorem corollary_log_index_linear_dep {ħ : ℂ} (hħ : ħ ≠ 0) (u₀ : ℂ) (χ W_logR : ℂ → ℂ)
    (m n : ℤ) :
    ∃ θ : ℂ → ℂ, IsQPeriodicOnCover ħ θ ∧ (∀ u : ℂ, θ u ≠ 0) ∧
      ∀ u : ℂ,
        wkbWavefunctionOnCover ħ u₀ χ W_logR m u =
          θ u * wkbWavefunctionOnCover ħ u₀ χ W_logR n u := by
  refine ⟨fun u ↦ (logShiftXi ħ u₀ u) ^ (m - n),
    isQPeriodicOnCover_logShiftXi_zpow hħ u₀ (m - n),
    fun u ↦ zpow_ne_zero (m - n) (logShiftXi_ne_zero ħ u₀ u),
    fun u ↦ by rw [mul_comm, corollary_log_index_q_periodicity hħ u₀ χ W_logR m n u]⟩

/-! ### 7. Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness on the non-constant differential $\mathbb{Q}$-algebra
`(ℚ⟦X⟧, x ∂_x)` with non-constant potential `T₀ = (1/2) * (R₀ + R₀⁻¹)` (`R₀ = 2 + x`, `T₀ ≠ ±1`,
`D T₀ ≠ 0`) and `T = T₀ + ħ`: verifies the formal $q$-Riccati solution, Hessenberg determinant
formula for all `n ≥ 1`, $\phi_1(\hbar D)$ WKB inversion, and explicit non-vanishing `R₁ * R₀⁻¹`. -/
theorem qRiccatiWKB_nonconstant_witness :
    let D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative
    let R₀ : ℚ⟦X⟧ := 2 + X
    let R₀Inv : ℚ⟦X⟧ := invOfUnit R₀ (Units.mk0 (2 : ℚ) (by norm_num))
    let T₀ : ℚ⟦X⟧ := (2 : ℚ)⁻¹ • (R₀ + R₀Inv)
    let invDisc : ℚ⟦X⟧ := invOfUnit (R₀ - R₀Inv) (Units.mk0 (3 / 2 : ℚ) (by norm_num))
    let T : PowerSeries ℚ⟦X⟧ := C T₀ + X * C (1 : ℚ⟦X⟧)
    let R : PowerSeries ℚ⟦X⟧ := qRiccatiSeries D T R₀ invDisc
    T₀ ≠ 1 ∧ T₀ ≠ -1 ∧ D T₀ ≠ 0 ∧
      IsFormalQRiccatiSol D T R ∧
      (∀ n : ℕ, 1 ≤ n →
        logRiccatiCoeff R R₀Inv n =
          algebraMap ℚ ℚ⟦X⟧ ((-1 : ℚ) ^ (n - 1) / n) *
            (logHessenbergMatrix (normalizedRiccati R R₀Inv) n).det) ∧
      formalLogShiftOp D (wkbSeries D 0 (logRiccatiCoeff R R₀Inv)) =
        logOf (normalizedRiccati R R₀Inv) ∧
      constantCoeff (qRiccatiCoeff D T R₀ invDisc 1 * R₀Inv) = 4 / 3 := by
  intro D R₀ R₀Inv T₀ invDisc T R
  have hc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat constantCoeff 2
  have hR₀0 : constantCoeff R₀ = (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) := by
    simp [R₀, hc2]
  have hinv : R₀ * R₀Inv = 1 := mul_invOfUnit R₀ _ hR₀0
  have hR₀Inv0 : constantCoeff R₀Inv = 2⁻¹ := by
    have h0 := congrArg constantCoeff hinv
    simp only [map_mul, map_one, hR₀0, Units.val_mk0] at h0
    linarith
  have hdisc0 : constantCoeff (R₀ - R₀Inv) = (Units.mk0 (3 / 2 : ℚ) (by norm_num) : ℚ) := by
    simp only [map_sub, hR₀0, hR₀Inv0, Units.val_mk0]; norm_num
  have hdisc_mul : (R₀ - R₀Inv) * invDisc = 1 := mul_invOfUnit (R₀ - R₀Inv) _ hdisc0
  have hT₀ : constantCoeff T = T₀ := by simp [T]
  have h2T₀ : 2 * T₀ = R₀ + R₀Inv := by
    simp only [T₀, Algebra.smul_def]
    have h2 : (2 : ℚ⟦X⟧) * algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ = 1 := by
      rw [show (2 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 2 by rw [map_ofNat], ← map_mul]; norm_num
    linear_combination (R₀ + R₀Inv) * h2
  have hR₀eq : R₀ ^ 2 - 2 * constantCoeff T * R₀ + 1 = 0 := by
    rw [hT₀, h2T₀]; linear_combination -hinv
  have hdisc : 2 * (R₀ - constantCoeff T) * invDisc = 1 := by
    rw [hT₀, show 2 * (R₀ - T₀) = R₀ - R₀Inv by linear_combination -h2T₀]
    exact hdisc_mul
  have hT₀_const : constantCoeff T₀ = 5 / 4 := by
    simp only [T₀, constantCoeff_smul, map_add, hR₀0, hR₀Inv0, Units.val_mk0, smul_eq_mul]
    norm_num
  have hT₀_ne1 : T₀ ≠ 1 := fun h ↦ by
    have hc := congrArg constantCoeff h; rw [hT₀_const, map_one] at hc; norm_num at hc
  have hT₀_ne_neg1 : T₀ ≠ -1 := fun h ↦ by
    have hc := congrArg constantCoeff h; rw [hT₀_const, map_neg, map_one] at hc; norm_num at hc
  have h2c1 : coeff 1 (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, coeff_succ_C]
  have hR₀Inv1 : coeff 1 R₀Inv = -(1 / 4 : ℚ) := by
    have h1 : coeff 1 ((C (2 : ℚ) + X) * R₀Inv) = coeff 1 (1 : ℚ⟦X⟧) := by
      have h2eq : (2 : ℚ⟦X⟧) = C 2 := by rfl
      simpa [R₀, h2eq] using congrArg (coeff 1) hinv
    rw [add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_one] at h1
    simp only [hR₀Inv0, one_ne_zero, ↓reduceIte] at h1
    linarith
  have hDT₀_ne0 : D T₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (coeff 1) h
    have hDT : coeff 1 (D T₀) = (3 / 8 : ℚ) := by
      change coeff 1 (X * derivative T₀) = 3 / 8
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [Nat.cast_zero, zero_add, mul_one, T₀, coeff_smul, map_add, smul_eq_mul, hR₀Inv1,
        R₀, coeff_one_X, h2c1]
      norm_num
    rw [hDT, map_zero] at h1; norm_num at h1
  have hRconst : constantCoeff R * R₀Inv = 1 := by rwa [constantCoeff_qRiccatiSeries]
  have hR1 : constantCoeff (qRiccatiCoeff D T R₀ invDisc 1 * R₀Inv) = 4 / 3 := by
    rw [qRiccatiCoeff_one_div_zero D T hR₀eq hdisc hinv, hT₀,
      show coeff 1 T = 1 by simp [T, coeff_succ_C]]
    have hDT0_0 : constantCoeff (D T₀) = 0 := by
      change constantCoeff (X * derivative T₀) = 0; simp
    have hinvDisc0 : constantCoeff invDisc = 2 / 3 := by
      have h0 := congrArg constantCoeff hdisc_mul
      simp only [map_mul, map_one, hdisc0, Units.val_mk0] at h0; linarith
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hc2, hDT0_0, hinvDisc0]
    norm_num
  exact ⟨hT₀_ne1, hT₀_ne_neg1, hDT₀_ne0,
    qRiccatiSeries_isFormalQRiccatiSol D T hR₀eq hdisc,
    fun _ hn ↦ logRiccatiCoeff_eq_det R hRconst hn,
    by simpa using (formalLogShiftOp_wkbSeries_logOf D R hRconst 0).symm,
    hR1⟩

/-- Concrete analytic non-vacuity witness for `isQRiccatiSolution_qRiccatiRatio_iff`: for `q = 2`
and `ψ x = exp x`, `ψ` solves the involutive $q$-difference equation with non-constant potential
`T x = (exp x + exp (-(x / 2))) / 2`, so `qRiccatiRatio 2 exp` solves the analytic $q$-Riccati
equation. -/
theorem qRiccati_analytic_witness :
    let T : ℂ → ℂ := fun x ↦ (Complex.exp x + Complex.exp (-(x / 2))) / 2
    IsInvolutiveQDE 2 T Complex.exp ∧
      IsQRiccatiSolution 2 T (qRiccatiRatio 2 Complex.exp) := by
  intro T
  have hqde : IsInvolutiveQDE 2 T Complex.exp := by
    rw [isInvolutiveQDE_iff]
    intro x
    simp only [T]
    have h1 : Complex.exp (2 * x) = Complex.exp x * Complex.exp x := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (2⁻¹ * x) = Complex.exp (-(x / 2)) * Complex.exp x := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2]
    ring
  exact ⟨hqde, (isQRiccatiSolution_qRiccatiRatio_iff (by norm_num) Complex.exp_ne_zero).mpr hqde⟩

end

end Papers.arxiv_2406_00175
