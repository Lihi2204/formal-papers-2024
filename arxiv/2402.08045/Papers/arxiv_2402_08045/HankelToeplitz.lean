module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Papers.arxiv_2402_08045.SchattenQuasiNorm
public import Papers.arxiv_2402_08045.TrigPolyLp

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite Hankel Matrices, Lower-Triangular Toeplitz Matrices, and Sharp Polynomial Bounds

This module defines finite $m \times m$ Hankel matrices $\Gamma_\varphi$, lower-triangular Toeplitz
matrices $T^{(m)}(f)$, and establishes the sharp polynomial Hankel $\mathbf{S}_p$ upper bound
$\|\Gamma_\varphi\|_{\mathbf{S}_p} \le m^{1/p} \|\varphi\|_{L^p(\mathbb{T})}$ ($0 < p \le 2$) and
Equation `(4.1)` (`\label{dlya_polinomov}`) from Section 4 of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`).

## Main declarations

* `Papers.«arxiv-2402.08045».hankelMatrix`,
  `Papers.«arxiv-2402.08045».lowerToeplitzMatrix`,
  `Papers.«arxiv-2402.08045».diskTaylorCoeff_diskTrigPoly`:
  finite $m \times m$ Hankel matrices $\Gamma_\varphi$, lower-triangular Toeplitz matrices
  $T^{(m)}(f)$, and Taylor coefficient extraction for `diskTrigPoly`.
* `Papers.«arxiv-2402.08045».schattenNorm_hankelMatrix_le`,
  `Papers.«arxiv-2402.08045».schattenNorm_hankelMatrix_le_two_rpow_mul`:
  sharp polynomial Hankel bound $\|\Gamma_\varphi\|_{\mathbf{S}_p} \le m^{1/p}
  \|\varphi\|_{L^p(\mathbb{T})}$ ($0 < p \le 2$) and Eq. `(4.1)` (`\label{dlya_polinomov}`).

## Source correspondence

Corresponds to `treugol_proektor_p-1.tex`, Section 4
(`\label{Gankeli}`), Definition of $\Gamma_\varphi$, and Eq. `(4.1)` (`\label{dlya_polinomov}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator Real Topology ENNReal InnerProductSpace ContDiff

private lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma star_fourier_apply (k : ℤ) (z : UnitAddCircle) :
    star (fourier k z : ℂ) = fourier (-k) z :=
  (fourier_neg (T := 1) (n := k) (x := z)).symm

/-! ### 1. Finite Hankel and Lower-Triangular Toeplitz Matrices -/

section HankelAndToeplitzDefs

/-- The $m \times m$ Hankel matrix $\Gamma_\varphi = \{\widehat{\varphi}(j + k)\}_{0 \le j, k < m}$
for a finitely supported Fourier coefficient sequence `c : ℤ →₀ ℂ`. -/
def hankelMatrix (m : ℕ) (c : ℤ →₀ ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (j k : Fin m) ↦ c ((j : ℕ) + (k : ℕ))

theorem hankelMatrix_def (m : ℕ) (c : ℤ →₀ ℂ) :
    hankelMatrix m c = Matrix.of fun (j k : Fin m) ↦ c ((j : ℕ) + (k : ℕ)) := by
  rw [hankelMatrix]

@[simp]
theorem hankelMatrix_apply (m : ℕ) (c : ℤ →₀ ℂ) (j k : Fin m) :
    hankelMatrix m c j k = c ((j : ℕ) + (k : ℕ)) := by
  rw [hankelMatrix_def, Matrix.of_apply]

/-- The $m \times m$ lower-triangular Toeplitz matrix $T^{(m)}(f)$ whose $(j, k)$-entry is the
$(j - k)$-th Taylor coefficient of `f` at `0` for `k ≤ j` and `0` for `j < k`. -/
def lowerToeplitzMatrix (m : ℕ) (f : ℂ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (j k : Fin m) ↦
    if (k : ℕ) ≤ (j : ℕ) then Complex.diskTaylorCoeff f ((j : ℕ) - (k : ℕ)) else 0

theorem lowerToeplitzMatrix_def (m : ℕ) (f : ℂ → ℂ) :
    lowerToeplitzMatrix m f = Matrix.of fun (j k : Fin m) ↦
      if (k : ℕ) ≤ (j : ℕ) then Complex.diskTaylorCoeff f ((j : ℕ) - (k : ℕ)) else 0 := by
  rw [lowerToeplitzMatrix]

@[simp]
theorem lowerToeplitzMatrix_apply (m : ℕ) (f : ℂ → ℂ) (j k : Fin m) :
    lowerToeplitzMatrix m f j k =
      if (k : ℕ) ≤ (j : ℕ) then Complex.diskTaylorCoeff f ((j : ℕ) - (k : ℕ)) else 0 := by
  rw [lowerToeplitzMatrix_def, Matrix.of_apply]

end HankelAndToeplitzDefs

/-! ### 2. Sharp Polynomial Hankel $\mathbf{S}_p$ Bounds (`\label{dlya_polinomov}`) -/

section PolynomialHankelUpperBound

private lemma iteratedDeriv_pow_zero (r n : ℕ) :
    iteratedDeriv r (fun w : ℂ ↦ w ^ n) 0 = if n = r then (Nat.factorial r : ℂ) else 0 := by
  induction r generalizing n with
  | zero => cases n <;> simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    cases n with
    | zero => simp [show deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 from funext fun _ ↦ deriv_const _ _]
    | succ n =>
      have hd : deriv (fun w : ℂ ↦ w ^ (n + 1)) = fun w ↦ ((n + 1 : ℕ) : ℂ) * w ^ n :=
        funext fun w ↦ by simp
      rw [hd, iteratedDeriv_const_mul_field, ih n]
      by_cases hnr : n = r
      · subst hnr; simp [Nat.factorial_succ]
      · simp [hnr]

/-- For an analytic trigonometric polynomial `diskTrigPoly c` (`∀ k ∈ c.support, 0 ≤ k`), the
`r`-th Taylor coefficient at `0` equals `c r`. -/
theorem diskTaylorCoeff_diskTrigPoly {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, 0 ≤ k) (r : ℕ) :
    Complex.diskTaylorCoeff (diskTrigPoly c) r = c (r : ℤ) := by
  rw [Complex.diskTaylorCoeff_def,
    show diskTrigPoly c = fun w ↦ ∑ k ∈ c.support, c k * w ^ k.toNat from
      funext fun w ↦ by simp [diskTrigPoly_apply, Finsupp.sum],
    iteratedDeriv_fun_sum (f := fun k (w : ℂ) ↦ c k * w ^ k.toNat)
      fun k _ ↦ contDiffAt_const.mul (contDiffAt_id.pow k.toNat)]
  have hterm : ∀ k ∈ c.support,
      iteratedDeriv r (fun w : ℂ ↦ c k * w ^ k.toNat) 0 =
        if k = (r : ℤ) then c k * (Nat.factorial r : ℂ) else 0 := fun k hk ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero]
    have hiff : k.toNat = r ↔ k = (r : ℤ) := by have := hc k hk; omega
    by_cases h : k = (r : ℤ) <;> simp [h, hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hfact : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  by_cases hr : (r : ℤ) ∈ c.support
  · simp [hr, mul_div_cancel_right₀ _ hfact]
  · simp [hr, Finsupp.notMem_support_iff.mp hr]

private lemma diskTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (r : ℕ) :
    Complex.diskTaylorCoeff (f * g) r =
      ∑ i ∈ Finset.range (r + 1),
        Complex.diskTaylorCoeff f i * Complex.diskTaylorCoeff g (r - i) := by
  rw [Complex.diskTaylorCoeff_def,
    iteratedDeriv_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfact : (r.choose i : ℂ) * (i.factorial : ℂ) * ((r - i).factorial : ℂ) =
      (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
  have hch : (r.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hir).ne'
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfri : ((r - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - i))
  simp only [Complex.diskTaylorCoeff_def]; rw [← hfact]; field_simp [hch, hfi, hfri]

private lemma lowerToeplitzMatrix_mul (m : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    lowerToeplitzMatrix m (f * g) = lowerToeplitzMatrix m f * lowerToeplitzMatrix m g := by
  ext j k
  simp only [lowerToeplitzMatrix_apply, Matrix.mul_apply]
  by_cases hkj : (k : ℕ) ≤ (j : ℕ)
  · simp only [hkj, ↓reduceIte]
    rw [diskTaylorCoeff_mul hf hg ((j : ℕ) - (k : ℕ))]
    let S : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦ (k : ℕ) ≤ l ∧ (l : ℕ) ≤ j
    have hsplit : (∑ l : Fin m,
        (if (l : ℕ) ≤ j then Complex.diskTaylorCoeff f ((j : ℕ) - l) else 0) *
        (if (k : ℕ) ≤ l then Complex.diskTaylorCoeff g ((l : ℕ) - k) else 0)) =
        ∑ l ∈ S, Complex.diskTaylorCoeff f ((j : ℕ) - l) *
          Complex.diskTaylorCoeff g ((l : ℕ) - k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin m ↦ (k : ℕ) ≤ l ∧ (l : ℕ) ≤ j)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun l : Fin m ↦ ¬ ((k : ℕ) ≤ l ∧ (l : ℕ) ≤ j)),
          (if (x : ℕ) ≤ j then Complex.diskTaylorCoeff f ((j : ℕ) - x) else 0) *
          (if (k : ℕ) ≤ x then Complex.diskTaylorCoeff g ((x : ℕ) - k) else 0) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hnot := (Finset.mem_filter.mp hl).2
          by_cases hlj : (l : ℕ) ≤ j
          · simp [hlj, show ¬ ((k : ℕ) ≤ l) from fun h ↦ hnot ⟨h, hlj⟩]
          · simp [hlj]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun l hl ↦ by
        have h := (Finset.mem_filter.mp hl).2; simp [h.1, h.2]
    rw [hsplit]
    refine Finset.sum_nbij' (fun i ↦ ⟨(j : ℕ) - i, by omega⟩) (fun l ↦ (j : ℕ) - (l : ℕ))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_range] at hi; dsimp only; omega⟩)
      (fun l hl ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hl).2; omega))
      (fun i hi ↦ by rw [Finset.mem_range] at hi; dsimp only; omega)
      (fun l hl ↦ Fin.ext (by have := (Finset.mem_filter.mp hl).2; dsimp only; omega))
      fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only
    rw [show (j : ℕ) - ((j : ℕ) - i) = i by omega,
      show (j : ℕ) - i - (k : ℕ) = (j : ℕ) - (k : ℕ) - i by omega]
  · simp only [hkj, ↓reduceIte]
    refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
    by_cases hlj : (l : ℕ) ≤ j
    · simp [hlj, show ¬ ((k : ℕ) ≤ l) by omega]
    · simp [hlj]

private lemma lowerToeplitzMatrix_one (m : ℕ) : lowerToeplitzMatrix m (1 : ℂ → ℂ) = 1 := by
  ext j k
  simp only [lowerToeplitzMatrix_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; simp [Complex.diskTaylorCoeff_zero]
  · simp only [hjk, ↓reduceIte]
    split_ifs with hkj
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) - (k : ℕ) ≠ 0)
      rw [hr]; exact Complex.diskTaylorCoeff_const_succ 1 r
    · rfl

private lemma lowerToeplitzMatrix_pow (m : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    lowerToeplitzMatrix m (f ^ N) = (lowerToeplitzMatrix m f) ^ N := by
  induction N with
  | zero => simpa only [pow_zero] using lowerToeplitzMatrix_one m
  | succ N ih => rw [pow_succ, pow_succ, lowerToeplitzMatrix_mul m (hf.pow N) hf, ih]

private lemma circleMap_two_pi_mul_eq_fourier_local (t : ℝ) :
    circleMap 0 1 (2 * π * t) = fourier 1 (t : UnitAddCircle) := by
  rw [circleMap_zero, ofReal_one, one_mul, fourier_coe_apply]; congr 1; push_cast; ring

private lemma circleMap_two_pi_mul_zpow (k : ℤ) (t : ℝ) :
    circleMap 0 1 (2 * π * t) ^ k = fourier k (t : UnitAddCircle) := by
  rw [circleMap_two_pi_mul_eq_fourier_local, fourier_coe_apply, fourier_coe_apply,
    ← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma fourierCoeff_boundary_eq_intervalIntegral (g : ℂ → ℂ) (k : ℤ) :
    fourierCoeff (fun z : UnitAddCircle ↦ g (fourier 1 z)) k =
      (2 * π : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * π,
        circleMap 0 1 θ ^ (-k) • g (circleMap 0 1 θ) := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, div_one, one_smul, zero_add]
  have hcov := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ circleMap 0 1 θ ^ (-k) • g (circleMap 0 1 θ))
    Real.two_pi_pos.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hcov
  have hfun : (fun t : ℝ ↦ circleMap 0 1 (2 * π * t) ^ (-k) • g (circleMap 0 1 (2 * π * t))) =
      fun t : ℝ ↦ (fourier (-k) (t : UnitAddCircle) : ℂ) •
        g (fourier 1 (t : UnitAddCircle)) :=
    funext fun t ↦ by rw [circleMap_two_pi_mul_zpow, circleMap_two_pi_mul_eq_fourier_local]
  rw [← hfun, hcov]
  simp only [Complex.real_smul, smul_eq_mul, ofReal_inv, ofReal_mul, ofReal_ofNat]

private lemma fourierCoeff_boundary_eq_diskTaylorCoeff {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) (r : ℕ) :
    fourierCoeff (fun z : UnitAddCircle ↦ g (fourier 1 z)) (r : ℤ) =
      Complex.diskTaylorCoeff g r := by
  have hg' : DiffContOnCl ℂ g (Metric.ball 0 ((1 : NNReal) : ℝ)) := by simpa using hg
  have hat1 :=
    (hg'.hasFPowerSeriesOnBall (show (0 : NNReal) < 1 from zero_lt_one)).hasFPowerSeriesAt
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff r)
    (hat1.eq_formalMultilinearSeries hat1.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars, NNReal.coe_one] at hcoeff
  rw [Complex.diskTaylorCoeff_def, ← hcoeff,
    TauCeti.coeff_cauchyPowerSeries g 0 one_ne_zero r,
    fourierCoeff_boundary_eq_intervalIntegral g (r : ℤ)]

private lemma fourierCoeff_boundary_eq_zero_of_neg {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (fun z : UnitAddCircle ↦ g (fourier 1 z)) k = 0 := by
  rw [fourierCoeff_boundary_eq_intervalIntegral g k,
    hg.intervalIntegral_circleMap_zpow_smul_eq_zero one_pos (neg_pos.mpr hk), smul_zero]

private lemma fourierCoeff_mul_fourier {F : UnitAddCircle → ℂ} (j k : ℤ) :
    fourierCoeff (fun z ↦ F z * fourier k z) j = fourierCoeff F (j - k) := by
  simp only [fourierCoeff, smul_eq_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hadd : (fourier (-j) z : ℂ) * fourier k z = fourier (-(j - k)) z := by
    rw [← fourier_add]; congr 1; abel_nf
  linear_combination F z * hadd

private lemma integral_trig_sq {m : ℕ} (v : Fin m → ℂ) :
    (∫ z : UnitAddCircle, ‖∑ k : Fin m, v k * fourier (k : ℤ) z‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ k : Fin m, ‖v k‖ ^ 2 := by
  have hcont : Continuous (fun z : UnitAddCircle ↦ ∑ k : Fin m, v k * fourier (k : ℤ) z) :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (fourier (k : ℤ)).continuous
  have hnorm_sq : ∀ z : UnitAddCircle, ‖∑ k : Fin m, v k * fourier (k : ℤ) z‖ ^ 2 =
      ((∑ k : Fin m, v k * fourier (k : ℤ) z) *
        star (∑ k : Fin m, v k * fourier (k : ℤ) z)).re := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_sq]
  have hcomm := Complex.reCLM.integral_comp_comm (integrable_of_cont (hcont.mul hcont.star))
  simp only [Pi.mul_apply, Pi.star_apply, Complex.reCLM_apply] at hcomm
  rw [hcomm]
  have hexp : ∀ z : UnitAddCircle,
      (∑ k : Fin m, v k * fourier (k : ℤ) z) * star (∑ l : Fin m, v l * fourier (l : ℤ) z) =
        ∑ k : Fin m, ∑ l : Fin m, (v k * star (v l)) * fourier ((k : ℤ) - (l : ℤ)) z := fun z ↦ by
    simp only [star_sum, star_mul', star_fourier_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sub_eq_add_neg, fourier_add]; ring
  simp_rw [hexp]
  have hint_outer : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun z : UnitAddCircle ↦
        ∑ l : Fin m, (v k * star (v l)) * fourier ((k : ℤ) - (l : ℤ)) z)
        AddCircle.haarAddCircle := fun k _ ↦
    integrable_finsetSum _ fun l _ ↦
      integrable_of_cont (continuous_const.mul (fourier ((k : ℤ) - (l : ℤ))).continuous)
  rw [integral_finsetSum Finset.univ hint_outer]
  have hinner : ∀ k : Fin m,
      (∫ z : UnitAddCircle, ∑ l : Fin m, (v k * star (v l)) * fourier ((k : ℤ) - (l : ℤ)) z
        ∂AddCircle.haarAddCircle) = (‖v k‖ ^ 2 : ℝ) := fun k ↦ by
    have hint_inner : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun z : UnitAddCircle ↦ (v k * star (v l)) * fourier ((k : ℤ) - (l : ℤ)) z)
          AddCircle.haarAddCircle := fun l _ ↦
      integrable_of_cont (continuous_const.mul (fourier ((k : ℤ) - (l : ℤ))).continuous)
    rw [integral_finsetSum Finset.univ hint_inner]
    rw [Finset.sum_eq_single k]
    · simp only [sub_self, fourier_zero, mul_one, integral_const, probReal_univ,
        one_smul, mul_comm (v k), Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · intro l _ hlk
      rw [integral_const_mul]
      have hfc : (∫ z : UnitAddCircle, (fourier ((k : ℤ) - (l : ℤ)) z : ℂ)
          ∂AddCircle.haarAddCircle) = 0 := by
        have h0 : fourierCoeff (T := 1) (fourier ((k : ℤ) - (l : ℤ))) 0 = 0 := by
          rw [fourierCoeff_fourier, Pi.single_eq_of_ne (by omega)]
        simpa [fourierCoeff] using h0
      rw [hfc, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _

private lemma bessel_lowerToeplitzMatrix {m : ℕ} {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) (v : EuclideanSpace ℂ (Fin m)) :
    ‖(lowerToeplitzMatrix m g).toEuclideanLin v‖ ^ 2 ≤
      ∫ z : UnitAddCircle,
        ‖g (fourier 1 z)‖ ^ 2 * ‖∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  let G : UnitAddCircle → ℂ := fun z ↦ g (fourier 1 z)
  have hG_cont : Continuous G :=
    hg.continuousOn.comp_continuous (fourier 1).continuous fun z ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
        fourier_apply, Circle.norm_coe]
  let V : UnitAddCircle → ℂ := fun z ↦ ∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z
  have hV_cont : Continuous V :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (fourier (k : ℤ)).continuous
  let F : UnitAddCircle → ℂ := fun z ↦ G z * V z
  have hF_cont : Continuous F := hG_cont.mul hV_cont
  let w : Fin m → ℂ := fun j ↦ ((lowerToeplitzMatrix m g).toEuclideanLin v).ofLp j
  have hw_fc : ∀ j : Fin m, fourierCoeff F (j : ℤ) = w j := fun j ↦ by
    have hF_eq : F = ∑ k : Fin m, fun z : UnitAddCircle ↦ v.ofLp k * (G z * fourier (k : ℤ) z) := by
      ext z; simp only [F, V, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hF_eq, fourierCoeff.sum Finset.univ
      (fun k (z : UnitAddCircle) ↦ v.ofLp k * (G z * fourier (k : ℤ) z))
      fun k _ ↦ integrable_of_cont
        (continuous_const.mul (hG_cont.mul (fourier (k : ℤ)).continuous))]
    simp only [Finset.sum_apply, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, lowerToeplitzMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun z ↦ v.ofLp k * (G z * fourier (k : ℤ) z)) =
        v.ofLp k • (fun z ↦ G z * fourier (k : ℤ) z) from rfl,
      fourierCoeff.const_smul, smul_eq_mul, fourierCoeff_mul_fourier, mul_comm (v.ofLp k)]
    congr 1
    by_cases hkj : (k : ℕ) ≤ (j : ℕ)
    · simp only [hkj, ↓reduceIte]
      rw [show (j : ℤ) - (k : ℤ) = (((j : ℕ) - (k : ℕ) : ℕ) : ℤ) by omega]
      exact fourierCoeff_boundary_eq_diskTaylorCoeff hg ((j : ℕ) - (k : ℕ))
    · simp only [hkj, ↓reduceIte]
      exact fourierCoeff_boundary_eq_zero_of_neg hg (by omega)
  let P : UnitAddCircle → ℂ := fun z ↦ ∑ j : Fin m, w j * fourier (j : ℤ) z
  have hP_cont : Continuous P :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (fourier (j : ℤ)).continuous
  have hdiff_nn : 0 ≤ ∫ z : UnitAddCircle, ‖F z - P z‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_exp : ∀ z : UnitAddCircle,
      ‖F z - P z‖ ^ 2 = (‖F z‖ ^ 2 + ‖P z‖ ^ 2) - 2 * (F z * star (P z)).re := fun z ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hcross : (∫ z : UnitAddCircle, (F z * star (P z)).re ∂AddCircle.haarAddCircle) =
      ∑ j : Fin m, ‖w j‖ ^ 2 := by
    have hcomm := Complex.reCLM.integral_comp_comm
      (integrable_of_cont (hF_cont.mul hP_cont.star))
    simp only [Pi.mul_apply, Pi.star_apply, Complex.reCLM_apply] at hcomm
    rw [hcomm]
    have hexp : ∀ z : UnitAddCircle,
        F z * star (P z) = ∑ j : Fin m, star (w j) * (fourier (-(j : ℤ)) z • F z) := fun z ↦ by
      simp only [P, star_sum, star_mul', star_fourier_apply, Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint_cross : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun z : UnitAddCircle ↦ star (w j) * (fourier (-(j : ℤ)) z • F z))
          AddCircle.haarAddCircle := fun j _ ↦
      integrable_of_cont (continuous_const.mul ((fourier (-(j : ℤ))).continuous.smul hF_cont))
    rw [integral_finsetSum Finset.univ hint_cross]
    have hterm : ∀ j : Fin m,
        (∫ z : UnitAddCircle, star (w j) * (fourier (-(j : ℤ)) z • F z) ∂AddCircle.haarAddCircle) =
          (‖w j‖ ^ 2 : ℝ) := fun j ↦ by
      rw [integral_const_mul, show (∫ z : UnitAddCircle, fourier (-(j : ℤ)) z • F z
        ∂AddCircle.haarAddCircle) = fourierCoeff F (j : ℤ) from rfl, hw_fc j,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hterm]; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
  simp_rw [hsq_exp] at hdiff_nn
  have hintF : Integrable (fun z : UnitAddCircle ↦ ‖F z‖ ^ 2) AddCircle.haarAddCircle :=
    integrable_of_cont (hF_cont.norm.pow 2)
  have hintP : Integrable (fun z : UnitAddCircle ↦ ‖P z‖ ^ 2) AddCircle.haarAddCircle :=
    integrable_of_cont (hP_cont.norm.pow 2)
  have hintFPsum : Integrable (fun z : UnitAddCircle ↦ ‖F z‖ ^ 2 + ‖P z‖ ^ 2)
      AddCircle.haarAddCircle :=
    hintF.add hintP
  have hintFP : Integrable (fun z : UnitAddCircle ↦ 2 * (F z * star (P z)).re)
      AddCircle.haarAddCircle :=
    integrable_of_cont
      (continuous_const.mul (Complex.continuous_re.comp (hF_cont.mul hP_cont.star)))
  rw [integral_sub hintFPsum hintFP, integral_add hintF hintP, integral_const_mul,
    integral_trig_sq w, hcross] at hdiff_nn
  have hFsq : ∀ z : UnitAddCircle, ‖F z‖ ^ 2 = ‖G z‖ ^ 2 * ‖V z‖ ^ 2 := fun z ↦ by
    simp only [F, norm_mul, mul_pow]
  simp_rw [hFsq] at hdiff_nn
  rw [EuclideanSpace.norm_sq_eq]; linarith

private lemma l2_opNorm_lowerToeplitzMatrix_le_one {m : ℕ} {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1))
    (hbdd : ∀ z : UnitAddCircle, ‖g (fourier 1 z)‖ ≤ 1) :
    ‖lowerToeplitzMatrix m g‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hG_cont : Continuous (fun z : UnitAddCircle ↦ g (fourier 1 z)) :=
    hg.continuousOn.comp_continuous (fourier 1).continuous fun z ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
        fourier_apply, Circle.norm_coe]
  have hV_cont : Continuous (fun z : UnitAddCircle ↦
      ∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z) :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (fourier (k : ℤ)).continuous
  have hint1 : Integrable (fun z : UnitAddCircle ↦
      ‖g (fourier 1 z)‖ ^ 2 * ‖∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z‖ ^ 2)
      AddCircle.haarAddCircle :=
    integrable_of_cont ((hG_cont.norm.pow 2).mul (hV_cont.norm.pow 2))
  have hint2 : Integrable (fun z : UnitAddCircle ↦
      (1 : ℝ) * ‖∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z‖ ^ 2) AddCircle.haarAddCircle :=
    integrable_of_cont (continuous_const.mul (hV_cont.norm.pow 2))
  have hmono := integral_mono hint1 hint2 fun z ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h0 := hbdd z
    nlinarith [norm_nonneg (g (fourier 1 z))]
  have hrhs : (∫ z : UnitAddCircle,
      (1 : ℝ) * ‖∑ k : Fin m, v.ofLp k * fourier (k : ℤ) z‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖v‖ ^ 2 := by
    simp only [one_mul, integral_trig_sq, ← EuclideanSpace.norm_sq_eq]
  change ‖(lowerToeplitzMatrix m g).toEuclideanLin v‖ ≤ ‖v‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((bessel_lowerToeplitzMatrix hg v).trans (hmono.trans_eq hrhs))

private lemma schattenNorm_rpow_lowerToeplitzMatrix_le {m : ℕ} {q : ℝ} (hq : 2 ≤ q) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) :
    Matrix.schattenNorm q (lowerToeplitzMatrix m g) ^ q ≤
      (m : ℝ) * circleLpPow q (fun z ↦ g (fourier 1 z)) := by
  have hq0 : 0 < q := by linarith
  let T := lowerToeplitzMatrix m g
  let d := Module.finrank ℂ (EuclideanSpace ℂ (Fin m))
  let u := T.toEuclideanLin.rightSingularBasis
  let G : UnitAddCircle → ℂ := fun z ↦ g (fourier 1 z)
  have hG_cont : Continuous G :=
    hg.continuousOn.comp_continuous (fourier 1).continuous fun z ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
        fourier_apply, Circle.norm_coe]
  let V : Fin d → UnitAddCircle → ℂ := fun i z ↦ ∑ k : Fin m, (u i).ofLp k * fourier (k : ℤ) z
  have hV_cont : ∀ i : Fin d, Continuous (V i) := fun i ↦
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (fourier (k : ℤ)).continuous
  have hG2_cont : Continuous (fun z : UnitAddCircle ↦ ‖G z‖ ^ 2) := hG_cont.norm.pow 2
  have hjensen : ∀ i : Fin d, T.toEuclideanLin.singularValues i ^ q ≤
      ∫ z : UnitAddCircle, ‖G z‖ ^ q * ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle := fun i ↦ by
    have hprob_int : (∫ z : UnitAddCircle, ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle) = 1 := by
      rw [integral_trig_sq (fun k ↦ (u i).ofLp k), ← EuclideanSpace.norm_sq_eq,
        u.orthonormal.1 i, one_pow]
    let w_dens : UnitAddCircle → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖V i z‖ ^ 2)
    let ν : Measure UnitAddCircle := AddCircle.haarAddCircle.withDensity w_dens
    have hw_meas : Measurable w_dens := ((hV_cont i).norm.pow 2).measurable.ennreal_ofReal
    have hint_V : Integrable (fun z : UnitAddCircle ↦ ‖V i z‖ ^ 2) AddCircle.haarAddCircle :=
      integrable_of_cont ((hV_cont i).norm.pow 2)
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change ∫⁻ z : UnitAddCircle, ENNReal.ofReal (‖V i z‖ ^ 2) ∂AddCircle.haarAddCircle = 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_V (ae_of_all _ fun _ ↦ sq_nonneg _),
        hprob_int, ENNReal.ofReal_one]⟩
    have hint_ν : ∀ (h : UnitAddCircle → ℝ),
        ∫ z, h z ∂ν = ∫ z, ‖V i z‖ ^ 2 * h z ∂AddCircle.haarAddCircle := fun h ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun z ↦ by simp [w_dens, smul_eq_mul])
    have hj := (convexOn_rpow (by linarith : 1 ≤ q / 2)).map_integral_le (μ := ν)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
      (ae_of_all _ fun z ↦ sq_nonneg ‖G z‖)
      (hG2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hG2_cont.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [hint_ν (fun z ↦ ‖G z‖ ^ 2), hint_ν (fun z ↦ (‖G z‖ ^ 2) ^ (q / 2))] at hj
    have hbes := bessel_lowerToeplitzMatrix hg (u i)
    rw [LinearMap.norm_apply_rightSingularBasis] at hbes
    have h1 : (T.toEuclideanLin.singularValues i ^ 2) ^ (q / 2) =
        T.toEuclideanLin.singularValues i ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (T.toEuclideanLin.singularValues_nonneg i)]
      congr 1; push_cast; ring
    calc T.toEuclideanLin.singularValues i ^ q
        = (T.toEuclideanLin.singularValues i ^ 2) ^ (q / 2) := h1.symm
      _ ≤ (∫ z : UnitAddCircle, ‖G z‖ ^ 2 * ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (q / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) hbes (by linarith)
      _ = (∫ z : UnitAddCircle, ‖V i z‖ ^ 2 * ‖G z‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (q / 2) := by
          congr 2; ext z; ring
      _ ≤ ∫ z : UnitAddCircle, ‖V i z‖ ^ 2 * (‖G z‖ ^ 2) ^ (q / 2) ∂AddCircle.haarAddCircle := hj
      _ = ∫ z : UnitAddCircle, ‖G z‖ ^ q * ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hGpow : (‖G z‖ ^ 2) ^ (q / 2) = ‖G z‖ ^ q := by
            rw [← Real.rpow_natCast (‖G z‖) 2, ← Real.rpow_mul (norm_nonneg (G z))]
            congr 1; push_cast; ring
          dsimp only; rw [hGpow, mul_comm]
  have hsum_V : ∀ z : UnitAddCircle, (∑ i : Fin d, ‖V i z‖ ^ 2) = (m : ℝ) := fun z ↦ by
    let e_z : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦ star (fourier (k : ℤ) z)
    have hinner : ∀ i : Fin d, ‖V i z‖ ^ 2 = ‖⟪u i, e_z⟫_ℂ‖ ^ 2 := fun i ↦ by
      have h1 : V i z = ⟪e_z, u i⟫_ℂ := by
        simp [V, e_z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [h1, ← inner_conj_symm, RCLike.norm_conj]
    simp_rw [hinner]
    rw [u.sum_sq_norm_inner_right e_z, EuclideanSpace.norm_sq_eq]
    simp [e_z, fourier_apply, Circle.norm_coe]
  rw [schattenNorm_rpow_eq_sum hq0 T,
    Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm)
      (fun i : Fin (Fintype.card (Fin m)) ↦ T.toEuclideanLin.singularValues i ^ q)
      (fun i : Fin d ↦ T.toEuclideanLin.singularValues i ^ q) fun _ ↦ rfl]
  calc ∑ i : Fin d, T.toEuclideanLin.singularValues i ^ q
      ≤ ∑ i : Fin d, ∫ z : UnitAddCircle, ‖G z‖ ^ q * ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle :=
        Finset.sum_le_sum fun i _ ↦ hjensen i
    _ = ∫ z : UnitAddCircle, ∑ i : Fin d, ‖G z‖ ^ q * ‖V i z‖ ^ 2 ∂AddCircle.haarAddCircle :=
        (integral_finsetSum _ fun i _ ↦ integrable_of_cont
          ((hG_cont.norm.rpow_const fun _ ↦ Or.inr hq0.le).mul ((hV_cont i).norm.pow 2))).symm
    _ = ∫ z : UnitAddCircle, ‖G z‖ ^ q * (m : ℝ) ∂AddCircle.haarAddCircle :=
        integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [← Finset.mul_sum, hsum_V z])
    _ = (m : ℝ) * circleLpPow q G := by rw [integral_mul_const, mul_comm, circleLpPow_def]

private lemma schattenNorm_mul_le_holder {m : ℕ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / r = 1 / p + 1 / q) (A B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.schattenNorm r (A * B) ≤ Matrix.schattenNorm p A * Matrix.schattenNorm q B := by
  let TA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let TB := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hcomp : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap = TA ∘L TB := by
    ext1 x; exact congrArg (fun f ↦ f x) (Matrix.toLpLin_mul_same (p := 2) A B)
  have hholder := ContinuousLinearMap.tsum_singularValue_comp_rpow_le TA TB hp hq hr hpqr
  rw [← ContinuousLinearMap.schattenQuasiGauge_of_pos hr,
    ← ContinuousLinearMap.schattenQuasiGauge_of_pos hp,
    ← ContinuousLinearMap.schattenQuasiGauge_of_pos hq, ← hcomp,
    schattenQuasiGauge_toEuclideanLin_eq hr, schattenQuasiGauge_toEuclideanLin_eq hp,
    schattenQuasiGauge_toEuclideanLin_eq hq,
    ← ENNReal.ofReal_mul (Matrix.schattenNorm_nonneg p A)] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Matrix.schattenNorm_nonneg p A) (Matrix.schattenNorm_nonneg q B))).mp hholder

private lemma schattenNorm_pow_le {m : ℕ} {p : ℝ} (hp : 0 < p) (A : Matrix (Fin m) (Fin m) ℂ)
    {N : ℕ} (hN : 1 ≤ N) :
    Matrix.schattenNorm p (A ^ N) ≤ (Matrix.schattenNorm ((N : ℝ) * p) A) ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    let p₁ : ℝ := ((k + 2 : ℕ) : ℝ) * p
    let q₁ : ℝ := (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * p
    have hpqr : 1 / p = 1 / p₁ + 1 / q₁ := by
      dsimp only [p₁, q₁]; push_cast
      field_simp [hp.ne', (by positivity : ((k : ℝ) + 1) ≠ 0),
        (by positivity : ((k : ℝ) + 2) ≠ 0)]
      ring
    have hq_mul : ((k + 1 : ℕ) : ℝ) * q₁ = p₁ := by dsimp only [p₁, q₁]; field_simp [hk1.ne']
    rw [pow_succ']
    calc Matrix.schattenNorm p (A * A ^ (k + 1))
        ≤ Matrix.schattenNorm p₁ A * Matrix.schattenNorm q₁ (A ^ (k + 1)) :=
          schattenNorm_mul_le_holder (mul_pos hk2 hp) (mul_pos (div_pos hk2 hk1) hp) hp hpqr _ _
      _ ≤ Matrix.schattenNorm p₁ A * (Matrix.schattenNorm (((k + 1 : ℕ) : ℝ) * q₁) A) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (ih (mul_pos (div_pos hk2 hk1) hp))
            (Matrix.schattenNorm_nonneg p₁ A)
      _ = (Matrix.schattenNorm p₁ A) ^ (k + 2) := by rw [hq_mul, ← pow_succ']

private lemma circleLpPow_dilate_eq_diskIntegralMeanLp_rpow {p r : ℝ} (hp : 0 < p) (f : ℂ → ℂ) :
    circleLpPow p (fun z ↦ f ((r : ℂ) * fourier 1 z)) =
      Complex.diskIntegralMeanLp p r f ^ p := by
  rw [diskIntegralMeanLp_eq_circleAverage_rpow,
    ← Real.rpow_mul (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.circleAverage_def, smul_eq_mul]
  have hcov := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p) Real.two_pi_pos.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcov
  have hmap : ∀ t : ℝ, circleMap 0 r (2 * π * t) = (r : ℂ) * fourier 1 (t : UnitAddCircle) :=
    fun t ↦ by rw [circleMap_zero, fourier_coe_apply]; congr 2; push_cast; ring
  simp_rw [hmap] at hcov
  have hint := UnitAddCircle.intervalIntegral_preimage 0
    fun z : UnitAddCircle ↦ ‖f ((r : ℂ) * fourier 1 z)‖ ^ p
  rw [zero_add] at hint
  rw [circleLpPow_def, AddCircle.integral_haarAddCircle, inv_one, one_smul, ← hint, hcov]

private lemma norm_blaschke_unit {α ζ : ℂ} (hα : ‖α‖ < 1) (hζ : ‖ζ‖ = 1) :
    ‖(ζ - α) / (1 - star α * ζ)‖ = 1 := by
  have hζ_mul : ζ * star ζ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
  have hden : 1 - star α * ζ = ζ * star (ζ - α) := by rw [star_sub, mul_sub, hζ_mul]; ring
  have hne : ζ - α ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ]
  rw [hden, norm_div, norm_mul, hζ, one_mul, norm_star, div_self (norm_ne_zero_iff.mpr hne)]

private lemma mem_slitPlane_one_sub_mul {β w : ℂ} (hβ : ‖β‖ < 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : 1 - β * w ∈ Complex.slitPlane := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw; left
  have h2 : ‖β * w‖ < 1 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt (by linarith)
  simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (β * w)]

private lemma diffContOnCl_of_closedBall {f : ℂ → ℂ}
    (hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ f w) :
    DiffContOnCl ℂ f (Metric.ball 0 1) :=
  ⟨fun w hw ↦ (hf w (Metric.ball_subset_closedBall hw)).differentiableWithinAt, by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun w hw ↦ (hf w hw).continuousAt.continuousWithinAt⟩

private lemma diffContOnCl_multiset_prod {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, DiffContOnCl ℂ (f a) (Metric.ball 0 1)) :
    DiffContOnCl ℂ (fun w ↦ (s.map fun a ↦ f a w).prod) (Metric.ball 0 1) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (differentiable_const (1 : ℂ)).diffContOnCl
  | cons a s ih =>
    have h1 := hf a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)
    simpa only [Multiset.map_cons, Multiset.prod_cons] using
      (⟨h1.differentiableOn.mul h2.differentiableOn, h1.continuousOn.mul h2.continuousOn⟩ :
        DiffContOnCl ℂ (fun w ↦ f a w * (s.map fun b ↦ f b w).prod) (Metric.ball 0 1))

private lemma diskTrigPoly_eq_poly_eval (c : ℤ →₀ ℂ) (w : ℂ) :
    (∑ k ∈ c.support, Polynomial.C (c k) * Polynomial.X ^ k.toNat).eval w = diskTrigPoly c w := by
  rw [← Polynomial.coe_evalRingHom, map_sum]; simp [diskTrigPoly_apply, Finsupp.sum]

private lemma multiset_prod_mul_prod {ι : Type*} (s : Multiset ι) (f g h : ι → ℂ)
    (hfg : ∀ a ∈ s, f a * g a = h a) :
    (s.map f).prod * (s.map g).prod = (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_mul_mul_comm, hfg a (Multiset.mem_cons_self a s),
      ih fun b hb ↦ hfg b (Multiset.mem_cons_of_mem hb)]

private lemma schattenNorm_lowerToeplitzMatrix_dilate_le {p : ℝ} (hp0 : 0 < p) {m : ℕ}
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, 0 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hno_root : ∀ w : ℂ, ‖w‖ = 1 → diskTrigPoly c ((r : ℂ) * w) ≠ 0) :
    Matrix.schattenNorm p (lowerToeplitzMatrix m (fun w ↦ diskTrigPoly c ((r : ℂ) * w))) ≤
      (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) := by
  let P : Polynomial ℂ := ∑ k ∈ c.support, Polynomial.C (c k) * Polynomial.X ^ k.toNat
  let Pr : Polynomial ℂ := P.comp (Polynomial.C (r : ℂ) * Polynomial.X)
  have hPr_eval (w : ℂ) : Pr.eval w = diskTrigPoly c ((r : ℂ) * w) := by
    rw [show Pr.eval w = P.eval ((r : ℂ) * w) by simp [Pr, Polynomial.eval_comp],
      diskTrigPoly_eq_poly_eval]
  have hPr_ne : Pr ≠ 0 := fun h0 ↦
    hno_root 1 norm_one (by rw [← hPr_eval 1, h0, Polynomial.eval_zero])
  let N : ℕ := max 1 ⌈2 / p⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2 : 2 ≤ (N : ℝ) * p :=
    (div_le_iff₀ hp0).mp ((Nat.le_ceil (2 / p)).trans (by exact_mod_cast le_max_right 1 ⌈2 / p⌉₊))
  have hsplit : Pr.Splits := IsAlgClosed.splits Pr
  have hroots_ne : ∀ α ∈ Pr.roots, ‖α‖ ≠ 1 := fun α hα h1 ↦
    hno_root α h1 (by rw [← hPr_eval α]; exact (Polynomial.mem_roots hPr_ne).mp hα)
  let R_in : Multiset ℂ := Pr.roots.filter fun α ↦ ‖α‖ < 1
  let R_out : Multiset ℂ := Pr.roots.filter fun α ↦ 1 < ‖α‖
  have hroots_part : R_in + R_out = Pr.roots := by
    have hfilt : Pr.roots.filter (fun α ↦ ¬ (‖α‖ < 1)) = R_out :=
      Multiset.filter_congr fun α hα ↦
        ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hroots_ne α hα).symm, fun h ↦ not_lt.mpr h.le⟩
    rw [← hfilt]; exact Multiset.filter_add_not _ _
  let B_r : ℂ → ℂ := fun w ↦ (R_in.map fun α ↦ (w - α) / (1 - star α * w)).prod
  let c_lead : ℂ := Pr.leadingCoeff * (R_out.map fun α ↦ -α).prod
  have hc_lead_ne : c_lead ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPr_ne)
    (Multiset.prod_ne_zero fun h0 ↦ by
      obtain ⟨α, hα, hneg⟩ := Multiset.mem_map.mp h0
      have hgt : 1 < ‖α‖ := (Multiset.mem_filter.mp hα).2
      rw [neg_eq_zero.mp hneg, norm_zero] at hgt; linarith)
  let c_0 : ℂ := Complex.exp (Complex.log c_lead / (N : ℂ))
  have hc0_pow : c_0 ^ N = c_lead := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_log hc_lead_ne]
  let g_r : ℂ → ℂ := fun w ↦
    c_0 * (R_in.map fun α ↦ Complex.exp (Complex.log (1 - star α * w) / (N : ℂ))).prod *
      (R_out.map fun α ↦ Complex.exp (Complex.log (1 - α⁻¹ * w) / (N : ℂ))).prod
  have hclog_dc : ∀ {β : ℂ}, ‖β‖ < 1 →
      DiffContOnCl ℂ (fun w : ℂ ↦ Complex.exp (Complex.log (1 - β * w) / (N : ℂ)))
        (Metric.ball 0 1) := fun {β} hβ ↦
    diffContOnCl_of_closedBall fun w hw ↦
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const β).mul differentiableAt_id)).clog
        (mem_slitPlane_one_sub_mul hβ hw)).div_const (N : ℂ) |>.cexp
  have hB_dc : DiffContOnCl ℂ B_r (Metric.ball 0 1) :=
    diffContOnCl_multiset_prod R_in _ fun α hα ↦ diffContOnCl_of_closedBall fun w hw ↦
      (differentiableAt_id.sub (differentiableAt_const α)).div
        ((differentiableAt_const 1).sub
          ((differentiableAt_const (star α)).mul differentiableAt_id))
        (Complex.slitPlane_ne_zero (mem_slitPlane_one_sub_mul (β := star α)
          (by simpa using (Multiset.mem_filter.mp hα).2) hw))
  have hg_in_dc := diffContOnCl_multiset_prod R_in _ fun α hα ↦
    hclog_dc (β := star α) (by simpa using (Multiset.mem_filter.mp hα).2)
  have hg_out_dc := diffContOnCl_multiset_prod R_out _ fun α hα ↦
    hclog_dc (β := α⁻¹)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (Multiset.mem_filter.mp hα).2)
  have hg_dc : DiffContOnCl ℂ g_r (Metric.ball 0 1) :=
    ⟨((differentiableOn_const c_0).mul hg_in_dc.differentiableOn).mul
        hg_out_dc.differentiableOn,
     ((continuousOn_const (c := c_0)).mul hg_in_dc.continuousOn).mul
        hg_out_dc.continuousOn⟩
  have hB_norm (z : UnitAddCircle) : ‖B_r (fourier 1 z)‖ = 1 := by
    have hmul : ∀ S : Multiset ℂ, (∀ x ∈ S, ‖x‖ = 1) → ‖S.prod‖ = 1 := fun S hS ↦ by
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        rw [Multiset.prod_cons, norm_mul, hS a (Multiset.mem_cons_self _ _), one_mul]
        exact ih fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)
    refine hmul _ fun x hx ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_blaschke_unit (Multiset.mem_filter.mp hα).2 (by simp [fourier_apply])
  have hfac : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      B_r w * (g_r w) ^ N = diskTrigPoly c ((r : ℂ) * w) := fun w hw ↦ by
    have hpow_log (S : Multiset ℂ) (φ : ℂ → ℂ) (hφ : ∀ α ∈ S, ‖φ α‖ < 1) :
        ((S.map fun α ↦ Complex.exp (Complex.log (1 - φ α * w) / (N : ℂ))).prod) ^ N =
          (S.map fun α ↦ 1 - φ α * w).prod := by
      rw [← Multiset.prod_map_pow]; congr 1
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne,
        Complex.exp_log (Complex.slitPlane_ne_zero (mem_slitPlane_one_sub_mul (hφ α hα) hw))]
    have hprod_in := multiset_prod_mul_prod R_in (fun α ↦ (w - α) / (1 - star α * w))
      (fun α ↦ 1 - star α * w) (fun α ↦ w - α) fun α hα ↦ div_mul_cancel₀ _ <|
        Complex.slitPlane_ne_zero (mem_slitPlane_one_sub_mul (β := star α)
          (by simpa using (Multiset.mem_filter.mp hα).2) hw)
    have hprod_out := multiset_prod_mul_prod R_out (fun α ↦ -α) (fun α ↦ 1 - α⁻¹ * w)
      (fun α ↦ w - α) fun α hα ↦ by
        have hα0 : α ≠ 0 := fun h0 ↦ by
          have := (Multiset.mem_filter.mp hα).2; rw [h0, norm_zero] at this; linarith
        field_simp [hα0]; ring
    rw [← hPr_eval w, hsplit.eval_eq_prod_roots, ← hroots_part, Multiset.map_add,
      Multiset.prod_add]
    dsimp only [B_r, g_r]
    rw [mul_pow, mul_pow, hc0_pow,
      hpow_log R_in star (fun α hα ↦ by simpa using (Multiset.mem_filter.mp hα).2),
      hpow_log R_out Inv.inv (fun α hα ↦ by
        rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (Multiset.mem_filter.mp hα).2)]
    dsimp only [c_lead]
    linear_combination Pr.leadingCoeff * (R_out.map fun α ↦ w - α).prod * hprod_in +
      Pr.leadingCoeff * ((R_in.map fun α ↦ (w - α) / (1 - star α * w)).prod *
        (R_in.map fun α ↦ 1 - star α * w).prod) * hprod_out
  have htoep_eq : lowerToeplitzMatrix m (fun w ↦ diskTrigPoly c ((r : ℂ) * w)) =
      lowerToeplitzMatrix m B_r * (lowerToeplitzMatrix m g_r) ^ N := by
    have hB_dc' : DiffContOnCl ℂ B_r (Metric.ball 0 ((1 : NNReal) : ℝ)) := by simpa using hB_dc
    have hg_dc' : DiffContOnCl ℂ g_r (Metric.ball 0 ((1 : NNReal) : ℝ)) := by simpa using hg_dc
    have hB_an : AnalyticAt ℂ B_r 0 :=
      (hB_dc'.hasFPowerSeriesOnBall zero_lt_one).hasFPowerSeriesAt.analyticAt
    have hg_an : AnalyticAt ℂ g_r 0 :=
      (hg_dc'.hasFPowerSeriesOnBall zero_lt_one).hasFPowerSeriesAt.analyticAt
    rw [← lowerToeplitzMatrix_pow m hg_an N, ← lowerToeplitzMatrix_mul m hB_an (hg_an.pow N)]
    ext j k; simp only [lowerToeplitzMatrix_apply]
    split_ifs with hkj
    · simp only [Complex.diskTaylorCoeff_def]; congr 1
      exact Filter.EventuallyEq.iteratedDeriv_eq _ (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
        exact (hfac w (Metric.ball_subset_closedBall hw)).symm)
    · rfl
  have hnorm_g_pow : circleLpPow ((N : ℝ) * p) (fun z ↦ g_r (fourier 1 z)) =
      Complex.diskIntegralMeanLp p r (diskTrigPoly c) ^ p := by
    rw [← circleLpPow_dilate_eq_diskIntegralMeanLp_rpow hp0 (diskTrigPoly c),
      circleLpPow_def, circleLpPow_def]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have hmem : (fourier 1 z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, fourier_apply, Circle.norm_coe]
    have hmod : ‖g_r (fourier 1 z)‖ ^ N = ‖diskTrigPoly c ((r : ℂ) * fourier 1 z)‖ := by
      rw [← hfac (fourier 1 z) hmem]
      calc ‖g_r (fourier 1 z)‖ ^ N
          = 1 * ‖g_r (fourier 1 z) ^ N‖ := by rw [one_mul, norm_pow]
        _ = ‖B_r (fourier 1 z)‖ * ‖g_r (fourier 1 z) ^ N‖ := by rw [hB_norm z]
        _ = ‖B_r (fourier 1 z) * g_r (fourier 1 z) ^ N‖ := (norm_mul _ _).symm
    rw [← hmod, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have hstep_g : Matrix.schattenNorm ((N : ℝ) * p) (lowerToeplitzMatrix m g_r) ^ N ≤
      (m : ℝ) ^ (1 / p) * Complex.diskIntegralMeanLp p r (diskTrigPoly c) := by
    have h1 := schattenNorm_rpow_lowerToeplitzMatrix_le (m := m) hq2 hg_dc
    rw [hnorm_g_pow] at h1
    have h2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _) h1 (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (Matrix.schattenNorm_nonneg _ _),
      show (N : ℝ) * p * (1 / p) = (N : ℝ) by field_simp [hp0.ne'], Real.rpow_natCast,
      Real.mul_rpow (Nat.cast_nonneg m)
        (Real.rpow_nonneg (Complex.diskIntegralMeanLp_nonneg p r _) p),
      ← Real.rpow_mul (Complex.diskIntegralMeanLp_nonneg p r _),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
    exact h2
  rw [htoep_eq]
  calc Matrix.schattenNorm p (lowerToeplitzMatrix m B_r * (lowerToeplitzMatrix m g_r) ^ N)
      ≤ ‖lowerToeplitzMatrix m B_r‖ * Matrix.schattenNorm p ((lowerToeplitzMatrix m g_r) ^ N) :=
        schattenNorm_mul_le_l2_opNorm_mul hp0 _ _
    _ ≤ 1 * Matrix.schattenNorm p ((lowerToeplitzMatrix m g_r) ^ N) :=
        mul_le_mul_of_nonneg_right
          (l2_opNorm_lowerToeplitzMatrix_le_one hB_dc fun z ↦ (hB_norm z).le)
          (Matrix.schattenNorm_nonneg p _)
    _ = Matrix.schattenNorm p ((lowerToeplitzMatrix m g_r) ^ N) := one_mul _
    _ ≤ Matrix.schattenNorm ((N : ℝ) * p) (lowerToeplitzMatrix m g_r) ^ N :=
        schattenNorm_pow_le hp0 _ hN1
    _ ≤ (m : ℝ) ^ (1 / p) * Complex.diskIntegralMeanLp p r (diskTrigPoly c) := hstep_g
    _ ≤ (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) :=
        mul_le_mul_of_nonneg_left
          (diskIntegralMeanLp_diskTrigPoly_le hp0 hr0.le hr1.le hc)
          (Real.rpow_nonneg (Nat.cast_nonneg m) _)

private lemma schattenNorm_lowerToeplitzMatrix_diskTrigPoly_le {p : ℝ} (hp0 : 0 < p) {m : ℕ}
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, 0 ≤ k) :
    Matrix.schattenNorm p (lowerToeplitzMatrix m (diskTrigPoly c)) ≤
      (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) := by
  let P : Polynomial ℂ := ∑ k ∈ c.support, Polynomial.C (c k) * Polynomial.X ^ k.toNat
  by_cases hP0 : P = 0
  · have hzero : diskTrigPoly c = 0 := funext fun w ↦ by
      rw [← diskTrigPoly_eq_poly_eval c w]; change P.eval w = 0; simp [hP0]
    have hmat0 : lowerToeplitzMatrix m (diskTrigPoly c) = 0 := by
      ext j k; simp [lowerToeplitzMatrix_apply, hzero, Complex.diskTaylorCoeff_def]
    rw [hmat0, Matrix.schattenNorm_zero hp0]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (circleLpQuasinorm_nonneg p _)
  · let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hrSeq_pos (n : ℕ) : 0 < rSeq n := by
      dsimp only [rSeq]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hrSeq_lt (n : ℕ) : rSeq n < 1 := by
      dsimp only [rSeq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hrSeq_inj : Function.Injective rSeq := fun n₁ n₂ h ↦ by
      dsimp only [rSeq] at h
      have h2 : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := by
        simpa using congrArg Inv.inv (show (1 : ℝ) / ((n₁ : ℝ) + 2) = 1 / ((n₂ : ℝ) + 2) by
          linarith)
      exact Nat.cast_injective (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
    have hrSeq_tend : Tendsto rSeq atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      simpa only [rSeq, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    let S : Set ℝ := (P.roots.toFinset.image fun α ↦ ‖α‖ : Finset ℝ)
    have hev_notMem : ∀ᶠ n : ℕ in atTop, rSeq n ∉ S := by
      obtain ⟨N₀, hN₀⟩ := (S.toFinite.preimage hrSeq_inj.injOn).bddAbove
      filter_upwards [eventually_gt_atTop N₀] with n hn hmem
      exact not_le_of_gt hn (hN₀ hmem)
    have hcoeff_dil (ρ : ℝ) (d : ℕ) :
        Complex.diskTaylorCoeff (fun w ↦ diskTrigPoly c ((ρ : ℂ) * w)) d =
          c (d : ℤ) * (ρ : ℂ) ^ d := by
      let cρ : ℤ →₀ ℂ := Finsupp.onFinset c.support
        (fun k ↦ c k * (ρ : ℂ) ^ k.toNat)
        (fun k hk ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hk (by simp [h0]))
      have hsub : cρ.support ⊆ c.support := fun k hk ↦ by
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hk) (by simp [cρ, Finsupp.notMem_support_iff.mp hnot])
      have hfun : (fun w ↦ diskTrigPoly c ((ρ : ℂ) * w)) = diskTrigPoly cρ := funext fun w ↦ by
        simp only [diskTrigPoly_apply, Finsupp.sum]
        rw [Finset.sum_subset hsub
          (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_mul])]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [cρ, Finsupp.onFinset_apply, mul_pow]; ring
      rw [hfun, diskTaylorCoeff_diskTrigPoly (fun k hk ↦ hc k (hsub hk)) d]; simp [cρ]
    let Aseq : ℕ → Matrix (Fin m) (Fin m) ℂ :=
      fun n ↦ lowerToeplitzMatrix m (fun w ↦ diskTrigPoly c ((rSeq n : ℂ) * w))
    let A : Matrix (Fin m) (Fin m) ℂ := lowerToeplitzMatrix m (diskTrigPoly c)
    have hA_entry (j k : Fin m) : Tendsto (fun n ↦ Aseq n j k) atTop (𝓝 (A j k)) := by
      simp only [Aseq, A, lowerToeplitzMatrix_apply]
      split_ifs with hkj
      · rw [diskTaylorCoeff_diskTrigPoly hc]; simp_rw [hcoeff_dil]
        simpa using tendsto_const_nhds.mul
          (((Complex.continuous_ofReal.tendsto 1).comp hrSeq_tend).pow ((j : ℕ) - (k : ℕ)))
      · exact tendsto_const_nhds
    let toCLM : (Fin m → Fin m → ℂ) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
      { toFun := fun M ↦ (Matrix.toEuclideanLin (Matrix.of M)).toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by
          ext x i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            add_mul, Finset.sum_add_distrib]
        map_smul' := fun a M ↦ by
          ext x i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            mul_assoc, Finset.mul_sum] }
    have hT_tend : Tendsto (fun n ↦ toCLM (Aseq n)) atTop (𝓝 (toCLM A)) :=
      (toCLM.continuous_of_finiteDimensional.tendsto A).comp
        (tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ hA_entry j k)
    let B : ℝ := (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c)
    have hev_le : ∀ᶠ n : ℕ in atTop, (toCLM (Aseq n)).schattenQuasiGauge p ≤ ENNReal.ofReal B := by
      filter_upwards [hev_notMem] with n hn
      change ((Matrix.toEuclideanLin (Aseq n)).toContinuousLinearMap).schattenQuasiGauge p ≤ _
      rw [schattenQuasiGauge_toEuclideanLin_eq hp0 (Aseq n)]
      refine ENNReal.ofReal_le_ofReal
        (schattenNorm_lowerToeplitzMatrix_dilate_le hp0 hc (hrSeq_pos n) (hrSeq_lt n) ?_)
      intro w hw h0; rw [← diskTrigPoly_eq_poly_eval c] at h0; apply hn
      simp only [S, Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset]
      exact ⟨(rSeq n : ℂ) * w, (Polynomial.mem_roots hP0).mpr h0, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrSeq_pos n).le, hw, mul_one]⟩
    have hlsc : (toCLM A).schattenQuasiGauge p ≤ ENNReal.ofReal B := by
      by_contra hnot
      obtain ⟨n, hn1, hn2⟩ := (hev_le.and (hT_tend.eventually
        (ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge hp0
          (toCLM A) _ (not_le.mp hnot)))).exists
      exact not_lt_of_ge hn1 hn2
    change ((Matrix.toEuclideanLin A).toContinuousLinearMap).schattenQuasiGauge p ≤ _ at hlsc
    rw [schattenQuasiGauge_toEuclideanLin_eq hp0 A] at hlsc
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (circleLpQuasinorm_nonneg p _))).mp hlsc

private lemma schattenNorm_submatrix_revPerm (p : ℝ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.schattenNorm p (A.submatrix Fin.revPerm (Equiv.refl (Fin m))) =
      Matrix.schattenNorm p A := by
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ if i.rev = j then 1 else 0
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single i.rev (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j.rev ≠ i.rev from fun h ↦ hij (Fin.rev_inj.mp h).symm]
  have hUA : U * A = A.submatrix Fin.revPerm (Equiv.refl (Fin m)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fin.revPerm_apply, Equiv.refl_apply,
      U, Matrix.of_apply]
    rw [Finset.sum_eq_single i.rev (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [← hUA]; exact Matrix.schattenNorm_unitary_mul p ⟨U, hU_mem⟩ A

/-- **Sharp polynomial Hankel $\mathbf{S}_p$ bound** ($p > 0$, generalizing $0 < p \le 2$,
$m \ge 1$): for any analytic polynomial $\varphi$ of degree $\le m - 1$,
$\|\Gamma_\varphi\|_{\mathbf{S}_p} \le m^{1/p} \|\varphi\|_{L^p(\mathbb{T})}$. -/
theorem schattenNorm_hankelMatrix_le {p : ℝ} (hp0 : 0 < p) {m : ℕ}
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, k ∈ Set.Icc (0 : ℤ) ((m : ℤ) - 1)) :
    Matrix.schattenNorm p (hankelMatrix m c) ≤
      (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) := by
  let revEquiv : ℤ ≃ ℤ := Equiv.subLeft ((m : ℤ) - 1)
  let cRev : ℤ →₀ ℂ := c.equivMapDomain revEquiv
  have hcRev_apply (r : ℤ) : cRev r = c ((m : ℤ) - 1 - r) := by
    rw [Finsupp.equivMapDomain_apply]; simp [revEquiv, sub_eq_add_neg, add_comm]
  have hcRev_nonneg : ∀ r ∈ cRev.support, 0 ≤ r := fun r hr ↦ by
    rw [Finsupp.mem_support_iff, hcRev_apply, ← Finsupp.mem_support_iff] at hr
    linarith [(hc _ hr).2]
  have htrig_rev : trigPoly cRev = fun z ↦ fourier ((m : ℤ) - 1) z * trigPoly c (-z) := by
    ext z
    rw [trigPoly_apply, trigPoly_apply]
    simp only [cRev, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.mapDomain_support
      (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_mul]),
      Finset.sum_image (f := fun k ↦ (Finsupp.mapDomain (revEquiv : ℤ → ℤ) c) k * fourier k z)
        fun a _ b _ h ↦ revEquiv.injective h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
      revEquiv.symm_apply_apply]
    have hfour : fourier (revEquiv k) z = fourier ((m : ℤ) - 1) z * fourier k (-z) := by
      simp only [revEquiv, Equiv.subLeft_apply, sub_eq_add_neg, fourier_add]
      congr 1; simp [fourier_apply, neg_smul, smul_neg]
    rw [hfour]; ring
  have hnorm_rev : circleLpQuasinorm p (trigPoly cRev) = circleLpQuasinorm p (trigPoly c) := by
    rw [htrig_rev, circleLpQuasinorm_fourier_mul, circleLpQuasinorm_comp_neg]
  have hmat_rev : (hankelMatrix m c).submatrix Fin.revPerm (Equiv.refl (Fin m)) =
      lowerToeplitzMatrix m (diskTrigPoly cRev) := by
    ext j k
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Equiv.refl_apply, hankelMatrix_apply,
      lowerToeplitzMatrix_apply]
    have hjlt : (j : ℕ) < m := j.isLt; have hklt : (k : ℕ) < m := k.isLt
    by_cases hkj : (k : ℕ) ≤ (j : ℕ)
    · simp only [hkj, ↓reduceIte]
      rw [diskTaylorCoeff_diskTrigPoly hcRev_nonneg, hcRev_apply]
      congr 1; simp only [Fin.val_rev]; omega
    · simp only [hkj, ↓reduceIte]
      by_contra hne
      have hmem := hc _ (Finsupp.mem_support_iff.mpr hne)
      have hge : (m : ℤ) ≤ ((j.rev : ℕ) : ℤ) + ((k : ℕ) : ℤ) := by
        rw [Fin.val_rev]; omega
      linarith [hmem.2]
  rw [← schattenNorm_submatrix_revPerm p (hankelMatrix m c), hmat_rev, ← hnorm_rev]
  exact schattenNorm_lowerToeplitzMatrix_diskTrigPoly_le hp0 hcRev_nonneg

/-- **Equation `(4.1)` (`\label{dlya_polinomov}`)**: for $0 < p \le 1$, $m \in \mathbb{N}$
(generalizing $m \ge 1$), and an analytic polynomial $\varphi$ of degree $\le m - 1$,
$\|\Gamma_\varphi\|_{\mathbf{S}_p} \le 2^{1/p - 1} m^{1/p} \|\varphi\|_{L^p(\mathbb{T})}$. -/
theorem schattenNorm_hankelMatrix_le_two_rpow_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {m : ℕ} {c : ℤ →₀ ℂ}
    (hc : ∀ k ∈ c.support, k ∈ Set.Icc (0 : ℤ) ((m : ℤ) - 1)) :
    Matrix.schattenNorm p (hankelMatrix m c) ≤
      (2 : ℝ) ^ (1 / p - 1) * (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr (one_le_one_div hp0 hp1))
  calc Matrix.schattenNorm p (hankelMatrix m c)
      ≤ (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) :=
        schattenNorm_hankelMatrix_le hp0 hc
    _ ≤ (2 : ℝ) ^ (1 / p - 1) * ((m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c)) :=
        le_mul_of_one_le_left
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (circleLpQuasinorm_nonneg p _)) h1
    _ = (2 : ℝ) ^ (1 / p - 1) * (m : ℝ) ^ (1 / p) * circleLpQuasinorm p (trigPoly c) := by ring

end PolynomialHankelUpperBound

end
end
end Papers.arxiv_2402_08045
