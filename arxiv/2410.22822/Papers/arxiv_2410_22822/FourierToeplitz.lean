module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "The Reconstruction of the Space-Dependent Thermal Conductivity from Sparse
   Temperature Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# 1D Fourier–Toeplitz Formulation, Kernel of `D`, and Canonical Profiles

This module formalizes Section 3.1 ("Initial Condition and External Heat Source") of Yu, Lan,
Lee, and Mahalov (`arXiv:2410.22822`), expressing the 1D periodic parabolic PDE
`u_t - ∂_x (a(x) ∂_x u) = f(t, x)` on `𝕋 = AddCircle (1 : ℝ)` in Fourier frequency space:

1. **Quotient lift & Fourier coefficients on `AddCircle (1 : ℝ)`**: `circleLift` descends
   `1`-periodic functions `ℝ → ℂ` to `AddCircle (1 : ℝ) → ℂ`, with spatial differentiation
   law `fourierCoeff_circleLift_deriv` (`∂_x ↔ 2π i n`) and finite trigonometric-polynomial
   multiplication law `fourierCoeff_mul_trigPoly`.
2. **Fourier–Toeplitz ODE system**: defines the diagonal frequency multiplier `freqDiagOp` (`D`)
   and bi-infinite Toeplitz convolution `toeplitzOp` (`â(Z)`), proving `fourier_toeplitz_ode_1d`:
   `d/dt û_n(t) = -4π² (D â(Z) D û(t))_n + f̂_n(t)`.
3. **Kernel of `D` and spatially constant heat sources**: `ker_freqDiagOp_eq_zero_mode` shows
   `ker(D) = span{e_0}`, and `fourierCoeff_const_source` shows spatially constant heat sources
   excite only the zero frequency mode.
4. **Canonical initial conditions and heat sources**: defines `initCond1D`, `initCond2D`,
   `heatSource1D`, and `heatSource2D`, proving periodicity, non-constancy (`initCond1D_not_const`,
   `initCond2D_not_const`), and the exact Fourier decomposition
   `û(0) = -(i/2)(e_1 - e_{-1})` (`fourierCoeff_initCond1D`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22822

open MeasureTheory Complex Real

/-! ### 1. Quotient Lift and Fourier Coefficients on `AddCircle (1 : ℝ)` -/

private lemma periodic_add_nat {g : ℝ → ℂ} (hg : ∀ x : ℝ, g (x + 1) = g x) (n : ℕ) (x : ℝ) :
    g (x + n) = g x := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, hg, ih]

private lemma periodic_add_int {g : ℝ → ℂ} (hg : ∀ x : ℝ, g (x + 1) = g x) (n : ℤ) (x : ℝ) :
    g (x + n) = g x := by
  cases n with
  | ofNat k => simpa using periodic_add_nat hg k x
  | negSucc k =>
    have h1 := periodic_add_nat hg (k + 1) (x + Int.negSucc k)
    have h2 : x + (Int.negSucc k : ℝ) + ((k + 1 : ℕ) : ℝ) = x := by
      push_cast
      ring
    rw [h2] at h1
    exact h1.symm

/-- Canonical descent of a `1`-periodic function `g : ℝ → ℂ` to `AddCircle (1 : ℝ) → ℂ`. -/
@[expose] def circleLift (g : ℝ → ℂ) (hg : ∀ x : ℝ, g (x + 1) = g x) : AddCircle (1 : ℝ) → ℂ :=
  fun q ↦ Quotient.liftOn' q g fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨n, hn⟩ := hab
    have hba : a = b + ((-n : ℤ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn
      push_cast
      linarith
    rw [hba]
    exact periodic_add_int hg (-n) b

/-- Evaluation of `circleLift` on canonical quotient representatives. -/
@[simp]
theorem circleLift_coe (g : ℝ → ℂ) (hg : ∀ x : ℝ, g (x + 1) = g x) (x : ℝ) :
    circleLift g hg (x : AddCircle (1 : ℝ)) = g x :=
  rfl

/-- Interval-integral formula on `[0, 1]` for the `n`-th Fourier coefficient of
`circleLift g hg`. -/
theorem fourierCoeff_circleLift_eq_integral
    (g : ℝ → ℂ) (hg : ∀ x : ℝ, g (x + 1) = g x) (n : ℤ) :
    fourierCoeff (circleLift g hg) n =
      ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 : ℝ)) * g x := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp [circleLift_coe]

/-- Spatial differentiation in Fourier space on `AddCircle (1 : ℝ)`:
`fourierCoeff (circleLift (deriv g) hg') n = 2π i n * fourierCoeff (circleLift g hg) n`. -/
theorem fourierCoeff_circleLift_deriv
    {g : ℝ → ℂ} (hg : ∀ x : ℝ, g (x + 1) = g x) (hg' : ∀ x : ℝ, deriv g (x + 1) = deriv g x)
    (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g)) (n : ℤ) :
    fourierCoeff (circleLift (deriv g) hg') n =
      2 * Real.pi * Complex.I * (n : ℂ) * fourierCoeff (circleLift g hg) n := by
  rw [fourierCoeff_circleLift_eq_integral, fourierCoeff_circleLift_eq_integral]
  have hu_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ fourier (-n) (y : AddCircle (1 : ℝ)))
        (-2 * Real.pi * Complex.I * (n : ℂ) * fourier (-n) (x : AddCircle (1 : ℝ))) x := by
    intro x _
    simpa [div_one] using hasDerivAt_fourier_neg (T := (1 : ℝ)) n x
  have hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (deriv g x) x :=
    fun x _ ↦ (hg_diff x).hasDerivAt
  have hu'_int : IntervalIntegrable
      (fun x : ℝ ↦ -2 * Real.pi * Complex.I * (n : ℂ) * fourier (-n) (x : AddCircle (1 : ℝ)))
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1))
  have hv'_int : IntervalIntegrable (deriv g) volume 0 1 :=
    hg'_cont.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (A := ℂ) (a := 0) (b := 1)
    (u := fun y : ℝ ↦ fourier (-n) (y : AddCircle (1 : ℝ))) (v := g)
    (u' := fun x : ℝ ↦ -2 * Real.pi * Complex.I * (n : ℂ) * fourier (-n) (x : AddCircle (1 : ℝ)))
    (v' := deriv g) hu_deriv hv_deriv hu'_int hv'_int
  have hper1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq_iff_sub_mem, sub_zero]
    exact AddSubgroup.mem_zmultiples (1 : ℝ)
  have hg10 : g 1 = g 0 := by simpa using hg 0
  rw [hibp, hper1, hg10, sub_self, zero_sub]
  have heq :
      (fun x : ℝ ↦
        (-2 * Real.pi * Complex.I * (n : ℂ) * fourier (-n) (x : AddCircle (1 : ℝ))) * g x) =
      fun x : ℝ ↦
        (-2 * Real.pi * Complex.I * (n : ℂ)) * (fourier (-n) (x : AddCircle (1 : ℝ)) * g x) :=
    funext fun _ ↦ mul_assoc _ _ _
  have hpull :
      (∫ x in (0 : ℝ)..1,
        (-2 * Real.pi * Complex.I * (n : ℂ) * fourier (-n) (x : AddCircle (1 : ℝ))) * g x) =
      (-2 * Real.pi * Complex.I * (n : ℂ)) *
        ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 : ℝ)) * g x := by
    rw [heq]
    exact intervalIntegral.integral_const_mul
      (-2 * Real.pi * Complex.I * (n : ℂ))
      (fun x : ℝ ↦ fourier (-n) (x : AddCircle (1 : ℝ)) * g x)
  rw [hpull]
  ring

private lemma fourierCoeff_fourier_mul {w : AddCircle (1 : ℝ) → ℂ} (k n : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ fourier k x * w x) n = fourierCoeff w (n - k) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeff_eq_intervalIntegral _ (n - k) 0]
  simp only [one_div, inv_one, zero_add, one_smul, smul_eq_mul]
  congr 1 with x
  rw [← mul_assoc, ← fourier_add, neg_sub, sub_eq_neg_add]

/-- Multiplication by a finite trigonometric polynomial on `AddCircle (1 : ℝ)` acts as discrete
Toeplitz convolution in Fourier frequency space. -/
theorem fourierCoeff_mul_trigPoly
    (s : Finset ℤ) (c : ℤ → ℂ) {w : AddCircle (1 : ℝ) → ℂ}
    (hw : Integrable w AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ (∑ k ∈ s, c k * fourier k x) * w x) n =
      ∑ k ∈ s, c k * fourierCoeff w (n - k) := by
  have hfun : (fun x : AddCircle (1 : ℝ) ↦ (∑ k ∈ s, c k * fourier k x) * w x) =
      ∑ k ∈ s, fun x : AddCircle (1 : ℝ) ↦ c k * (fourier k x * w x) := by
    ext x
    simp only [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hfun, fourierCoeff.sum (T := (1 : ℝ)) (E := ℂ) s
    (fun k (x : AddCircle (1 : ℝ)) ↦ c k * (fourier k x * w x))]
  · simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCoeff.const_mul, fourierCoeff_fourier_mul]
  · intro k _
    have hk : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier k x * w x)
        AddCircle.haarAddCircle := by
      simpa [smul_eq_mul] using hw.fourier_smul k
    exact hk.const_mul (c k)

/-- The `m`-th Fourier coefficient of a finite trigonometric polynomial `∑ k ∈ s, c k * e_k`. -/
theorem fourierCoeff_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) (m : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ ∑ k ∈ s, c k * fourier k x) m =
      if m ∈ s then c m else 0 := by
  have hfun : (fun x : AddCircle (1 : ℝ) ↦ ∑ k ∈ s, c k * fourier k x) =
      ∑ k ∈ s, fun x : AddCircle (1 : ℝ) ↦ c k * fourier k x := by
    ext x
    simp
  rw [hfun, fourierCoeff.sum (T := (1 : ℝ)) (E := ℂ) s
    (fun k (x : AddCircle (1 : ℝ)) ↦ c k * fourier k x)]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier (T := (1 : ℝ)),
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq s m c
  · intro k _
    exact ((continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-! ### 2. Fourier–Toeplitz Evolution System (`\eqref{eqn:forward-Fourier-diff}`) -/

/-- Diagonal frequency differentiation operator `(D c)_n = n * c_n` on `ℤ → ℂ`. -/
@[expose] def freqDiagOp (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  (n : ℂ) * c n

/-- Unapplied definitional equation for `freqDiagOp`. -/
theorem freqDiagOp_def (c : ℤ → ℂ) :
    freqDiagOp c = fun n : ℤ ↦ (n : ℂ) * c n :=
  rfl

/-- Pointwise evaluation of `freqDiagOp`. -/
@[simp]
theorem freqDiagOp_apply (c : ℤ → ℂ) (n : ℤ) :
    freqDiagOp c n = (n : ℂ) * c n :=
  rfl

/-- Truncated/finite-window Toeplitz convolution operator `(â(Z) c)_n = ∑_{m ∈ s} â(n - m) c_m`. -/
@[expose] def toeplitzOp (ahat c : ℤ → ℂ) (s : Finset ℤ) (n : ℤ) : ℂ :=
  ∑ m ∈ s, ahat (n - m) * c m

/-- Unapplied definitional equation for `toeplitzOp`. -/
theorem toeplitzOp_def (ahat c : ℤ → ℂ) (s : Finset ℤ) :
    toeplitzOp ahat c s = fun n ↦ ∑ m ∈ s, ahat (n - m) * c m :=
  rfl

/-- Pointwise evaluation of `toeplitzOp`. -/
@[simp]
theorem toeplitzOp_apply (ahat c : ℤ → ℂ) (s : Finset ℤ) (n : ℤ) :
    toeplitzOp ahat c s n = ∑ m ∈ s, ahat (n - m) * c m :=
  rfl

private lemma hasDerivAt_fourierCoeff_circleLift
    {u : ℝ → ℝ → ℂ} (hu_per : ∀ r x : ℝ, u r (x + 1) = u r x)
    (hu_t_per : ∀ r x : ℝ, deriv (fun s ↦ u s (x + 1)) r = deriv (fun s ↦ u s x) r)
    (hu_smooth : ContDiff ℝ 2 (Function.uncurry u)) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun r ↦ fourierCoeff (circleLift (u r) (hu_per r)) n)
      (fourierCoeff (circleLift (fun x ↦ deriv (fun s ↦ u s x) t) (hu_t_per t)) n) t := by
  let F : ℝ → ℝ → ℂ := fun r x ↦ fourier (-n) (x : AddCircle (1 : ℝ)) * u r x
  have hF_smooth : ContDiff ℝ 1 (Function.uncurry F) := by
    have hfour : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fourier (-n) (p.2 : AddCircle (1 : ℝ))) := by
      have h1 : (fun p : ℝ × ℝ ↦ fourier (-n) (p.2 : AddCircle (1 : ℝ))) =
          fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * p.2) := by
        ext p
        simpa [div_one] using fourier_coe_apply (T := (1 : ℝ)) (n := -n) (x := p.2)
      rw [h1]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
    exact hfour.mul (hu_smooth.of_le one_le_two)
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := 0) (b := 1)
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ nhds t) hF_smooth.contDiffOn
  have hderiv := hfd.hasDerivAt
  have hfun_eq : (fun r ↦ ∫ x in (0 : ℝ)..1, F r x) =
      fun r ↦ fourierCoeff (circleLift (u r) (hu_per r)) n := by
    ext r
    exact (fourierCoeff_circleLift_eq_integral (u r) (hu_per r) n).symm
  have hval_eq :
      ((∫ x in (0 : ℝ)..1, fderiv ℝ (fun r ↦ F r x) t) 1) =
        fourierCoeff (circleLift (fun x ↦ deriv (fun s ↦ u s x) t) (hu_t_per t)) n := by
    have hclm : ((∫ x in (0 : ℝ)..1, fderiv ℝ (fun r ↦ F r x) t) 1) =
        ∫ x in (0 : ℝ)..1, (fderiv ℝ (fun r ↦ F r x) t) 1 := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      have hint_fderiv : IntegrableOn (fun x : ℝ ↦ fderiv ℝ (fun r ↦ F r x) t)
          (Set.Ioc 0 1) volume := by
        have hcont_un : Continuous (fun x : ℝ ↦ fderiv ℝ (Function.uncurry F) (t, x)) :=
          (hF_smooth.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
        have heq_fderiv : (fun x : ℝ ↦ fderiv ℝ (fun r ↦ F r x) t) =
            fun x : ℝ ↦ (fderiv ℝ (Function.uncurry F) (t, x)).comp
              ((ContinuousLinearMap.id ℝ ℝ).prod 0) := by
          ext x
          have hpair : HasFDerivAt (fun r : ℝ ↦ (r, x))
              ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
            (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)
          have hun_fderiv : HasFDerivAt (Function.uncurry F)
              (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
            (hF_smooth.differentiable one_ne_zero (t, x)).hasFDerivAt
          have hcomp_F : HasFDerivAt (Function.uncurry F ∘ fun r : ℝ ↦ (r, x))
              ((fderiv ℝ (Function.uncurry F) (t, x)).comp
                ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
            hun_fderiv.comp t hpair
          exact congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hcomp_F.fderiv
        rw [heq_fderiv]
        exact (hcont_un.clm_comp continuous_const).integrableOn_Ioc
      exact ContinuousLinearMap.integral_apply hint_fderiv (1 : ℝ)
    rw [hclm, fourierCoeff_circleLift_eq_integral]
    congr 1 with x
    have hu_x_diff : DifferentiableAt ℝ (fun r ↦ u r x) t := by
      have hcomp : ContDiff ℝ 2 (fun r ↦ u r x) :=
        hu_smooth.comp (contDiff_id.prodMk contDiff_const)
      exact hcomp.differentiable two_ne_zero t
    have hF_x : HasDerivAt (fun r ↦ F r x)
        (fourier (-n) (x : AddCircle (1 : ℝ)) * deriv (fun s ↦ u s x) t) t :=
      hu_x_diff.hasDerivAt.const_mul _
    rw [hF_x.hasFDerivAt.fderiv]
    simp
  rw [← hfun_eq, ← hval_eq]
  exact hderiv

/-- **Fourier–Toeplitz ODE system** (`\eqref{eqn:forward-Fourier-diff}`):
when smooth `1`-periodic functions `a, u, f` satisfy the 1D periodic diffusion PDE
`∂_t u(t, x) - ∂_x (a(x) ∂_x u(t, x)) = f(t, x)` and `a` has finite Fourier support `s_a`
(so shifted frequencies `n - k` for `k ∈ s_a` lie in `s`), the Fourier coefficients `û_n(t)`
evolve according to `d/dt û_n(t) = -4π² (D â(Z) D û(t))_n + f̂_n(t)`. -/
theorem fourier_toeplitz_ode_1d
    {a : ℝ → ℂ} {u f : ℝ → ℝ → ℂ}
    (ha_per : ∀ x : ℝ, a (x + 1) = a x)
    (hu_per : ∀ r x : ℝ, u r (x + 1) = u r x)
    (hf_per : ∀ r x : ℝ, f r (x + 1) = f r x)
    (ha_smooth : ContDiff ℝ 2 a)
    (hu_smooth : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t x : ℝ, deriv (fun r ↦ u r x) t - deriv (fun y ↦ a y * deriv (u t) y) x = f t x)
    (s_a s : Finset ℤ)
    (ha_trig : ∀ x : AddCircle (1 : ℝ),
      circleLift a ha_per x = ∑ k ∈ s_a, fourierCoeff (circleLift a ha_per) k * fourier k x)
    (n : ℤ) (hs : ∀ k ∈ s_a, n - k ∈ s) (t : ℝ) :
    deriv (fun r ↦ fourierCoeff (circleLift (u r) (hu_per r)) n) t =
      -4 * (Real.pi : ℂ) ^ 2 *
        freqDiagOp
          (toeplitzOp (fourierCoeff (circleLift a ha_per))
            (fun m ↦ freqDiagOp (fourierCoeff (circleLift (u t) (hu_per t))) m) s) n +
        fourierCoeff (circleLift (f t) (hf_per t)) n := by
  have hu_t_per : ∀ r x : ℝ, deriv (fun q ↦ u q (x + 1)) r = deriv (fun q ↦ u q x) r := by
    intro r x
    have hfun : (fun q ↦ u q (x + 1)) = fun q ↦ u q x := funext fun q ↦ hu_per q x
    rw [hfun]
  have hdt := (hasDerivAt_fourierCoeff_circleLift hu_per hu_t_per hu_smooth n t).deriv
  have hu_x_per : ∀ x : ℝ, deriv (u t) (x + 1) = deriv (u t) x := by
    intro x
    have hfun : (fun y ↦ u t (y + 1)) = u t := funext fun y ↦ hu_per t y
    have hchain : deriv (fun y ↦ u t (y + 1)) x = deriv (u t) (x + 1) := by
      simpa using (deriv_comp_add_const (u t) 1 x)
    rw [← hchain, hfun]
  have hprod_per : ∀ x : ℝ, a (x + 1) * deriv (u t) (x + 1) = a x * deriv (u t) x := by
    intro x
    rw [ha_per, hu_x_per]
  have hflux_per : ∀ x : ℝ,
      deriv (fun y ↦ a y * deriv (u t) y) (x + 1) = deriv (fun y ↦ a y * deriv (u t) y) x := by
    intro x
    have hfun : (fun y ↦ a (y + 1) * deriv (u t) (y + 1)) = fun y ↦ a y * deriv (u t) y :=
      funext hprod_per
    have hchain : deriv (fun y ↦ a (y + 1) * deriv (u t) (y + 1)) x =
        deriv (fun y ↦ a y * deriv (u t) y) (x + 1) := by
      simpa using (deriv_comp_add_const (fun y ↦ a y * deriv (u t) y) 1 x)
    rw [← hchain, hfun]
  have hut_eq : circleLift (fun x ↦ deriv (fun r ↦ u r x) t) (hu_t_per t) =
      circleLift (deriv (fun y ↦ a y * deriv (u t) y)) hflux_per +
        circleLift (f t) (hf_per t) := by
    ext q
    refine Quotient.inductionOn' q fun x ↦ ?_
    simp only [circleLift_coe, Pi.add_apply]
    rw [add_comm]
    exact eq_add_of_sub_eq (hpde t x)
  have hu_t_smooth : ContDiff ℝ 2 (u t) :=
    hu_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hflux_smooth : ContDiff ℝ 1 (fun y ↦ a y * deriv (u t) y) :=
    (ha_smooth.of_le one_le_two).mul hu_t_smooth.deriv'
  have hint_flux : Integrable (circleLift (deriv (fun y ↦ a y * deriv (u t) y)) hflux_per)
      AddCircle.haarAddCircle := by
    have hcont : Continuous (circleLift (deriv (fun y ↦ a y * deriv (u t) y)) hflux_per) := by
      rw [continuous_coinduced_dom]
      exact hflux_smooth.continuous_deriv_one
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_f : Integrable (circleLift (f t) (hf_per t)) AddCircle.haarAddCircle := by
    have hcont : Continuous (circleLift (f t) (hf_per t)) := by
      rw [continuous_coinduced_dom]
      change Continuous (circleLift (f t) (hf_per t) ∘ fun x : ℝ ↦ (x : AddCircle (1 : ℝ)))
      have hcomp : circleLift (f t) (hf_per t) ∘ (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) = f t :=
        funext fun _ ↦ rfl
      have hf_eq : f t = fun x ↦ deriv (fun r ↦ u r x) t - deriv (fun y ↦ a y * deriv (u t) y) x :=
        funext fun x ↦ (hpde t x).symm
      rw [hcomp, hf_eq]
      have hut_cont : Continuous (fun x ↦ deriv (fun r ↦ u r x) t) := by
        have h1 : (fun x ↦ deriv (fun r ↦ u r x) t) =
            fun x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
          ext x
          have hpair : HasFDerivAt (fun r : ℝ ↦ (r, x))
              ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
            (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)
          have hcomp2 : HasFDerivAt (Function.uncurry u ∘ fun r : ℝ ↦ (r, x))
              ((fderiv ℝ (Function.uncurry u) (t, x)).comp
                ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
            (hu_smooth.differentiable two_ne_zero (t, x)).hasFDerivAt.comp t hpair
          have heval : deriv (fun r ↦ u r x) t =
              (((fderiv ℝ (Function.uncurry u) (t, x)).comp
                ((ContinuousLinearMap.id ℝ ℝ).prod 0)) 1) :=
            hcomp2.hasDerivAt.deriv
          rw [heval]
          rfl
        rw [h1]
        exact ((hu_smooth.continuous_fderiv two_ne_zero).comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const
      exact hut_cont.sub hflux_smooth.continuous_deriv_one
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hdt, hut_eq, fourierCoeff.add hint_flux hint_f, Pi.add_apply]
  congr 1
  rw [fourierCoeff_circleLift_deriv hprod_per hflux_per
    (hflux_smooth.differentiable one_ne_zero) hflux_smooth.continuous_deriv_one n]
  have hprod_lift : circleLift (fun y ↦ a y * deriv (u t) y) hprod_per =
      fun q ↦ circleLift a ha_per q * circleLift (deriv (u t)) hu_x_per q := by
    ext q
    refine Quotient.inductionOn' q fun x ↦ rfl
  have hux_int : Integrable (circleLift (deriv (u t)) hu_x_per) AddCircle.haarAddCircle := by
    have hcont : Continuous (circleLift (deriv (u t)) hu_x_per) := by
      rw [continuous_coinduced_dom]
      exact (hu_t_smooth.continuous_deriv one_le_two)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hprod_lift]
  have htrig_eq :
      (fun q ↦ circleLift a ha_per q * circleLift (deriv (u t)) hu_x_per q) =
        fun q ↦ (∑ k ∈ s_a, fourierCoeff (circleLift a ha_per) k * fourier k q) *
          circleLift (deriv (u t)) hu_x_per q := by
    ext q
    rw [ha_trig q]
  rw [htrig_eq, fourierCoeff_mul_trigPoly s_a _ hux_int n]
  have hbij :
      (∑ k ∈ s_a, fourierCoeff (circleLift a ha_per) k *
        fourierCoeff (circleLift (deriv (u t)) hu_x_per) (n - k)) =
      toeplitzOp (fourierCoeff (circleLift a ha_per))
        (fourierCoeff (circleLift (deriv (u t)) hu_x_per)) s n := by
    rw [toeplitzOp_apply]
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk _
      exact hs k hk
    · intro k₁ _ _ k₂ _ _ h
      exact sub_right_inj.mp h
    · intro m hm hne
      have ha_nm : fourierCoeff (circleLift a ha_per) (n - m) ≠ 0 := left_ne_zero_of_mul hne
      have ha_trig_fun : circleLift a ha_per =
          fun q ↦ ∑ k ∈ s_a, fourierCoeff (circleLift a ha_per) k * fourier k q :=
        funext ha_trig
      rw [ha_trig_fun, fourierCoeff_trigPoly] at ha_nm
      have hnm_mem : n - m ∈ s_a := by
        by_contra hnot
        simp [hnot] at ha_nm
      refine ⟨n - m, hnm_mem, ?_, sub_sub_cancel n m⟩
      rw [sub_sub_cancel]
      exact hne
    · intro k _ _
      rw [sub_sub_cancel]
  rw [hbij]
  have hux_coeff : ∀ m : ℤ,
      fourierCoeff (circleLift (deriv (u t)) hu_x_per) m =
        2 * Real.pi * Complex.I *
          freqDiagOp (fourierCoeff (circleLift (u t) (hu_per t))) m := by
    intro m
    rw [fourierCoeff_circleLift_deriv (hu_per t) hu_x_per
      (hu_t_smooth.differentiable two_ne_zero) (hu_t_smooth.continuous_deriv one_le_two) m,
      freqDiagOp_apply]
    ring
  simp_rw [toeplitzOp_apply, hux_coeff, freqDiagOp_apply]
  have hpull_sum :
      (∑ m ∈ s, fourierCoeff (circleLift a ha_per) (n - m) *
        (2 * Real.pi * Complex.I * ((m : ℂ) * fourierCoeff (circleLift (u t) (hu_per t)) m))) =
      2 * Real.pi * Complex.I *
        ∑ m ∈ s, fourierCoeff (circleLift a ha_per) (n - m) *
          ((m : ℂ) * fourierCoeff (circleLift (u t) (hu_per t)) m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hpull_sum]
  have hpi_sq : (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I) = -4 * (Real.pi : ℂ) ^ 2 := by
    calc
      (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I)
          = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -4 * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  calc
    2 * Real.pi * Complex.I * (n : ℂ) *
        (2 * Real.pi * Complex.I *
          ∑ m ∈ s, fourierCoeff (circleLift a ha_per) (n - m) *
            ((m : ℂ) * fourierCoeff (circleLift (u t) (hu_per t)) m))
      = ((2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I)) *
          ((n : ℂ) * ∑ m ∈ s, fourierCoeff (circleLift a ha_per) (n - m) *
            ((m : ℂ) * fourierCoeff (circleLift (u t) (hu_per t)) m)) := by ring
    _ = -4 * (Real.pi : ℂ) ^ 2 *
          ((n : ℂ) * ∑ m ∈ s, fourierCoeff (circleLift a ha_per) (n - m) *
            ((m : ℂ) * fourierCoeff (circleLift (u t) (hu_per t)) m)) := by rw [hpi_sq]

/-! ### 3. Kernel of `D` and Spatially Constant Heat Sources -/

/-- **Kernel of `D`**: `freqDiagOp c = 0` iff `c n = 0` for all `n ≠ 0`, i.e.
`ker(D) = span{e_0}` in frequency space. -/
theorem ker_freqDiagOp_eq_zero_mode (c : ℤ → ℂ) :
    freqDiagOp c = 0 ↔ ∀ n : ℤ, n ≠ 0 → c n = 0 := by
  rw [funext_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · have h0 := h n
    simp only [freqDiagOp_apply, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero] at h0
    exact h0.resolve_left hn
  · by_cases hn : n = 0
    · simp [freqDiagOp_apply, hn]
    · simp [freqDiagOp_apply, h n hn]

/-- Equivalent single-mode form of `ker_freqDiagOp_eq_zero_mode`:
`freqDiagOp c = 0 ↔ c = Pi.single 0 (c 0)`. -/
theorem ker_freqDiagOp_iff_single_zero (c : ℤ → ℂ) :
    freqDiagOp c = 0 ↔ c = Pi.single 0 (c 0) := by
  rw [ker_freqDiagOp_eq_zero_mode, funext_iff]
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, h n hn]
  · have h0 := h n
    simpa [hn] using h0

/-- A spatially constant heat source `f(t, x) = φ(t)` has vanishing Fourier coefficients
at all nonzero frequencies `n ≠ 0` and equals `φ(t)` at mode `n = 0`. -/
theorem fourierCoeff_const_source (φ : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    fourierCoeff (circleLift (fun _ : ℝ ↦ (φ t : ℂ)) (fun _ ↦ rfl)) n =
      if n = 0 then (φ t : ℂ) else 0 := by
  have h : circleLift (fun _ : ℝ ↦ (φ t : ℂ)) (fun _ ↦ rfl) =
      fun _ : AddCircle (1 : ℝ) ↦ (φ t : ℂ) := by
    ext q
    refine Quotient.inductionOn' q fun _ ↦ rfl
  rw [h, fourierCoeff_const]
  simp [Pi.single_apply]

/-! ### 4. Canonical Initial Conditions and External Heat Sources -/

/-- Canonical 1D initial temperature profile `u(0, x) = sin(2π x)` on `𝕋`. -/
@[expose] def initCond1D (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x)

/-- Unapplied definitional equation for `initCond1D`. -/
theorem initCond1D_def :
    initCond1D = fun x ↦ Real.sin (2 * Real.pi * x) :=
  rfl

/-- Pointwise evaluation of `initCond1D`. -/
@[simp]
theorem initCond1D_apply (x : ℝ) :
    initCond1D x = Real.sin (2 * Real.pi * x) :=
  rfl

/-- `initCond1D` is `1`-periodic. -/
theorem initCond1D_periodic (x : ℝ) :
    initCond1D (x + 1) = initCond1D x := by
  simp only [initCond1D_apply]
  have h : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

/-- `initCond1D` is not spatially constant, avoiding the non-recoverability regime. -/
theorem initCond1D_not_const :
    ¬ ∀ x y : ℝ, initCond1D x = initCond1D y := by
  intro hconst
  have h := hconst 0 (1 / 4)
  simp only [initCond1D_apply, mul_zero, Real.sin_zero] at h
  have hpi2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [hpi2, Real.sin_pi_div_two] at h
  exact zero_ne_one h

private lemma circleLift_initCond1D_eq :
    circleLift (fun x ↦ (initCond1D x : ℂ))
      (fun x ↦ congrArg Complex.ofReal (initCond1D_periodic x)) =
    fun q : AddCircle (1 : ℝ) ↦
      (-Complex.I / 2) * fourier 1 q + (Complex.I / 2) * fourier (-1) q := by
  ext q
  refine Quotient.inductionOn' q fun x ↦ ?_
  simp only [circleLift_coe, initCond1D_apply, Complex.ofReal_sin, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  change (Complex.exp (-(2 * Real.pi * x) * Complex.I) -
    Complex.exp ((2 * Real.pi * x) * Complex.I)) * Complex.I / 2 =
    (-Complex.I / 2) * fourier 1 (Quotient.mk'' x) +
      (Complex.I / 2) * fourier (-1) (Quotient.mk'' x)
  have hf1 : fourier (1 : ℤ) (Quotient.mk'' x : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * x * Complex.I) := by
    simpa [div_one, mul_assoc, mul_comm, mul_left_comm] using
      fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := x)
  have hfm1 : fourier (-1 : ℤ) (Quotient.mk'' x : AddCircle (1 : ℝ)) =
      Complex.exp (-(2 * Real.pi * x * Complex.I)) := by
    simpa [div_one, mul_assoc, mul_comm, mul_left_comm] using
      fourier_coe_apply (T := (1 : ℝ)) (n := (-1 : ℤ)) (x := x)
  rw [hf1, hfm1]
  ring_nf

/-- **Fourier coefficients of `initCond1D`**:
`û(0) = -(i/2)(e_1 - e_{-1})`, i.e., mode `1` has coefficient `-i/2`, mode `-1` has
coefficient `i/2`, and all other modes vanish. -/
theorem fourierCoeff_initCond1D :
    fourierCoeff (circleLift (fun x ↦ (initCond1D x : ℂ))
      (fun x ↦ congrArg Complex.ofReal (initCond1D_periodic x))) 1 = -Complex.I / 2 ∧
    fourierCoeff (circleLift (fun x ↦ (initCond1D x : ℂ))
      (fun x ↦ congrArg Complex.ofReal (initCond1D_periodic x))) (-1) = Complex.I / 2 ∧
    ∀ n : ℤ, n ≠ 1 → n ≠ -1 →
      fourierCoeff (circleLift (fun x ↦ (initCond1D x : ℂ))
        (fun x ↦ congrArg Complex.ofReal (initCond1D_periodic x))) n = 0 := by
  have hall : ∀ n : ℤ,
      fourierCoeff (circleLift (fun x ↦ (initCond1D x : ℂ))
        (fun x ↦ congrArg Complex.ofReal (initCond1D_periodic x))) n =
      (-Complex.I / 2) * (if n = 1 then 1 else 0) +
        (Complex.I / 2) * (if n = -1 then 1 else 0) := by
    intro n
    rw [circleLift_initCond1D_eq]
    have h1 : Integrable (fun q : AddCircle (1 : ℝ) ↦ (-Complex.I / 2) * fourier 1 q)
        AddCircle.haarAddCircle :=
      (continuous_const.mul (fourier 1).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun q : AddCircle (1 : ℝ) ↦ (Complex.I / 2) * fourier (-1) q)
        AddCircle.haarAddCircle :=
      (continuous_const.mul (fourier (-1)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum :
        (fun q : AddCircle (1 : ℝ) ↦
          (-Complex.I / 2) * fourier 1 q + (Complex.I / 2) * fourier (-1) q) =
        (fun q ↦ (-Complex.I / 2) * fourier 1 q) +
          (fun q ↦ (Complex.I / 2) * fourier (-1) q) := rfl
    rw [hsum, fourierCoeff.add h1 h2, Pi.add_apply,
      fourierCoeff.const_mul, fourierCoeff.const_mul,
      fourierCoeff_fourier (T := (1 : ℝ)) (1 : ℤ),
      fourierCoeff_fourier (T := (1 : ℝ)) (-1 : ℤ)]
    simp [Pi.single_apply]
  refine ⟨?_, ?_, fun n hn1 hnm1 ↦ ?_⟩
  · rw [hall 1]; simp
  · rw [hall (-1)]; simp
  · rw [hall n]; simp [hn1, hnm1]

/-- Canonical 2D initial temperature profile `u(0, x, y) = cos(2π x) cos(2π y)` on `𝕋²`
(`\eqref{eqn:heat-init2}`). -/
@[expose] def initCond2D (p : ℝ × ℝ) : ℝ :=
  Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)

/-- Unapplied definitional equation for `initCond2D`. -/
theorem initCond2D_def :
    initCond2D = fun p ↦ Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) :=
  rfl

/-- Pointwise evaluation of `initCond2D`. -/
@[simp]
theorem initCond2D_apply (p : ℝ × ℝ) :
    initCond2D p = Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) :=
  rfl

/-- `initCond2D` is `1`-periodic in the first spatial coordinate. -/
theorem initCond2D_periodic_x (x y : ℝ) :
    initCond2D (x + 1, y) = initCond2D (x, y) := by
  simp only [initCond2D_apply]
  have h : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

/-- `initCond2D` is `1`-periodic in the second spatial coordinate. -/
theorem initCond2D_periodic_y (x y : ℝ) :
    initCond2D (x, y + 1) = initCond2D (x, y) := by
  simp only [initCond2D_apply]
  have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

/-- `initCond2D` is not spatially constant, avoiding the 2D non-recoverability regime. -/
theorem initCond2D_not_const :
    ¬ ∀ p q : ℝ × ℝ, initCond2D p = initCond2D q := by
  intro hconst
  have h := hconst (0, 0) (1 / 4, 0)
  simp only [initCond2D_apply, mul_zero, Real.cos_zero, mul_one] at h
  have hpi2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [hpi2, Real.cos_pi_div_two] at h
  exact one_ne_zero h

/-- Canonical 1D external heat source `f(t, x) = sin(π t)` on `[0, ∞) × 𝕋`
(`\eqref{eqn:heat-source1}`). -/
@[expose] def heatSource1D (t : ℝ) (_ : ℝ) : ℝ :=
  Real.sin (Real.pi * t)

/-- Unapplied definitional equation for `heatSource1D`. -/
theorem heatSource1D_def :
    heatSource1D = fun t _ ↦ Real.sin (Real.pi * t) :=
  rfl

/-- Pointwise evaluation of `heatSource1D`. -/
@[simp]
theorem heatSource1D_apply (t x : ℝ) :
    heatSource1D t x = Real.sin (Real.pi * t) :=
  rfl

/-- `heatSource1D` is spatially constant. -/
theorem heatSource1D_spatially_const (t x y : ℝ) :
    heatSource1D t x = heatSource1D t y :=
  rfl

/-- `heatSource1D` is `1`-periodic in space. -/
theorem heatSource1D_periodic (t x : ℝ) :
    heatSource1D t (x + 1) = heatSource1D t x :=
  rfl

/-- Fourier coefficients of `heatSource1D(t, ·)`: `sin(π t)` at `n = 0` and `0` for `n ≠ 0`. -/
theorem fourierCoeff_heatSource1D (t : ℝ) (n : ℤ) :
    fourierCoeff (circleLift (fun x : ℝ ↦ (heatSource1D t x : ℂ)) (fun _ ↦ rfl)) n =
      if n = 0 then (Real.sin (Real.pi * t) : ℂ) else 0 :=
  fourierCoeff_const_source (fun s ↦ Real.sin (Real.pi * s)) t n

/-- Canonical 2D external heat source `f(t, x, y) = sin(2π t)` on `[0, ∞) × 𝕋²`
(`\eqref{eqn:heat-source2}`). -/
@[expose] def heatSource2D (t : ℝ) (_ : ℝ × ℝ) : ℝ :=
  Real.sin (2 * Real.pi * t)

/-- Unapplied definitional equation for `heatSource2D`. -/
theorem heatSource2D_def :
    heatSource2D = fun t _ ↦ Real.sin (2 * Real.pi * t) :=
  rfl

/-- Pointwise evaluation of `heatSource2D`. -/
@[simp]
theorem heatSource2D_apply (t : ℝ) (p : ℝ × ℝ) :
    heatSource2D t p = Real.sin (2 * Real.pi * t) :=
  rfl

/-- `heatSource2D` is spatially constant. -/
theorem heatSource2D_spatially_const (t : ℝ) (p q : ℝ × ℝ) :
    heatSource2D t p = heatSource2D t q :=
  rfl

/-- `heatSource2D` is `1`-periodic in the first spatial coordinate. -/
theorem heatSource2D_periodic_x (t x y : ℝ) :
    heatSource2D t (x + 1, y) = heatSource2D t (x, y) :=
  rfl

/-- `heatSource2D` is `1`-periodic in the second spatial coordinate. -/
theorem heatSource2D_periodic_y (t x y : ℝ) :
    heatSource2D t (x, y + 1) = heatSource2D t (x, y) :=
  rfl

end Papers.arxiv_2410_22822
