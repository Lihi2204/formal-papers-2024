module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EnergyEstimates
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section III Energy Differential Inequality for the Relativistic Euler System

Formalizes the space-time $C^3$ solution regularity predicate and the core energy differential
inequality (Equations (353)--(357)) for the linearized-metric second-order corrected energy
`linWeightedFluidEnergy2` in `arXiv:2405.03431v1` under standard Lean axioms.

## Source correspondence
- Section III, lines 343--357 of `fluid_instabilities.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set

/-! ### 1. Space-Time $C^3$ Solution Regularity Predicate -/

/-- Space-time $C^3$ classical periodic solution predicate for the parameterized relativistic Euler
system on a time set `S`, matching the regularity produced by Galerkin $H^5$-limit extraction. -/
def IsC3ParameterizedEulerSolOn (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  IsParameterizedEulerSolutionOn wSrc α K S v L ∧
    (∀ t ∈ S, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
    (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (v p.1) p.2) (S ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (L p.1) p.2) (S ×ˢ Set.univ)) ∧
    (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (v s) x)
        (iteratedDeriv k
          (fun y ↦ eulerVelRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x) S t ∧
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (L s) x)
        (iteratedDeriv k
          (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x) S t)

theorem isC3ParameterizedEulerSolOn_def :
    IsC3ParameterizedEulerSolOn = fun wSrc α K S v L ↦
      IsParameterizedEulerSolutionOn wSrc α K S v L ∧
      (∀ t ∈ S, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (v p.1) p.2) (S ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (L p.1) p.2) (S ×ˢ Set.univ)) ∧
      (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (v s) x)
          (iteratedDeriv k
            (fun y ↦ eulerVelRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x) S t ∧
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (L s) x)
          (iteratedDeriv k
            (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x)
          S t) := by rfl

@[simp, grind =] theorem isC3ParameterizedEulerSolOn_iff (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ)
    (v L : ℝ → ℝ → ℝ) : IsC3ParameterizedEulerSolOn wSrc α K S v L ↔
      IsParameterizedEulerSolutionOn wSrc α K S v L ∧
      (∀ t ∈ S, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (v p.1) p.2) (S ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (L p.1) p.2) (S ×ˢ Set.univ)) ∧
      (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (v s) x)
          (iteratedDeriv k
            (fun y ↦ eulerVelRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x) S t ∧
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (L s) x)
          (iteratedDeriv k
            (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v t y) (deriv (v t) y) (deriv (L t) y)) x)
          S t) := by rfl

/-- Restriction of a space-time $C^3$ Euler solution to a smaller time subset. -/
theorem isC3ParameterizedEulerSolOn_mono {wSrc : ℝ → ℝ} {α K : ℝ} {S S' : Set ℝ}
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L) (hsub : S' ⊆ S) :
    IsC3ParameterizedEulerSolOn wSrc α K S' v L := by
  rw [isC3ParameterizedEulerSolOn_iff] at hsol ⊢
  rcases hsol with ⟨hbase, hcd, hcont, hderiv⟩
  rw [isParameterizedEulerSolutionOn_iff] at hbase ⊢
  refine ⟨⟨fun t ht ↦ hbase.1 t (hsub ht), fun t ht x ↦ hbase.2.1 t (hsub ht) x,
    fun t ht x ↦ ⟨(hbase.2.2 t (hsub ht) x).1.mono hsub, (hbase.2.2 t (hsub ht) x).2.mono hsub⟩⟩,
    fun t ht ↦ hcd t (hsub ht),
    fun k hk ↦ ⟨(hcont k hk).1.mono (Set.prod_mono hsub Set.Subset.rfl),
      (hcont k hk).2.mono (Set.prod_mono hsub Set.Subset.rfl)⟩,
    fun k hk t ht x ↦ ⟨(hderiv k hk t (hsub ht) x).1.mono hsub,
      (hderiv k hk t (hsub ht) x).2.mono hsub⟩⟩

/-! ### 2. Periodic Integration by Parts, Antiderivative Cancellation, and $L^2$ Bounds -/

private lemma contDiff_deriv_of_three {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (deriv f) := by
  simpa using (contDiff_succ_iff_deriv.mp hf).2.2

private lemma contDiff_deriv2_of_three {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 1 (deriv (deriv f)) := by
  simpa using (contDiff_succ_iff_deriv.mp (contDiff_deriv_of_three hf)).2.2

/-- Integral over $[0, 2\pi]$ of a derivative of a $2\pi$-periodic primitive vanishes. -/
theorem integral_hasDerivAt_eq_zero_of_periodic {g g' : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_deriv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 (2 * Real.pi)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int]
  have := hg_per 0; rw [zero_add] at this; linarith

/-- Exact antiderivative cancellation $\int_0^{2\pi} \frac{v^2}{1 - K v^2} v_x\,dx = 0$. -/
theorem integral_vel_sq_div_mul_deriv_eq_zero {K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    {v : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi)) (hv_reg : ContDiff ℝ 1 v)
    (hv_half : ∀ x : ℝ, |v x| ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (v x ^ 2 / (1 - K * v x ^ 2)) * deriv v x = 0 := by
  set s := Real.sqrt K; have hs_pos : 0 < s := Real.sqrt_pos.mpr hK₀
  have hs_sq : s ^ 2 = K := Real.sq_sqrt hK₀.le
  have hs_lt : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hK₀.le (by linarith)
  have h1p : ∀ x, 0 < 1 + s * v x := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have h1m : ∀ x, 0 < 1 - s * v x := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  have hden : ∀ x, 1 - K * v x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
  let g : ℝ → ℝ := fun x ↦ -(v x / K) +
    (1 / (2 * K * s)) * (Real.log (1 + s * v x) - Real.log (1 - s * v x))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by dsimp [g]; rw [hv_per x]
  have hdv : ∀ x, HasDerivAt v (deriv v x) x := fun x ↦
    ((contDiff_one_iff_deriv.mp hv_reg).1 x).hasDerivAt
  have hcont : Continuous (fun x ↦ (v x ^ 2 / (1 - K * v x ^ 2)) * deriv v x) :=
    ((hv_reg.continuous.pow 2).div (continuous_const.sub (continuous_const.mul
      (hv_reg.continuous.pow 2))) hden).mul hv_reg.continuous_deriv_one
  refine integral_hasDerivAt_eq_zero_of_periodic hg_per (fun x _ ↦ ?_)
    (hcont.intervalIntegrable _ _)
  have hd1 := ((hdv x).div_const K).neg
  have hd2 := (((hdv x).const_mul s).const_add 1).log (h1p x).ne'
  have hd3 := (((hdv x).const_mul s).const_sub 1).log (h1m x).ne'
  refine (hd1.add ((hd2.sub hd3).const_mul (1 / (2 * K * s)))).congr_deriv ?_
  have h1p_ne := (h1p x).ne'; have h1m_ne := (h1m x).ne'; have hd_ne := hden x
  field_simp [hK₀.ne', hs_pos.ne', h1p_ne, h1m_ne, hd_ne]
  have hsq : (1 + s * v x) * (1 - s * v x) = 1 - K * v x ^ 2 := by nlinarith [hs_sq]
  linear_combination (2 * deriv v x * (1 - K * v x ^ 2) +
    2 * deriv v x * K * v x ^ 2) * hsq + (4 * deriv v x * v x ^ 2) * hs_sq

/-- Weighted periodic integration by parts $\int_0^{2\pi} w f f' = -\frac{1}{2} \int w' f^2$. -/
theorem integral_weight_mul_deriv_self {w f : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hf_per : Function.Periodic f (2 * Real.pi))
    (hw_reg : ContDiff ℝ 1 w) (hf_reg : ContDiff ℝ 1 f) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), w x * (f x * deriv f x) =
      -(1 / 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x * f x ^ 2 := by
  have hf2_per : Function.Periodic (fun x ↦ (1 / 2 : ℝ) * f x ^ 2) (2 * Real.pi) :=
    fun x ↦ by dsimp; rw [hf_per x]
  have hdf2 : ∀ x, deriv (fun y ↦ (1 / 2 : ℝ) * f y ^ 2) x = f x * deriv f x := fun x ↦
    (((((contDiff_one_iff_deriv.mp hf_reg).1 x).hasDerivAt.pow 2).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hibp := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hw_per
    hf2_per hw_reg (contDiff_const.mul (hf_reg.pow 2))
  simp_rw [hdf2] at hibp
  rw [hibp, show (fun x ↦ deriv w x * ((1 / 2 : ℝ) * f x ^ 2)) =
    fun x ↦ (1 / 2 : ℝ) * (deriv w x * f x ^ 2) by ext x; ring,
    intervalIntegral.integral_const_mul]; ring

/-- Weighted cross-derivative integration by parts
$\int_0^{2\pi} w (f g' + g f') = -\int w' f g$. -/
theorem integral_weight_mul_cross_deriv {w f g : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hw_reg : ContDiff ℝ 1 w) (hf_reg : ContDiff ℝ 1 f) (hg_reg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), w x * (f x * deriv g x + g x * deriv f x) =
      -∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x * (f x * g x) := by
  have hfg_per : Function.Periodic (fun x ↦ f x * g x) (2 * Real.pi) := hf_per.mul hg_per
  have hfg_reg : ContDiff ℝ 1 (fun x ↦ f x * g x) := hf_reg.mul hg_reg
  have hdfg : ∀ x, deriv (fun y ↦ f y * g y) x = f x * deriv g x + g x * deriv f x := fun x ↦
    ((((contDiff_one_iff_deriv.mp hf_reg).1 x).hasDerivAt.mul
      ((contDiff_one_iff_deriv.mp hg_reg).1 x).hasDerivAt).congr_deriv (by ring)).deriv
  simpa [hdfg] using
    integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hw_per hfg_per hw_reg hfg_reg

/-- Weighted Cauchy-Schwarz bound on $[0, 2\pi]$ for `|∫ h f g|`. -/
theorem abs_integral_weight_mul_le {h f g : ℝ → ℝ} {M : ℝ}
    (hh : Continuous h) (hf : Continuous f) (hg : Continuous g)
    (hM : 0 ≤ M) (hbd : ∀ x, |h x| ≤ M) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), h x * f x * g x| ≤
      M * (periodicL2Norm f * periodicL2Norm g) := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (a := 0) (b := 2 * Real.pi)
    (μ := volume) (f := fun x ↦ h x * f x * g x) Real.two_pi_pos.le
  have h2 : (∫ x in (0 : ℝ)..(2 * Real.pi), |h x * f x * g x|) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), M * (|f x| * |g x|) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((hh.mul hf).mul hg).abs.intervalIntegrable _ _)
      ((continuous_const.mul (hf.abs.mul hg.abs)).intervalIntegrable _ _) fun x _ ↦ by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbd x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 := (le_abs_self _).trans (abs_integral_mul_le_periodicL2Norm_mul hf.abs hg.abs)
  rw [show periodicL2Norm (fun x ↦ |f x|) = periodicL2Norm f by
      simp [periodicL2Norm_apply, periodicL2Sq_apply, sq_abs],
    show periodicL2Norm (fun x ↦ |g x|) = periodicL2Norm g by
      simp [periodicL2Norm_apply, periodicL2Sq_apply, sq_abs]] at h3
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hM)

/-- Componentwise $L^2$ bounds by `(4 / K) * baseFluidEnergy2 K v L` for `0 < K < 1 / 3`. -/
theorem periodicL2Sq_comp_le_energy {K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (v L : ℝ → ℝ) :
    periodicL2Sq (deriv v) ≤ (4 / K) * baseFluidEnergy2 K v L ∧
      periodicL2Sq (deriv (deriv v)) ≤ (4 / K) * baseFluidEnergy2 K v L ∧
      periodicL2Sq (deriv L) ≤ (4 / K) * baseFluidEnergy2 K v L ∧
      periodicL2Sq (deriv (deriv L)) ≤ (4 / K) * baseFluidEnergy2 K v L := by
  have hE_nn := baseFluidEnergy2_nonneg hK₀.le v L; have h1pK_pos : 0 < 1 + K := by linarith
  have hc : 0 ≤ K / (2 * (1 + K) ^ 2) := by positivity
  have h2_le : (2 : ℝ) ≤ 4 / K := by rw [le_div_iff₀ hK₀]; linarith
  have hK_le : 2 * (1 + K) ^ 2 / K ≤ 4 / K := by rw [div_le_div_iff_of_pos_right hK₀]; nlinarith
  have hsq1 := periodicL2Sq_nonneg (deriv v); have hsq2 := periodicL2Sq_nonneg (deriv (deriv v))
  have hsq3 := periodicL2Sq_nonneg (deriv L); have hsq4 := periodicL2Sq_nonneg (deriv (deriv L))
  have hE : baseFluidEnergy2 K v L = (1 / 2) * periodicL2Sq (deriv v) +
      (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv L) + (1 / 2) * periodicL2Sq (deriv (deriv v)) +
      (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv (deriv L)) := by
    rw [baseFluidEnergy2_apply, baseFluidEnergy_apply, baseFluidEnergy_apply]; ring
  have hinv : ∀ x : ℝ, (K / (2 * (1 + K) ^ 2)) * x ≤ baseFluidEnergy2 K v L →
      x ≤ (4 / K) * baseFluidEnergy2 K v L := fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * (1 + K) ^ 2 / K)
    rw [← mul_assoc, show 2 * (1 + K) ^ 2 / K * (K / (2 * (1 + K) ^ 2)) = 1 by
      field_simp [hK₀.ne', h1pK_pos.ne'], one_mul] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hK_le hE_nn)
  exact ⟨(by linarith [mul_nonneg hc hsq3, mul_nonneg hc hsq4] :
      periodicL2Sq (deriv v) ≤ 2 * baseFluidEnergy2 K v L).trans
      (mul_le_mul_of_nonneg_right h2_le hE_nn),
    (by linarith [mul_nonneg hc hsq3, mul_nonneg hc hsq4] :
      periodicL2Sq (deriv (deriv v)) ≤ 2 * baseFluidEnergy2 K v L).trans
      (mul_le_mul_of_nonneg_right h2_le hE_nn),
    hinv _ (by linarith [mul_nonneg hc hsq4]), hinv _ (by linarith [mul_nonneg hc hsq3])⟩

/-- Product of $L^2$ norms bounded by a common upper bound on squared $L^2$ norms. -/
theorem l2Norm_mul_le_of_sq_le {f g : ℝ → ℝ} {B : ℝ}
    (hf : periodicL2Sq f ≤ B) (hg : periodicL2Sq g ≤ B) :
    periodicL2Norm f * periodicL2Norm g ≤ B := by
  nlinarith [sq_nonneg (periodicL2Norm f - periodicL2Norm g),
    sq_periodicL2Norm f, sq_periodicL2Norm g]

/-! ### 3. Smooth Rational Coefficient Functions and Exact Spatial Derivatives -/

/-- Acoustic pressure reciprocal `1 / (1 - K u^2)`. -/
def pCoeff (K u : ℝ) : ℝ := 1 / (1 - K * u ^ 2)
theorem pCoeff_def : pCoeff = fun K u ↦ 1 / (1 - K * u ^ 2) := by rfl
@[simp, grind =] theorem pCoeff_apply (K u : ℝ) : pCoeff K u = 1 / (1 - K * u ^ 2) := by rfl

/-- First derivative of `pCoeff K`. -/
def pCoeff₁ (K u : ℝ) : ℝ := 2 * K * u / (1 - K * u ^ 2) ^ 2
theorem pCoeff₁_def : pCoeff₁ = fun K u ↦ 2 * K * u / (1 - K * u ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem pCoeff₁_apply (K u : ℝ) :
    pCoeff₁ K u = 2 * K * u / (1 - K * u ^ 2) ^ 2 := by rfl

/-- Second derivative of `pCoeff K`. -/
def pCoeff₂ (K u : ℝ) : ℝ := (2 * K + 6 * K ^ 2 * u ^ 2) / (1 - K * u ^ 2) ^ 3
theorem pCoeff₂_def : pCoeff₂ =
    fun K u ↦ (2 * K + 6 * K ^ 2 * u ^ 2) / (1 - K * u ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem pCoeff₂_apply (K u : ℝ) :
    pCoeff₂ K u = (2 * K + 6 * K ^ 2 * u ^ 2) / (1 - K * u ^ 2) ^ 3 := by rfl

/-- Convective coefficient `(1 - K) u / (1 - K u^2)`. -/
def aCoeff (K u : ℝ) : ℝ := (1 - K) * u / (1 - K * u ^ 2)
theorem aCoeff_def : aCoeff = fun K u ↦ (1 - K) * u / (1 - K * u ^ 2) := by rfl
@[simp, grind =] theorem aCoeff_apply (K u : ℝ) :
    aCoeff K u = (1 - K) * u / (1 - K * u ^ 2) := by rfl

/-- First derivative of `aCoeff K`. -/
def aCoeff₁ (K u : ℝ) : ℝ := (1 - K) * (1 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2
theorem aCoeff₁_def : aCoeff₁ = fun K u ↦ (1 - K) * (1 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem aCoeff₁_apply (K u : ℝ) :
    aCoeff₁ K u = (1 - K) * (1 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2 := by rfl

/-- Second derivative of `aCoeff K`. -/
def aCoeff₂ (K u : ℝ) : ℝ :=
  (1 - K) * (6 * K * u + 2 * K ^ 2 * u ^ 3) / (1 - K * u ^ 2) ^ 3
theorem aCoeff₂_def : aCoeff₂ =
    fun K u ↦ (1 - K) * (6 * K * u + 2 * K ^ 2 * u ^ 3) / (1 - K * u ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem aCoeff₂_apply (K u : ℝ) :
    aCoeff₂ K u = (1 - K) * (6 * K * u + 2 * K ^ 2 * u ^ 3) / (1 - K * u ^ 2) ^ 3 := by rfl

/-- Density-gradient coupling coefficient `(1 - u^2)^2 / (1 - K u^2)`. -/
def bCoeff (K u : ℝ) : ℝ := (1 - u ^ 2) ^ 2 / (1 - K * u ^ 2)
theorem bCoeff_def : bCoeff = fun K u ↦ (1 - u ^ 2) ^ 2 / (1 - K * u ^ 2) := by rfl
@[simp, grind =] theorem bCoeff_apply (K u : ℝ) :
    bCoeff K u = (1 - u ^ 2) ^ 2 / (1 - K * u ^ 2) := by rfl

/-- First derivative of `bCoeff K`. -/
def bCoeff₁ (K u : ℝ) : ℝ :=
  2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2
theorem bCoeff₁_def : bCoeff₁ = fun K u ↦
    2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem bCoeff₁_apply (K u : ℝ) :
    bCoeff₁ K u = 2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2) / (1 - K * u ^ 2) ^ 2 := by rfl

/-- Second derivative of `bCoeff K`. -/
def bCoeff₂ (K u : ℝ) : ℝ :=
  ((2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) * (1 - K * u ^ 2) +
    4 * K * u * (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))) / (1 - K * u ^ 2) ^ 3
theorem bCoeff₂_def : bCoeff₂ = fun K u ↦
    ((2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) * (1 - K * u ^ 2) +
      4 * K * u * (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))) / (1 - K * u ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem bCoeff₂_apply (K u : ℝ) : bCoeff₂ K u =
    ((2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) * (1 - K * u ^ 2) +
      4 * K * u * (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))) / (1 - K * u ^ 2) ^ 3 := by rfl

/-- Velocity reaction coefficient `α (1 - K) (1 - 3K) u^3 / (1 - K u^2)`. -/
def rvCoeff (α K u : ℝ) : ℝ := α * (1 - K) * (1 - 3 * K) * u ^ 3 / (1 - K * u ^ 2)
theorem rvCoeff_def :
    rvCoeff = fun α K u ↦ α * (1 - K) * (1 - 3 * K) * u ^ 3 / (1 - K * u ^ 2) := by rfl
@[simp, grind =] theorem rvCoeff_apply (α K u : ℝ) :
    rvCoeff α K u = α * (1 - K) * (1 - 3 * K) * u ^ 3 / (1 - K * u ^ 2) := by rfl

/-- First derivative of `rvCoeff α K`. -/
def rvCoeff₁ (α K u : ℝ) : ℝ :=
  α * (1 - K) * (1 - 3 * K) * (3 * u ^ 2 - K * u ^ 4) / (1 - K * u ^ 2) ^ 2
theorem rvCoeff₁_def : rvCoeff₁ = fun α K u ↦
    α * (1 - K) * (1 - 3 * K) * (3 * u ^ 2 - K * u ^ 4) / (1 - K * u ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem rvCoeff₁_apply (α K u : ℝ) : rvCoeff₁ α K u =
    α * (1 - K) * (1 - 3 * K) * (3 * u ^ 2 - K * u ^ 4) / (1 - K * u ^ 2) ^ 2 := by rfl

/-- Second derivative of `rvCoeff α K`. -/
def rvCoeff₂ (α K u : ℝ) : ℝ :=
  α * (1 - K) * (1 - 3 * K) * (6 * u + 2 * K * u ^ 3) / (1 - K * u ^ 2) ^ 3
theorem rvCoeff₂_def : rvCoeff₂ = fun α K u ↦
    α * (1 - K) * (1 - 3 * K) * (6 * u + 2 * K * u ^ 3) / (1 - K * u ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem rvCoeff₂_apply (α K u : ℝ) : rvCoeff₂ α K u =
    α * (1 - K) * (1 - 3 * K) * (6 * u + 2 * K * u ^ 3) / (1 - K * u ^ 2) ^ 3 := by rfl

/-- Density reaction coefficient `α (1 + K) (1 - 3K) u^2 / (1 - K u^2)`. -/
def rLCoeff (α K u : ℝ) : ℝ := α * (1 + K) * (1 - 3 * K) * u ^ 2 / (1 - K * u ^ 2)
theorem rLCoeff_def :
    rLCoeff = fun α K u ↦ α * (1 + K) * (1 - 3 * K) * u ^ 2 / (1 - K * u ^ 2) := by rfl
@[simp, grind =] theorem rLCoeff_apply (α K u : ℝ) :
    rLCoeff α K u = α * (1 + K) * (1 - 3 * K) * u ^ 2 / (1 - K * u ^ 2) := by rfl

/-- First derivative of `rLCoeff α K`. -/
def rLCoeff₁ (α K u : ℝ) : ℝ :=
  α * (1 + K) * (1 - 3 * K) * (2 * u) / (1 - K * u ^ 2) ^ 2
theorem rLCoeff₁_def : rLCoeff₁ = fun α K u ↦
    α * (1 + K) * (1 - 3 * K) * (2 * u) / (1 - K * u ^ 2) ^ 2 := by rfl
@[simp, grind =] theorem rLCoeff₁_apply (α K u : ℝ) :
    rLCoeff₁ α K u = α * (1 + K) * (1 - 3 * K) * (2 * u) / (1 - K * u ^ 2) ^ 2 := by rfl

/-- Second derivative of `rLCoeff α K`. -/
def rLCoeff₂ (α K u : ℝ) : ℝ :=
  α * (1 + K) * (1 - 3 * K) * (2 + 6 * K * u ^ 2) / (1 - K * u ^ 2) ^ 3
theorem rLCoeff₂_def : rLCoeff₂ = fun α K u ↦
    α * (1 + K) * (1 - 3 * K) * (2 + 6 * K * u ^ 2) / (1 - K * u ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem rLCoeff₂_apply (α K u : ℝ) : rLCoeff₂ α K u =
    α * (1 + K) * (1 - 3 * K) * (2 + 6 * K * u ^ 2) / (1 - K * u ^ 2) ^ 3 := by rfl

private lemma hasDerivAt_denom_sq (K u : ℝ) :
    HasDerivAt (fun x ↦ 1 - K * x ^ 2) (-(2 * K * u)) u ∧
      HasDerivAt (fun x ↦ (1 - K * x ^ 2) ^ 2) (-(4 * K * u * (1 - K * u ^ 2))) u := by
  have hd : HasDerivAt (fun x ↦ 1 - K * x ^ 2) (-(2 * K * u)) u :=
    (((hasDerivAt_pow 2 u).const_mul K).const_sub 1).congr_deriv (by ring)
  exact ⟨hd, (hd.pow 2).congr_deriv (by ring)⟩

/-- First and second derivatives of `pCoeff K`. -/
theorem hasDerivAt_pCoeff {K u : ℝ} (hd : 1 - K * u ^ 2 ≠ 0) :
    HasDerivAt (pCoeff K) (pCoeff₁ K u) u ∧ HasDerivAt (pCoeff₁ K) (pCoeff₂ K u) u := by
  rcases hasDerivAt_denom_sq K u with ⟨hden, hden2⟩
  refine ⟨((hasDerivAt_const u (1 : ℝ)).div hden hd).congr_deriv ?_,
    (((hasDerivAt_id u).const_mul (2 * K)).div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_⟩ <;>
    · dsimp [pCoeff₁, pCoeff₂]; field_simp [hd]; ring

/-- First and second derivatives of `aCoeff K`. -/
theorem hasDerivAt_aCoeff {K u : ℝ} (hd : 1 - K * u ^ 2 ≠ 0) :
    HasDerivAt (aCoeff K) (aCoeff₁ K u) u ∧ HasDerivAt (aCoeff₁ K) (aCoeff₂ K u) u := by
  rcases hasDerivAt_denom_sq K u with ⟨hden, hden2⟩
  have hnum2 := (((hasDerivAt_pow 2 u).const_mul K).const_add 1).const_mul (1 - K)
  refine ⟨(((hasDerivAt_id u).const_mul (1 - K)).div hden hd).congr_deriv ?_,
    (hnum2.div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_⟩ <;>
    · dsimp [aCoeff₁, aCoeff₂]; field_simp [hd]; ring

/-- First and second derivatives of `bCoeff K`. -/
theorem hasDerivAt_bCoeff {K u : ℝ} (hd : 1 - K * u ^ 2 ≠ 0) :
    HasDerivAt (bCoeff K) (bCoeff₁ K u) u ∧ HasDerivAt (bCoeff₁ K) (bCoeff₂ K u) u := by
  rcases hasDerivAt_denom_sq K u with ⟨hden, hden2⟩
  have hnum1 := ((hasDerivAt_pow 2 u).const_sub 1).pow 2
  have hnum2 : HasDerivAt (fun x ↦ 2 * x * (1 - x ^ 2) * (K - 2 + K * x ^ 2))
      (2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) u :=
    ((((hasDerivAt_id' u).const_mul 2).mul ((hasDerivAt_pow 2 u).const_sub 1)).mul
      (((hasDerivAt_pow 2 u).const_mul K).const_add (K - 2))).congr_deriv
      (by dsimp only [Pi.mul_apply]; ring)
  refine ⟨(hnum1.div hden hd).congr_deriv ?_,
    (hnum2.div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_⟩ <;>
    · dsimp [bCoeff₁, bCoeff₂]; field_simp [hd]; ring

/-- First and second derivatives of `rvCoeff α K`. -/
theorem hasDerivAt_rvCoeff {α K u : ℝ} (hd : 1 - K * u ^ 2 ≠ 0) :
    HasDerivAt (rvCoeff α K) (rvCoeff₁ α K u) u ∧
      HasDerivAt (rvCoeff₁ α K) (rvCoeff₂ α K u) u := by
  rcases hasDerivAt_denom_sq K u with ⟨hden, hden2⟩
  have hnum1 := (hasDerivAt_pow 3 u).const_mul (α * (1 - K) * (1 - 3 * K))
  have hnum2 := (((hasDerivAt_pow 2 u).const_mul 3).sub
    ((hasDerivAt_pow 4 u).const_mul K)).const_mul (α * (1 - K) * (1 - 3 * K))
  refine ⟨(hnum1.div hden hd).congr_deriv ?_,
    (hnum2.div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_⟩ <;>
    · dsimp [rvCoeff₁, rvCoeff₂]; field_simp [hd]; ring

/-- First and second derivatives of `rLCoeff α K`. -/
theorem hasDerivAt_rLCoeff {α K u : ℝ} (hd : 1 - K * u ^ 2 ≠ 0) :
    HasDerivAt (rLCoeff α K) (rLCoeff₁ α K u) u ∧
      HasDerivAt (rLCoeff₁ α K) (rLCoeff₂ α K u) u := by
  rcases hasDerivAt_denom_sq K u with ⟨hden, hden2⟩
  have hnum1 := (hasDerivAt_pow 2 u).const_mul (α * (1 + K) * (1 - 3 * K))
  have hnum2 := ((hasDerivAt_id u).const_mul 2).const_mul (α * (1 + K) * (1 - 3 * K))
  refine ⟨(hnum1.div hden hd).congr_deriv ?_,
    (hnum2.div hden2 (pow_ne_zero 2 hd)).congr_deriv ?_⟩ <;>
    · dsimp [rLCoeff₁, rLCoeff₂]; field_simp [hd]; ring

private lemma abs_div_le_of_mul {a b c : ℝ} (hb : 0 < b) (h : |a| ≤ c * b) : |a / b| ≤ c := by
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h

/-- Lower and upper bounds on powers of `1 - K u^2` for `|u| ≤ 1/2` and `0 < K < 1/3`. -/
theorem denom_bounds {K u : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hu : |u| ≤ 1 / 2) :
    u ^ 2 ≤ 1 / 4 ∧ 3 / 4 ≤ 1 - K * u ^ 2 ∧ 1 - K * u ^ 2 ≤ 1 ∧
      1 / 2 ≤ (1 - K * u ^ 2) ^ 2 ∧ 1 / 3 ≤ (1 - K * u ^ 2) ^ 3 := by
  have hu_le := abs_le.mp hu; have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hd : 3 / 4 ≤ 1 - K * u ^ 2 := by nlinarith [sq_nonneg u]
  have hd1 : 1 - K * u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hd2 : 1 / 2 ≤ (1 - K * u ^ 2) ^ 2 := by nlinarith
  exact ⟨hu2, hd, hd1, hd2, by nlinarith⟩

/-- Uniform bounds on `pCoeff` and its first two derivatives for `|u| ≤ 1/2`. -/
theorem pCoeff_bounds {K u : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hu : |u| ≤ 1 / 2) :
    |pCoeff K u| ≤ 2 ∧ |pCoeff K u - 1| ≤ u ^ 2 ∧
      |pCoeff₁ K u| ≤ 2 * |u| ∧ |pCoeff₂ K u| ≤ 4 := by
  rcases denom_bounds hK₀ hK₁ hu with ⟨hu2, hd, -, hd2, hd3⟩
  have hd_pos : 0 < 1 - K * u ^ 2 := by linarith
  refine ⟨abs_div_le_of_mul hd_pos (by simp; linarith), ?_,
    abs_div_le_of_mul (by positivity) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * K)]; nlinarith [abs_nonneg u]),
    abs_div_le_of_mul (by positivity) (by rw [abs_of_pos (by positivity)]; nlinarith [sq_nonneg u])⟩
  rw [show pCoeff K u - 1 = K * u ^ 2 / (1 - K * u ^ 2) by
    dsimp [pCoeff]; rw [div_sub_one hd_pos.ne']; congr 1; ring]
  exact abs_div_le_of_mul hd_pos (by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg u])

/-- Uniform bounds on `aCoeff` and its first two derivatives for `|u| ≤ 1/2`. -/
theorem aCoeff_bounds {K u : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hu : |u| ≤ 1 / 2) :
    |aCoeff K u| ≤ 2 * |u| ∧ |aCoeff₁ K u| ≤ 4 ∧ |aCoeff₂ K u| ≤ 4 := by
  rcases denom_bounds hK₀ hK₁ hu with ⟨hu2, hd, -, hd2, hd3⟩
  have hd_pos : 0 < 1 - K * u ^ 2 := by linarith
  have h1mK : 0 < 1 - K := by linarith
  refine ⟨abs_div_le_of_mul hd_pos (by rw [abs_mul, abs_of_pos h1mK]; nlinarith [abs_nonneg u]),
    abs_div_le_of_mul (by positivity)
      (by rw [abs_of_pos (mul_pos h1mK (by positivity))]; nlinarith [sq_nonneg u]),
    abs_div_le_of_mul (by positivity) ?_⟩
  rw [show (1 - K) * (6 * K * u + 2 * K ^ 2 * u ^ 3) =
    ((1 - K) * (6 * K + 2 * K ^ 2 * u ^ 2)) * u by ring,
    abs_mul, abs_of_pos (mul_pos h1mK (by positivity))]
  have hK2u2 : K ^ 2 * u ^ 2 ≤ 1 / 36 := by
    have : K ^ 2 ≤ 1 / 9 := by nlinarith
    nlinarith [sq_nonneg u]
  nlinarith [abs_nonneg u, show (1 - K) * (6 * K + 2 * K ^ 2 * u ^ 2) ≤ 8 / 3 by nlinarith]

/-- Uniform bounds on `bCoeff` and its first two derivatives for `|u| ≤ 1/2`. -/
theorem bCoeff_bounds {K u : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hu : |u| ≤ 1 / 2) :
    |bCoeff K u| ≤ 2 ∧ |bCoeff K u - 1| ≤ 4 * u ^ 2 ∧
      |bCoeff₁ K u| ≤ 8 * |u| ∧ |bCoeff₂ K u| ≤ 32 := by
  rcases denom_bounds hK₀ hK₁ hu with ⟨hu2, hd, hd1, hd2, hd3⟩
  have hd_pos : 0 < 1 - K * u ^ 2 := by linarith
  have hfac_bd : -(2 * (1 - u ^ 2) * (K - 2 + K * u ^ 2)) ≤ 4 := by nlinarith [sq_nonneg u]
  have hN_abs : |2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2)| ≤ 4 * |u| := by
    rw [show 2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2) =
      (2 * (1 - u ^ 2) * (K - 2 + K * u ^ 2)) * u by ring,
      abs_mul, abs_of_neg (by nlinarith [sq_nonneg u])]
    exact mul_le_mul_of_nonneg_right hfac_bd (abs_nonneg u)
  refine ⟨abs_div_le_of_mul hd_pos (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg u]),
    ?_, abs_div_le_of_mul (by positivity) (hN_abs.trans (by nlinarith [abs_nonneg u])),
    abs_div_le_of_mul (by positivity) ?_⟩
  · rw [show bCoeff K u - 1 = u ^ 2 * (K - 2 + u ^ 2) / (1 - K * u ^ 2) by
      dsimp [bCoeff]; rw [div_sub_one hd_pos.ne']; congr 1; ring]
    exact abs_div_le_of_mul hd_pos (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_neg (by nlinarith)]; nlinarith [sq_nonneg u])
  · have h2 : |(2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) * (1 - K * u ^ 2)| ≤ 8 := by
      have h1 : |2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4| ≤ 8 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
      rw [abs_mul, abs_of_pos hd_pos]; nlinarith
    have h3 : |4 * K * u * (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * K)]
      have hN2 : |2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2)| ≤ 2 := by linarith
      have h4Ku : 4 * K * |u| ≤ 1 := by nlinarith [abs_nonneg u]
      nlinarith [abs_nonneg (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))]
    linarith [(abs_add_le _ _).trans (by linarith :
      |(2 * (K - 2) + 12 * u ^ 2 - 10 * K * u ^ 4) * (1 - K * u ^ 2)| +
        |4 * K * u * (2 * u * (1 - u ^ 2) * (K - 2 + K * u ^ 2))| ≤ 10)]

/-- Uniform bounds on `rvCoeff`, `rLCoeff`, and their derivatives for `|u| ≤ 1/2`. -/
theorem rCoeff_bounds {α K u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hu : |u| ≤ 1 / 2) :
    |rvCoeff α K u| ≤ 2 * |u| ^ 3 ∧ |rvCoeff₁ α K u| ≤ 4 * |u| ∧ |rvCoeff₂ α K u| ≤ 12 ∧
      |rLCoeff₁ α K u| ≤ 6 * |u| ∧ |rLCoeff₂ α K u| ≤ 12 := by
  rcases denom_bounds hK₀ hK₁ hu with ⟨hu2, hd, -, hd2, hd3⟩
  have hc1_pos : 0 < α * (1 - K) * (1 - 3 * K) := mul_pos (mul_pos hα₀ (by linarith)) (by linarith)
  have hc1_le : α * (1 - K) * (1 - 3 * K) ≤ 1 := by nlinarith [show α * (1 - K) ≤ 1 by nlinarith]
  have hc2_pos : 0 < α * (1 + K) * (1 - 3 * K) := mul_pos (mul_pos hα₀ (by linarith)) (by linarith)
  have hc2_le : α * (1 + K) * (1 - 3 * K) ≤ 4 / 3 := by
    nlinarith [show α * (1 + K) ≤ 4 / 3 by nlinarith]
  refine ⟨abs_div_le_of_mul (by linarith) (by
      rw [abs_mul, abs_of_pos hc1_pos, abs_pow]; nlinarith [pow_nonneg (abs_nonneg u) 3]),
    abs_div_le_of_mul (by positivity) ?_, abs_div_le_of_mul (by positivity) ?_,
    abs_div_le_of_mul (by positivity) ?_, abs_div_le_of_mul (by positivity) ?_⟩
  · rw [show α * (1 - K) * (1 - 3 * K) * (3 * u ^ 2 - K * u ^ 4) =
      (α * (1 - K) * (1 - 3 * K) * (3 - K * u ^ 2)) * u ^ 2 by ring, abs_mul,
      abs_of_pos (mul_pos hc1_pos (by nlinarith [sq_nonneg u])), abs_of_nonneg (sq_nonneg u)]
    have hsq : u ^ 2 ≤ (1 / 2) * |u| := by nlinarith [sq_abs u, abs_nonneg u]
    nlinarith [abs_nonneg u, show α * (1 - K) * (1 - 3 * K) * (3 - K * u ^ 2) ≤ 3 by
      nlinarith [sq_nonneg u]]
  · rw [show α * (1 - K) * (1 - 3 * K) * (6 * u + 2 * K * u ^ 3) =
      (α * (1 - K) * (1 - 3 * K) * (6 + 2 * K * u ^ 2)) * u by ring,
      abs_mul, abs_of_pos (mul_pos hc1_pos (by positivity))]
    nlinarith [abs_nonneg u, show α * (1 - K) * (1 - 3 * K) * (6 + 2 * K * u ^ 2) ≤ 7 by
      nlinarith [sq_nonneg u]]
  · rw [show α * (1 + K) * (1 - 3 * K) * (2 * u) = (2 * (α * (1 + K) * (1 - 3 * K))) * u by ring,
      abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_nonneg u]
  · rw [abs_of_pos (mul_pos hc2_pos (by positivity))]; nlinarith [sq_nonneg u]

/-! ### 4. Exact Spatial Derivatives of Euler RHSs and Time Derivative of Energy -/

/-- First spatial derivative expansion of `eulerVelRhsWith`. -/
def velRhs1 (α K t w u u1 u2 l1 l2 : ℝ) : ℝ :=
  -(α * (1 - 3 * K) / t) * u1 - t ^ (-α) * (aCoeff₁ K u * u1 ^ 2 + aCoeff K u * u2) -
    t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * l1 + bCoeff K u * l2) +
    w * (rvCoeff₁ α K u * u1)
theorem velRhs1_def : velRhs1 = fun α K t w u u1 u2 l1 l2 ↦
    -(α * (1 - 3 * K) / t) * u1 - t ^ (-α) * (aCoeff₁ K u * u1 ^ 2 + aCoeff K u * u2) -
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * l1 + bCoeff K u * l2) +
      w * (rvCoeff₁ α K u * u1) := by rfl
@[simp, grind =] theorem velRhs1_apply (α K t w u u1 u2 l1 l2 : ℝ) :
    velRhs1 α K t w u u1 u2 l1 l2 = -(α * (1 - 3 * K) / t) * u1 -
      t ^ (-α) * (aCoeff₁ K u * u1 ^ 2 + aCoeff K u * u2) -
      t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K u * u1 * l1 + bCoeff K u * l2) +
      w * (rvCoeff₁ α K u * u1) := by rfl

/-- Second spatial derivative expansion of `eulerVelRhsWith`. -/
def velRhs2 (α K t w u u1 u2 u3 l1 l2 l3 : ℝ) : ℝ :=
  -(α * (1 - 3 * K) / t) * u2 -
    t ^ (-α) * (aCoeff₂ K u * u1 ^ 3 + 3 * aCoeff₁ K u * u1 * u2 + aCoeff K u * u3) -
    t ^ (-α) * (K / (1 + K)) * (bCoeff₂ K u * u1 ^ 2 * l1 + bCoeff₁ K u * u2 * l1 +
      2 * bCoeff₁ K u * u1 * l2 + bCoeff K u * l3) +
    w * (rvCoeff₂ α K u * u1 ^ 2 + rvCoeff₁ α K u * u2)
theorem velRhs2_def : velRhs2 = fun α K t w u u1 u2 u3 l1 l2 l3 ↦
    -(α * (1 - 3 * K) / t) * u2 -
      t ^ (-α) * (aCoeff₂ K u * u1 ^ 3 + 3 * aCoeff₁ K u * u1 * u2 + aCoeff K u * u3) -
      t ^ (-α) * (K / (1 + K)) * (bCoeff₂ K u * u1 ^ 2 * l1 + bCoeff₁ K u * u2 * l1 +
        2 * bCoeff₁ K u * u1 * l2 + bCoeff K u * l3) +
      w * (rvCoeff₂ α K u * u1 ^ 2 + rvCoeff₁ α K u * u2) := by rfl
@[simp, grind =] theorem velRhs2_apply (α K t w u u1 u2 u3 l1 l2 l3 : ℝ) :
    velRhs2 α K t w u u1 u2 u3 l1 l2 l3 = -(α * (1 - 3 * K) / t) * u2 -
      t ^ (-α) * (aCoeff₂ K u * u1 ^ 3 + 3 * aCoeff₁ K u * u1 * u2 + aCoeff K u * u3) -
      t ^ (-α) * (K / (1 + K)) * (bCoeff₂ K u * u1 ^ 2 * l1 + bCoeff₁ K u * u2 * l1 +
        2 * bCoeff₁ K u * u1 * l2 + bCoeff K u * l3) +
      w * (rvCoeff₂ α K u * u1 ^ 2 + rvCoeff₁ α K u * u2) := by rfl

/-- First spatial derivative expansion of `eulerLogRhoRhsWith`. -/
def logRhoRhs1 (α K t w u u1 u2 l1 l2 : ℝ) : ℝ :=
  -t ^ (-α) * (1 + K) * (pCoeff₁ K u * u1 ^ 2 + pCoeff K u * u2) -
    t ^ (-α) * (aCoeff₁ K u * u1 * l1 + aCoeff K u * l2) + w * (rLCoeff₁ α K u * u1)
theorem logRhoRhs1_def : logRhoRhs1 = fun α K t w u u1 u2 l1 l2 ↦
    -t ^ (-α) * (1 + K) * (pCoeff₁ K u * u1 ^ 2 + pCoeff K u * u2) -
      t ^ (-α) * (aCoeff₁ K u * u1 * l1 + aCoeff K u * l2) + w * (rLCoeff₁ α K u * u1) := by rfl
@[simp, grind =] theorem logRhoRhs1_apply (α K t w u u1 u2 l1 l2 : ℝ) :
    logRhoRhs1 α K t w u u1 u2 l1 l2 =
      -t ^ (-α) * (1 + K) * (pCoeff₁ K u * u1 ^ 2 + pCoeff K u * u2) -
      t ^ (-α) * (aCoeff₁ K u * u1 * l1 + aCoeff K u * l2) + w * (rLCoeff₁ α K u * u1) := by rfl

/-- Second spatial derivative expansion of `eulerLogRhoRhsWith`. -/
def logRhoRhs2 (α K t w u u1 u2 u3 l1 l2 l3 : ℝ) : ℝ :=
  -t ^ (-α) * (1 + K) * (pCoeff₂ K u * u1 ^ 3 + 3 * pCoeff₁ K u * u1 * u2 + pCoeff K u * u3) -
    t ^ (-α) * (aCoeff₂ K u * u1 ^ 2 * l1 + aCoeff₁ K u * u2 * l1 +
      2 * aCoeff₁ K u * u1 * l2 + aCoeff K u * l3) +
    w * (rLCoeff₂ α K u * u1 ^ 2 + rLCoeff₁ α K u * u2)
theorem logRhoRhs2_def : logRhoRhs2 = fun α K t w u u1 u2 u3 l1 l2 l3 ↦
    -t ^ (-α) * (1 + K) * (pCoeff₂ K u * u1 ^ 3 + 3 * pCoeff₁ K u * u1 * u2 + pCoeff K u * u3) -
      t ^ (-α) * (aCoeff₂ K u * u1 ^ 2 * l1 + aCoeff₁ K u * u2 * l1 +
        2 * aCoeff₁ K u * u1 * l2 + aCoeff K u * l3) +
      w * (rLCoeff₂ α K u * u1 ^ 2 + rLCoeff₁ α K u * u2) := by rfl
@[simp, grind =] theorem logRhoRhs2_apply (α K t w u u1 u2 u3 l1 l2 l3 : ℝ) :
    logRhoRhs2 α K t w u u1 u2 u3 l1 l2 l3 = -t ^ (-α) * (1 + K) *
      (pCoeff₂ K u * u1 ^ 3 + 3 * pCoeff₁ K u * u1 * u2 + pCoeff K u * u3) -
      t ^ (-α) * (aCoeff₂ K u * u1 ^ 2 * l1 + aCoeff₁ K u * u2 * l1 +
        2 * aCoeff₁ K u * u1 * l2 + aCoeff K u * l3) +
      w * (rLCoeff₂ α K u * u1 ^ 2 + rLCoeff₁ α K u * u2) := by rfl

/-- Express `eulerVelRhsWith` in terms of `aCoeff`, `bCoeff`, and `rvCoeff`. -/
theorem eulerVelRhsWith_eq_coeffs (wSrc : ℝ → ℝ) (α K t u u1 l1 : ℝ) :
    eulerVelRhsWith wSrc α K t u u1 l1 = -(α * (1 - 3 * K) / t) * u -
      t ^ (-α) * (aCoeff K u * u1) - t ^ (-α) * (K / (1 + K)) * (bCoeff K u * l1) +
      wSrc t * rvCoeff α K u := by
  rw [eulerVelRhsWith_apply]; dsimp [aCoeff, bCoeff, rvCoeff]; ring

/-- Express `eulerLogRhoRhsWith` in terms of `pCoeff`, `aCoeff`, and `rLCoeff`. -/
theorem eulerLogRhoRhsWith_eq_coeffs (wSrc : ℝ → ℝ) (α K t u u1 l1 : ℝ) :
    eulerLogRhoRhsWith wSrc α K t u u1 l1 = -t ^ (-α) * (1 + K) * (pCoeff K u * u1) -
      t ^ (-α) * (aCoeff K u * l1) + wSrc t * rLCoeff α K u := by
  rw [eulerLogRhoRhsWith_apply]; dsimp [pCoeff, aCoeff, rLCoeff]; ring

private lemma hasDerivAt_phi_mul {φ φ' v g : ℝ → ℝ} {x : ℝ}
    (hφ : HasDerivAt φ (φ' (v x)) (v x)) (hv : HasDerivAt v (deriv v x) x)
    (hg : HasDerivAt g (deriv g x) x) :
    HasDerivAt (fun y ↦ φ (v y) * g y)
      (φ' (v x) * deriv v x * g x + φ (v x) * deriv g x) x :=
  (hφ.comp x hv).mul hg

private lemma hasDerivAt_phi_mul_deriv {φ φ' φ'' v g : ℝ → ℝ} {x : ℝ}
    (hφ : HasDerivAt φ (φ' (v x)) (v x)) (hφ' : HasDerivAt φ' (φ'' (v x)) (v x))
    (hv : HasDerivAt v (deriv v x) x) (hv' : HasDerivAt (deriv v) (deriv (deriv v) x) x)
    (hg : HasDerivAt g (deriv g x) x) (hg' : HasDerivAt (deriv g) (deriv (deriv g) x) x) :
    HasDerivAt (fun y ↦ φ' (v y) * deriv v y * g y + φ (v y) * deriv g y)
      (φ'' (v x) * deriv v x ^ 2 * g x + φ' (v x) * deriv (deriv v) x * g x +
        2 * φ' (v x) * deriv v x * deriv g x + φ (v x) * deriv (deriv g) x) x :=
  ((((hφ'.comp x hv).mul hv').mul hg).add ((hφ.comp x hv).mul hg')).congr_deriv (by
    dsimp only [Function.comp_apply, Pi.mul_apply]; ring)

/-- Exact first and second spatial derivatives of `eulerVelRhsWith` and `eulerLogRhoRhsWith`, plus
$C^1$ regularity of `eulerLogRhoRhsWith` and its first spatial derivative. -/
theorem spatial_derivs_eulerRhs {wSrc : ℝ → ℝ} {α K t : ℝ} {v L : ℝ → ℝ}
    (hv3 : ContDiff ℝ 3 v) (hL3 : ContDiff ℝ 3 L) (hden : ∀ x, 1 - K * v x ^ 2 ≠ 0) :
    (∀ x, iteratedDeriv 1 (fun y ↦ eulerVelRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) x =
      velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x)) ∧
    (∀ x, iteratedDeriv 2 (fun y ↦ eulerVelRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) x =
      velRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv (deriv (deriv v)) x)
        (deriv L x) (deriv (deriv L) x) (deriv (deriv (deriv L)) x)) ∧
    (∀ x, iteratedDeriv 1 (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) x =
      logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x)) ∧
    (∀ x, iteratedDeriv 2 (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) x =
      logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv (deriv (deriv v)) x)
        (deriv L x) (deriv (deriv L) x) (deriv (deriv (deriv L)) x)) ∧
    ContDiff ℝ 1 (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) ∧
    ContDiff ℝ 1 (iteratedDeriv 1
      (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y))) := by
  have hv1 : ContDiff ℝ 1 v := hv3.of_le (by norm_num)
  have hdv1 : ContDiff ℝ 1 (deriv v) := (contDiff_deriv_of_three hv3).of_le (by norm_num)
  have hddv1 := contDiff_deriv2_of_three hv3
  have hdL1 : ContDiff ℝ 1 (deriv L) := (contDiff_deriv_of_three hL3).of_le (by norm_num)
  have hddL1 := contDiff_deriv2_of_three hL3
  have hda {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x ↦ ((contDiff_one_iff_deriv.mp hf).1 x).hasDerivAt
  have hFv1 : ∀ x, HasDerivAt (fun y ↦ eulerVelRhsWith wSrc α K t (v y) (deriv v y) (deriv L y))
      (velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x)) x := fun x ↦ by
    simp_rw [eulerVelRhsWith_eq_coeffs]
    have ha := hasDerivAt_phi_mul (hasDerivAt_aCoeff (hden x)).1 (hda hv1 x) (hda hdv1 x)
    have hb := hasDerivAt_phi_mul (hasDerivAt_bCoeff (hden x)).1 (hda hv1 x) (hda hdL1 x)
    have hr := (hasDerivAt_rvCoeff (α := α) (hden x)).1.comp x (hda hv1 x)
    refine (((((hda hv1 x).const_mul _).sub (ha.const_mul _)).sub (hb.const_mul _)).add
      (hr.const_mul _)).congr_deriv (by dsimp [velRhs1]; ring)
  have hFv2 : ∀ x, HasDerivAt
      (fun y ↦ velRhs1 α K t (wSrc t) (v y) (deriv v y) (deriv (deriv v) y) (deriv L y)
        (deriv (deriv L) y))
      (velRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv (deriv (deriv v)) x)
        (deriv L x) (deriv (deriv L) x) (deriv (deriv (deriv L)) x)) x := fun x ↦ by
    have ha := hasDerivAt_phi_mul_deriv (hasDerivAt_aCoeff (hden x)).1
      (hasDerivAt_aCoeff (hden x)).2 (hda hv1 x) (hda hdv1 x) (hda hdv1 x) (hda hddv1 x)
    have hb := hasDerivAt_phi_mul_deriv (hasDerivAt_bCoeff (hden x)).1
      (hasDerivAt_bCoeff (hden x)).2 (hda hv1 x) (hda hdv1 x) (hda hdL1 x) (hda hddL1 x)
    have hr := ((hasDerivAt_rvCoeff (α := α) (hden x)).2.comp x (hda hv1 x)).mul (hda hdv1 x)
    rw [show (fun y ↦ velRhs1 α K t (wSrc t) (v y) (deriv v y) (deriv (deriv v) y) (deriv L y)
        (deriv (deriv L) y)) = fun y ↦ -(α * (1 - 3 * K) / t) * deriv v y - t ^ (-α) *
          (aCoeff₁ K (v y) * deriv v y * deriv v y + aCoeff K (v y) * deriv (deriv v) y) -
          t ^ (-α) * (K / (1 + K)) * (bCoeff₁ K (v y) * deriv v y * deriv L y +
            bCoeff K (v y) * deriv (deriv L) y) + wSrc t * (rvCoeff₁ α K (v y) * deriv v y) by
        ext y; dsimp [velRhs1]; ring]
    exact (((((hda hdv1 x).const_mul _).sub (ha.const_mul _)).sub (hb.const_mul _)).add
      (hr.const_mul _)).congr_deriv (by dsimp [velRhs2]; ring)
  have hFL1 : ∀ x, HasDerivAt (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y))
      (logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x)) x := fun x ↦ by
    simp_rw [eulerLogRhoRhsWith_eq_coeffs]
    have hp := hasDerivAt_phi_mul (hasDerivAt_pCoeff (hden x)).1 (hda hv1 x) (hda hdv1 x)
    have ha := hasDerivAt_phi_mul (hasDerivAt_aCoeff (hden x)).1 (hda hv1 x) (hda hdL1 x)
    have hr := (hasDerivAt_rLCoeff (α := α) (hden x)).1.comp x (hda hv1 x)
    exact (((hp.const_mul _).sub (ha.const_mul _)).add (hr.const_mul _)).congr_deriv
      (by dsimp [logRhoRhs1]; ring)
  have hFL2 : ∀ x, HasDerivAt
      (fun y ↦ logRhoRhs1 α K t (wSrc t) (v y) (deriv v y) (deriv (deriv v) y) (deriv L y)
        (deriv (deriv L) y))
      (logRhoRhs2 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv (deriv (deriv v)) x)
        (deriv L x) (deriv (deriv L) x) (deriv (deriv (deriv L)) x)) x := fun x ↦ by
    have hp := hasDerivAt_phi_mul_deriv (hasDerivAt_pCoeff (hden x)).1
      (hasDerivAt_pCoeff (hden x)).2 (hda hv1 x) (hda hdv1 x) (hda hdv1 x) (hda hddv1 x)
    have ha := hasDerivAt_phi_mul_deriv (hasDerivAt_aCoeff (hden x)).1
      (hasDerivAt_aCoeff (hden x)).2 (hda hv1 x) (hda hdv1 x) (hda hdL1 x) (hda hddL1 x)
    have hr := ((hasDerivAt_rLCoeff (α := α) (hden x)).2.comp x (hda hv1 x)).mul (hda hdv1 x)
    rw [show (fun y ↦ logRhoRhs1 α K t (wSrc t) (v y) (deriv v y) (deriv (deriv v) y) (deriv L y)
        (deriv (deriv L) y)) = fun y ↦ -t ^ (-α) * (1 + K) *
          (pCoeff₁ K (v y) * deriv v y * deriv v y + pCoeff K (v y) * deriv (deriv v) y) -
          t ^ (-α) * (aCoeff₁ K (v y) * deriv v y * deriv L y + aCoeff K (v y) * deriv (deriv L) y)
          + wSrc t * (rLCoeff₁ α K (v y) * deriv v y) by ext y; dsimp [logRhoRhs1]; ring]
    exact (((hp.const_mul _).sub (ha.const_mul _)).add (hr.const_mul _)).congr_deriv
      (by dsimp [logRhoRhs2]; ring)
  have hv1_eq : iteratedDeriv 1
      (fun y ↦ eulerVelRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) = fun x ↦
      velRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x) := by ext x; rw [iteratedDeriv_one]; exact (hFv1 x).deriv
  have hL1_eq : iteratedDeriv 1
      (fun y ↦ eulerLogRhoRhsWith wSrc α K t (v y) (deriv v y) (deriv L y)) = fun x ↦
      logRhoRhs1 α K t (wSrc t) (v x) (deriv v x) (deriv (deriv v) x) (deriv L x)
        (deriv (deriv L) x) := by ext x; rw [iteratedDeriv_one]; exact (hFL1 x).deriv
  have hcv := hv1.continuous; have hcv1 := hdv1.continuous; have hcv2 := hddv1.continuous
  have hcL1 := hdL1.continuous; have hcL2 := hddL1.continuous
  have hcv3 := hddv1.continuous_deriv_one; have hcL3 := hddL1.continuous_deriv_one
  have hcden2 : ∀ x, (1 - K * v x ^ 2) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hden x)
  have hcden3 : ∀ x, (1 - K * v x ^ 2) ^ 3 ≠ 0 := fun x ↦ pow_ne_zero 3 (hden x)
  have hcFL1 : Continuous (fun x ↦ logRhoRhs1 α K t (wSrc t) (v x) (deriv v x)
      (deriv (deriv v) x) (deriv L x) (deriv (deriv L) x)) := by
    dsimp [logRhoRhs1, pCoeff, pCoeff₁, aCoeff, aCoeff₁, rLCoeff₁]; fun_prop (disch := assumption)
  have hcFL2 : Continuous (fun x ↦ logRhoRhs2 α K t (wSrc t) (v x) (deriv v x)
      (deriv (deriv v) x) (deriv (deriv (deriv v)) x) (deriv L x) (deriv (deriv L) x)
      (deriv (deriv (deriv L)) x)) := by
    dsimp [logRhoRhs2, pCoeff, pCoeff₁, pCoeff₂, aCoeff, aCoeff₁, aCoeff₂, rLCoeff₁, rLCoeff₂]
    fun_prop (disch := assumption)
  refine ⟨fun x ↦ congr_fun hv1_eq x, fun x ↦ ?_, fun x ↦ congr_fun hL1_eq x, fun x ↦ ?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ, hv1_eq]; exact (hFv2 x).deriv
  · rw [iteratedDeriv_succ, hL1_eq]; exact (hFL2 x).deriv
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hFL1 x).differentiableAt,
      by rwa [show deriv _ = _ from funext fun x ↦ (hFL1 x).deriv]⟩
  · rw [hL1_eq, contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hFL2 x).differentiableAt,
      by rwa [show deriv _ = _ from funext fun x ↦ (hFL2 x).deriv]⟩

end Papers.arxiv_2405_03431
