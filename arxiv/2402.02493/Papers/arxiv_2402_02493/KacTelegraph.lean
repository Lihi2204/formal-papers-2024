module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_02493.IndicatorProcess

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Kac Telegraph Model, Characteristic Function Cauchy Problem, and Telegraph PDE

Formalizes Subsection 4.3 (one-dimensional random-velocity movement, Kac characteristic function,
second-order Cauchy problem, and inverse-Fourier telegraph equation) of Valery Doobko and Elena
Karachanskaya, *Indicator Random Processes and its Application for Modeling Open Stochastic Systems*
(`arXiv:2402.02493v1`).

## Main declarations

- **Kac displacement and characteristic function**: `kacForwardDisplacement`,
  `kacBackwardDisplacement`, `kacDisplacement`,
  `kacForwardDisplacement_add_kacBackwardDisplacement`,
  `kacForwardDisplacement_add_kacBackwardDisplacement_evenParityIndicator`,
  `kacDisplacement_evenParityIndicator_const`, `kacCharFun`,
  `kacCharFun_eq_integral_cexp_kacDisplacement`.
- **Initial condition `I(0) = 1` and discrepancy witness**: `kacCharFun_zero`,
  `kacCharFun_zero_ne_zero`, `erratum1_kacCharFun_zero_ne_zero`.
- **Repaired Kac Cauchy problem**: `kacAuxC`, `hasDerivWithinAt_kacCharFun_Ici`,
  `hasDerivWithinAt_kacAuxC_Ici`, `hasDerivAt_kacCharFun_zero`, `deriv_kacCharFun_zero`,
  `contDiffOn_kacCharFun_Ici`, `kacCharFun_derivWithin_ode_Ici`, `kacCharFun_deriv_ode_of_pos`,
  `kacCharFun_cauchyProblem`, `exists_homogeneousPoissonProcess_kacCharFun_cauchyProblem`.
- **Inverse Fourier transform and telegraph PDE**: `kacInverseFourierDensity`,
  `kacInverseFourierDensity_telegraph_pde`, `exists_kacInverseFourierDensity_telegraph_witness`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`):
  - Lines 420–438 (`\label{2012}`): `kacForwardDisplacement`, `kacBackwardDisplacement`,
    `kacDisplacement`, `kacForwardDisplacement_add_kacBackwardDisplacement`,
    `kacForwardDisplacement_add_kacBackwardDisplacement_evenParityIndicator`.
  - Lines 440–450 (`\label{2008}`): `kacDisplacement_evenParityIndicator_const`, `kacCharFun`,
    `kacCharFun_eq_integral_cexp_kacDisplacement`.
  - Lines 452–489 (`\label{th2}`, `\label{2009}`, `\label{2019}`): `kacAuxC`,
    `hasDerivWithinAt_kacCharFun_Ici`, `hasDerivAt_kacCharFun_zero`, `contDiffOn_kacCharFun_Ici`,
    `kacCharFun_derivWithin_ode_Ici`, `kacCharFun_deriv_ode_of_pos`, `kacCharFun_cauchyProblem`.
  - Lines 491–498 (Remark 2): `kacInverseFourierDensity`, `kacInverseFourierDensity_telegraph_pde`,
    `exists_kacInverseFourierDensity_telegraph_witness`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_02493

/-! ### Kac forward, backward, and total displacement processes -/

section KacDisplacement

variable {Ω : Type*}

/-- Forward displacement `x⁺(t, ω) = ∫_0^t χ(τ, ω) v(τ) dτ` when `χ = 1` with speed `v`. -/
def kacForwardDisplacement (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ τ in (0 : ℝ)..t, χ τ.toNNReal ω * v τ.toNNReal

/-- Function-level unfolding lemma for `kacForwardDisplacement`. -/
theorem kacForwardDisplacement_def (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) :
    kacForwardDisplacement χ v = fun t ω ↦ ∫ τ in (0 : ℝ)..t, χ τ.toNNReal ω * v τ.toNNReal := rfl

/-- Pointwise evaluation formula for `kacForwardDisplacement`. -/
@[simp, grind =]
theorem kacForwardDisplacement_apply (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) :
    kacForwardDisplacement χ v t ω = ∫ τ in (0 : ℝ)..t, χ τ.toNNReal ω * v τ.toNNReal := rfl

/-- Backward displacement `x⁻(t, ω) = ∫_0^t -(1 - χ(τ, ω)) v(τ) dτ` when `χ = 0` with speed `v`. -/
def kacBackwardDisplacement (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ τ in (0 : ℝ)..t, -(1 - χ τ.toNNReal ω) * v τ.toNNReal

/-- Function-level unfolding lemma for `kacBackwardDisplacement`. -/
theorem kacBackwardDisplacement_def (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) :
    kacBackwardDisplacement χ v =
      fun t ω ↦ ∫ τ in (0 : ℝ)..t, -(1 - χ τ.toNNReal ω) * v τ.toNNReal := rfl

/-- Pointwise evaluation formula for `kacBackwardDisplacement`. -/
@[simp, grind =]
theorem kacBackwardDisplacement_apply (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) :
    kacBackwardDisplacement χ v t ω = ∫ τ in (0 : ℝ)..t, -(1 - χ τ.toNNReal ω) * v τ.toNNReal := rfl

/-- Total Kac displacement `x(t, ω) = ∫_0^t (2 χ(τ, ω) - 1) v(τ) dτ`. -/
def kacDisplacement (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (2 * χ τ.toNNReal ω - 1) * v τ.toNNReal

/-- Function-level unfolding lemma for `kacDisplacement`. -/
theorem kacDisplacement_def (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) :
    kacDisplacement χ v =
      fun t ω ↦ ∫ τ in (0 : ℝ)..t, (2 * χ τ.toNNReal ω - 1) * v τ.toNNReal := rfl

/-- Pointwise evaluation formula for `kacDisplacement`. -/
@[simp, grind =]
theorem kacDisplacement_apply (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) :
    kacDisplacement χ v t ω = ∫ τ in (0 : ℝ)..t, (2 * χ τ.toNNReal ω - 1) * v τ.toNNReal := rfl

/-- Under interval integrability of the forward and backward velocity integrands on `0..t`, the
forward and backward displacements sum to the total displacement `x(t) = x⁺(t) + x⁻(t)`. -/
theorem kacForwardDisplacement_add_kacBackwardDisplacement (χ : ℝ≥0 → Ω → ℝ) (v : ℝ≥0 → ℝ)
    (t : ℝ) (ω : Ω)
    (hf : IntervalIntegrable (fun τ : ℝ ↦ χ τ.toNNReal ω * v τ.toNNReal) volume 0 t)
    (hb : IntervalIntegrable (fun τ : ℝ ↦ -(1 - χ τ.toNNReal ω) * v τ.toNNReal) volume 0 t) :
    kacForwardDisplacement χ v t ω + kacBackwardDisplacement χ v t ω =
      kacDisplacement χ v t ω := by
  rw [kacForwardDisplacement_apply, kacBackwardDisplacement_apply, kacDisplacement_apply,
    ← intervalIntegral.integral_add hf hb]
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring

private lemma intervalIntegrable_comp_monotone_nat {N_path : ℝ≥0 → ℕ} (hmono : Monotone N_path)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ φ (N_path τ.toNNReal : ℝ)) volume a b := by
  have hmonoR : Monotone (fun τ : ℝ ↦ (N_path τ.toNNReal : ℝ)) := fun x y hxy ↦
    Nat.cast_le.mpr (hmono (Real.toNNReal_mono hxy))
  rw [intervalIntegrable_iff]
  have : Fact (volume (uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact Integrable.of_bound (hφ.measurable.comp hmonoR.measurable).aestronglyMeasurable B
    (.of_forall fun τ ↦ hB _)

private lemma norm_cos_pi_mul_real_le (x c : ℝ) : ‖Real.cos (Real.pi * x) * c‖ ≤ |c| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg c) (Real.abs_cos_le_one _)

private lemma intervalIntegrable_cos_pi_mul {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s ↦ N s ω)) (c a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) volume a b :=
  intervalIntegrable_comp_monotone_nat hmono (fun x ↦ Real.cos (Real.pi * x) * c)
    (by fun_prop) |c| (fun x ↦ norm_cos_pi_mul_real_le x c) a b

/-- For `χ(s, ω) = evenParityIndicator (N s ω)` of any monotone path `s ↦ N s ω` and constant speed
`v = c`, forward and backward displacements sum unconditionally to the total displacement. -/
theorem kacForwardDisplacement_add_kacBackwardDisplacement_evenParityIndicator
    (N : ℝ≥0 → Ω → ℕ) (c t : ℝ) {ω : Ω} (hmono : Monotone (fun s ↦ N s ω)) :
    kacForwardDisplacement (fun s ω' ↦ evenParityIndicator (N s ω')) (fun _ ↦ c) t ω +
      kacBackwardDisplacement (fun s ω' ↦ evenParityIndicator (N s ω')) (fun _ ↦ c) t ω =
      kacDisplacement (fun s ω' ↦ evenParityIndicator (N s ω')) (fun _ ↦ c) t ω := by
  have hc := intervalIntegrable_cos_pi_mul hmono c 0 t
  apply kacForwardDisplacement_add_kacBackwardDisplacement
  · convert (intervalIntegrable_const (c := (1 / 2 : ℝ) * c)).add (hc.const_mul (1 / 2)) using 2
    rw [evenParityIndicator_def]; ring
  · convert (intervalIntegrable_const (c := -(1 / 2 : ℝ) * c)).add (hc.const_mul (1 / 2)) using 2
    rw [evenParityIndicator_def]; ring

/-- For `χ(s, ω) = evenParityIndicator (N s ω)` and constant speed `v = c`, the total Kac
displacement simplifies to `∫_0^t cos(π N(τ)) c dτ`. -/
theorem kacDisplacement_evenParityIndicator_const (N : ℝ≥0 → Ω → ℕ) (c t : ℝ) (ω : Ω) :
    kacDisplacement (fun s ω' ↦ evenParityIndicator (N s ω')) (fun _ ↦ c) t ω =
      ∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c := by
  rw [kacDisplacement_apply]; simp_rw [two_mul_evenParityIndicator_sub_one]

private def kacExpIntegrand (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * (β : ℂ) *
    (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ))

private def kacCosExpIntegrand (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) (ω : Ω) : ℂ :=
  (Real.cos (Real.pi * (N t.toNNReal ω : ℝ)) : ℂ) * kacExpIntegrand N c β t ω

private lemma norm_kacExpIntegrand (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) (ω : Ω) :
    ‖kacExpIntegrand N c β t ω‖ = 1 := by
  unfold kacExpIntegrand
  set x : ℝ := ∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c
  rw [show Complex.I * (β : ℂ) * (x : ℂ) = ((β * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (β * x)

private lemma norm_cos_pi_mul_nat_complex (n : ℕ) :
    ‖(Real.cos (Real.pi * (n : ℝ)) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, cos_pi_mul_nat, abs_pow, abs_neg, abs_one, one_pow]

private lemma norm_kacCosExpIntegrand (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) (ω : Ω) :
    ‖kacCosExpIntegrand N c β t ω‖ = 1 := by
  unfold kacCosExpIntegrand
  rw [norm_mul, norm_cos_pi_mul_nat_complex, norm_kacExpIntegrand, one_mul]

private lemma gridPoint_mem_Iic {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (k : Fin (m + 1)) :
    (((k : ℕ) : ℝ) * t / ((m : ℝ) + 1)).toNNReal ∈ Iic t.toNNReal := by
  change (((k : ℕ) : ℝ) * t / ((m : ℝ) + 1)).toNNReal ≤ t.toNNReal
  apply Real.toNNReal_mono
  have hk_le : ((k : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt k.isLt
  rw [div_le_iff₀ (by positivity)]; nlinarith

private def riemannApprox (c t : ℝ) (ht : 0 ≤ t) (m : ℕ) (path : Iic t.toNNReal → ℕ) : ℝ :=
  ∑ k : Fin (m + 1), (t / ((m : ℝ) + 1)) *
    (Real.cos (Real.pi *
      (path ⟨(((k : ℕ) : ℝ) * t / ((m : ℝ) + 1)).toNNReal, gridPoint_mem_Iic ht k⟩ : ℝ)) * c)

private lemma tendsto_riemannApprox_of_monotone {N : ℝ≥0 → Ω → ℕ} (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ω : Ω} (hmono : Monotone (fun u ↦ N u ω)) :
    Tendsto (fun m ↦ riemannApprox c t ht m (fun u ↦ N u ω)) atTop
      (nhds (∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c)) := by
  let g : ℝ → ℝ := fun τ ↦ Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v :=
    intervalIntegrable_cos_pi_mul hmono c
  have hbound : ∀ m : ℕ,
      dist (riemannApprox c t ht m (fun u ↦ N u ω)) (∫ τ in (0 : ℝ)..t, g τ) ≤
        (2 * |c| * t * (N t.toNNReal ω : ℝ)) / ((m : ℝ) + 1) := by
    intro m
    let M : ℝ := (m : ℝ) + 1
    have hM : 0 < M := by positivity
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / M
    have ha0 : a 0 = 0 := by simp [a]
    have ha_end : a (m + 1) = t := by dsimp [a, M]; push_cast; exact mul_div_cancel_left₀ t hM.ne'
    have ha_sub : ∀ k : ℕ, a (k + 1) - a k = t / M := fun k ↦ by dsimp [a]; push_cast; ring
    have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by linarith [ha_sub k, div_nonneg ht hM.le]
    have hsum_int : (∫ τ in (0 : ℝ)..t, g τ) =
        ∑ k ∈ Finset.range (m + 1), ∫ τ in a k..a (k + 1), g τ := by
      rw [← ha0, ← ha_end]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hg_int _ _).symm
    have hsum_riem : riemannApprox c t ht m (fun u ↦ N u ω) =
        ∑ k ∈ Finset.range (m + 1), ∫ τ in a k..a (k + 1), g (a k) := by
      change (∑ k : Fin (m + 1), (t / M) * g (a (k : ℕ))) = _
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (t / M) * g (a n)) (m + 1)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, ha_sub k]
    rw [Real.dist_eq, abs_sub_comm, hsum_int, hsum_riem, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k ∈ Finset.range (m + 1),
        |(∫ τ in a k..a (k + 1), g τ) - (∫ τ in a k..a (k + 1), g (a k))| ≤
          2 * |c| * (t / M) *
            ((N (a (k + 1)).toNNReal ω : ℝ) - (N (a k).toNNReal ω : ℝ)) := by
      intro k _
      rw [← intervalIntegral.integral_sub (hg_int _ _) intervalIntegrable_const]
      have hN_le : N (a k).toNNReal ω ≤ N (a (k + 1)).toNNReal ω :=
        hmono (Real.toNNReal_mono (ha_le k))
      by_cases hjump : N (a (k + 1)).toNNReal ω = N (a k).toNNReal ω
      · have hcongr : EqOn (fun τ ↦ g τ - g (a k)) (fun _ ↦ (0 : ℝ)) (uIcc (a k) (a (k + 1))) := by
          intro τ hτ; rw [uIcc_of_le (ha_le k)] at hτ
          have heqN : N τ.toNNReal ω = N (a k).toNNReal ω :=
            le_antisymm ((hmono (Real.toNNReal_mono hτ.2)).trans hjump.le)
              (hmono (Real.toNNReal_mono hτ.1))
          simp [g, heqN]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, abs_zero,
          hjump, sub_self, mul_zero]
      · have hdiff_ge : (1 : ℝ) ≤ (N (a (k + 1)).toNNReal ω : ℝ) - (N (a k).toNNReal ω : ℝ) := by
          have : (N (a k).toNNReal ω : ℝ) + 1 ≤ (N (a (k + 1)).toNNReal ω : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hN_le (Ne.symm hjump))
          linarith
        have hnorm_sub : ∀ τ ∈ uIoc (a k) (a (k + 1)), ‖g τ - g (a k)‖ ≤ 2 * |c| := fun τ _ ↦ by
          linarith [norm_sub_le (g τ) (g (a k)), norm_cos_pi_mul_real_le (N τ.toNNReal ω) c,
            norm_cos_pi_mul_real_le (N (a k).toNNReal ω) c]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_sub
        rw [Real.norm_eq_abs, ha_sub k, abs_of_nonneg (div_nonneg ht hM.le)] at hint_le
        exact hint_le.trans (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg c)) (div_nonneg ht hM.le)) hdiff_ge)
    have hN0 : (0 : ℝ) ≤ (N (0 : ℝ).toNNReal ω : ℝ) := Nat.cast_nonneg _
    calc |∑ k ∈ Finset.range (m + 1),
            ((∫ τ in a k..a (k + 1), g τ) - (∫ τ in a k..a (k + 1), g (a k)))|
        ≤ ∑ k ∈ Finset.range (m + 1), 2 * |c| * (t / M) *
            ((N (a (k + 1)).toNNReal ω : ℝ) - (N (a k).toNNReal ω : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      _ = 2 * |c| * (t / M) * ((N t.toNNReal ω : ℝ) - (N (0 : ℝ).toNNReal ω : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (N (a k).toNNReal ω : ℝ)),
            ha_end, ha0]
      _ ≤ 2 * |c| * (t / M) * (N t.toNNReal ω : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * |c| * t * (N t.toNNReal ω : ℝ)) / ((m : ℝ) + 1) := by dsimp [M]; ring
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma norm_cexp_I_mul_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ 2 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have hz : ‖Complex.I * (θ : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hθ
    have h := Complex.exp_bound_sq 0 (Complex.I * (θ : ℂ)) hz
    simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul,
      norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    linarith [sq_nonneg θ]
  · push Not at hθ
    have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
      simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have h2 : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq : |θ| ≤ θ ^ 2 := by rw [← sq_abs]; nlinarith
    linarith [norm_sub_le (Complex.exp (Complex.I * (θ : ℂ)) - 1) (Complex.I * (θ : ℂ))]

private lemma norm_kacExpIntegrand_rem_pointwise {N : ℝ≥0 → Ω → ℕ} (c β : ℝ) {s u : ℝ}
    (hsu : s ≤ u) {ω : Ω} (hmono : Monotone (fun v ↦ N v ω)) :
    ‖kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω‖ ≤ |β| * |c| * (u - s) ∧
    (N u.toNNReal ω = N s.toNNReal ω →
      ‖kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω -
          ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacCosExpIntegrand N c β s ω)‖ ≤
        2 * β ^ 2 * c ^ 2 * (u - s) ^ 2) := by
  let g : ℝ → ℝ := fun τ ↦ Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := intervalIntegrable_cos_pi_mul hmono c
  let Xs : ℝ := ∫ τ in (0 : ℝ)..s, g τ
  let ΔX : ℝ := ∫ τ in s..u, g τ
  have hXu : (∫ τ in (0 : ℝ)..u, g τ) = Xs + ΔX :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 s) (hg_int s u)).symm
  have hΔX_le : |ΔX| ≤ |c| * (u - s) := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (f := g)
      fun τ _ ↦ norm_cos_pi_mul_real_le (N τ.toNNReal ω) c
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsu)] at h2
  have hexp_u : kacExpIntegrand N c β u ω =
      kacExpIntegrand N c β s ω * Complex.exp (Complex.I * ((β * ΔX : ℝ) : ℂ)) := by
    unfold kacExpIntegrand
    change Complex.exp (Complex.I * (β : ℂ) * (((∫ τ in (0 : ℝ)..u, g τ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ) * (Xs : ℂ)) *
        Complex.exp (Complex.I * ((β * ΔX : ℝ) : ℂ))
    rw [hXu, ← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨?_, fun hN_eq ↦ ?_⟩
  · rw [hexp_u, show kacExpIntegrand N c β s ω * Complex.exp (Complex.I * ((β * ΔX : ℝ) : ℂ)) -
        kacExpIntegrand N c β s ω =
        kacExpIntegrand N c β s ω * (Complex.exp (Complex.I * ((β * ΔX : ℝ) : ℂ)) - 1) by ring,
      norm_mul, norm_kacExpIntegrand, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hΔX_le (abs_nonneg β)).trans_eq (by ring)
  · have hΔX_eq : ΔX = (u - s) * (Real.cos (Real.pi * (N s.toNNReal ω : ℝ)) * c) := by
      have hcongr : EqOn g (fun _ ↦ Real.cos (Real.pi * (N s.toNNReal ω : ℝ)) * c) (uIcc s u) := by
        intro τ hτ; rw [uIcc_of_le hsu] at hτ
        have heq : N τ.toNNReal ω = N s.toNNReal ω :=
          le_antisymm ((hmono (Real.toNNReal_mono hτ.2)).trans hN_eq.le)
            (hmono (Real.toNNReal_mono hτ.1))
        simp [g, heq]
      dsimp [ΔX]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hfactor : kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω -
        ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacCosExpIntegrand N c β s ω) =
        kacExpIntegrand N c β s ω *
          (Complex.exp (Complex.I * ((β * ΔX : ℝ) : ℂ)) - 1 - Complex.I * ((β * ΔX : ℝ) : ℂ)) := by
      rw [hexp_u]; unfold kacCosExpIntegrand; rw [hΔX_eq]; push_cast; ring
    rw [hfactor, norm_mul, norm_kacExpIntegrand, one_mul]
    have hsq : ΔX ^ 2 ≤ c ^ 2 * (u - s) ^ 2 := by
      rw [← sq_abs ΔX, ← sq_abs c, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg ΔX) hΔX_le 2
    refine (norm_cexp_I_mul_sub_one_sub_le (β * ΔX)).trans ?_
    nlinarith [sq_nonneg β]

end KacDisplacement

/-! ### Kac characteristic function, initial value `I(0) = 1`, and discrepancy counterexample -/

section KacCharFunDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Characteristic function `I(t) = E[exp(i β ∫_0^t cos(π N(τ)) c dτ)]` of the Kac displacement
process driven by a counting process `N` at constant speed `c` and Fourier parameter `β`. -/
def kacCharFun (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
    (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P

/-- Function-level unfolding lemma for `kacCharFun`. -/
theorem kacCharFun_def (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β : ℝ) :
    kacCharFun N P c β = fun (t : ℝ) ↦ ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
      (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P := rfl

/-- Pointwise evaluation formula for `kacCharFun`. -/
@[simp, grind =]
theorem kacCharFun_apply (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) :
    kacCharFun N P c β t = ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
      (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P := rfl

/-- Identification of `kacCharFun` with the characteristic function of `kacDisplacement` for the
even-parity indicator `evenParityIndicator (N s ω)` and constant speed `c`. -/
theorem kacCharFun_eq_integral_cexp_kacDisplacement (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω)
    (c β t : ℝ) :
    kacCharFun N P c β t =
      ∫ ω, Complex.exp (Complex.I * (β : ℂ) *
        (kacDisplacement (fun s ω' ↦ evenParityIndicator (N s ω')) (fun _ ↦ c) t ω : ℂ)) ∂P := by
  rw [kacCharFun_apply]; simp_rw [kacDisplacement_evenParityIndicator_const]

/-- Auxiliary cosine-weighted functional
`C(t) = E[cos(π N(t)) exp(i β ∫_0^t cos(π N(τ)) c dτ)]` governing the first derivative of
`kacCharFun` on `[0, ∞)`. -/
def kacAuxC (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) : ℂ :=
  ∫ ω, (Real.cos (Real.pi * (N t.toNNReal ω : ℝ)) : ℂ) *
    Complex.exp (Complex.I * (β : ℂ) *
      (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P

/-- Function-level unfolding lemma for `kacAuxC`. -/
theorem kacAuxC_def (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β : ℝ) :
    kacAuxC N P c β = fun (t : ℝ) ↦ ∫ ω, (Real.cos (Real.pi * (N t.toNNReal ω : ℝ)) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) *
        (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P := rfl

/-- Pointwise evaluation formula for `kacAuxC`. -/
@[simp, grind =]
theorem kacAuxC_apply (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) :
    kacAuxC N P c β t = ∫ ω, (Real.cos (Real.pi * (N t.toNNReal ω : ℝ)) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) *
        (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ)) ∂P := rfl

/-- On any probability space `(Ω, P)`, `kacCharFun N P c β 0 = 1` for every counting process `N`
and real parameters `c, β`. -/
theorem kacCharFun_zero (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (c β : ℝ) :
    kacCharFun N P c β 0 = 1 := by simp

/-- On any probability space `(Ω, P)`, `kacCharFun N P c β 0 ≠ 0`. -/
theorem kacCharFun_zero_ne_zero (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (c β : ℝ) : kacCharFun N P c β 0 ≠ 0 := by rw [kacCharFun_zero]; exact one_ne_zero

/-- Concrete counterexample refuting the literal initial condition `I(0) = 0` on a genuine
homogeneous Poisson process model (`r = 1 > 0`, `c = 1 > 0`, `β = 1 ≠ 0`, `N 0 = 0` everywhere). -/
theorem erratum1_kacCharFun_zero_ne_zero :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P : @Measure Ω' mΩ')
      (_ : @IsProbabilityMeasure Ω' mΩ' P) (N : ℝ≥0 → Ω' → ℕ) (r : ℝ≥0) (c β : ℝ),
      Nontrivial Ω' ∧ (0 : ℝ≥0) < r ∧ 0 < c ∧ β ≠ 0 ∧
      IsHomogeneousPoissonProcess N r P ∧ (∀ ω, N 0 ω = 0) ∧
      kacCharFun N P c β 0 ≠ 0 := by
  obtain ⟨Ω', mΩ', P, hP, N, hnt, hN, h0⟩ := exists_homogeneousPoissonProcess_model 1
  exact ⟨Ω', mΩ', P, hP, N, 1, 1, 1, hnt, zero_lt_one, zero_lt_one, one_ne_zero, hN, h0,
    kacCharFun_zero_ne_zero N P 1 1⟩

end KacCharFunDefs

/-! ### Repaired Cauchy problem for `kacCharFun` under a homogeneous Poisson process -/

section KacCauchyProblem

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {P : Measure Ω}

private lemma integral_kacExpIntegrand_eq (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) :
    ∫ ω, kacExpIntegrand N c β t ω ∂P = kacCharFun N P c β t := by
  simp only [kacCharFun_apply, kacExpIntegrand]

private lemma integral_kacCosExpIntegrand_eq (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) (c β t : ℝ) :
    ∫ ω, kacCosExpIntegrand N c β t ω ∂P = kacAuxC N P c β t := by
  simp only [kacAuxC_apply, kacCosExpIntegrand, kacExpIntegrand]

private lemma measurable_riemannApprox (c t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    Measurable (riemannApprox c t ht m) := by
  unfold riemannApprox
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  let idx : Iic t.toNNReal :=
    ⟨(((k : ℕ) : ℝ) * t / ((m : ℝ) + 1)).toNNReal, gridPoint_mem_Iic ht k⟩
  exact (measurable_of_countable (fun n : ℕ ↦
    (t / ((m : ℝ) + 1)) * (Real.cos (Real.pi * (n : ℝ)) * c))).comp (measurable_pi_apply idx)

private def cexpApprox (c β t : ℝ) (ht : 0 ≤ t) (m : ℕ) (path : Iic t.toNNReal → ℕ) : ℂ :=
  Complex.exp (Complex.I * (β : ℂ) * (riemannApprox c t ht m path : ℂ))

private lemma measurable_cexpApprox (c β t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    Measurable (cexpApprox c β t ht m) := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (x : ℂ))) := by fun_prop
  exact hc.measurable.comp (measurable_riemannApprox c t ht m)

private lemma norm_cexpApprox (c β t : ℝ) (ht : 0 ≤ t) (m : ℕ) (path : Iic t.toNNReal → ℕ) :
    ‖cexpApprox c β t ht m path‖ = 1 := by
  unfold cexpApprox; set x : ℝ := riemannApprox c t ht m path
  rw [show Complex.I * (β : ℂ) * (x : ℂ) = ((β * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (β * x)

omit [MeasurableSpace Ω] in
private lemma tendsto_cexpApprox_of_monotone (c β : ℝ) {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hmono : Monotone (fun u ↦ N u ω)) :
    Tendsto (fun m ↦ cexpApprox c β t ht m (fun u ↦ N u ω)) atTop
      (nhds (kacExpIntegrand N c β t ω)) := by
  have hc : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (x : ℂ))) := by fun_prop
  exact (hc.tendsto _).comp (tendsto_riemannApprox_of_monotone c ht hmono)

private lemma integrable_kacExpIntegrand (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (kacExpIntegrand N c β t) P := by
  have := hN.isProbabilityMeasure
  have hmeas_hist : Measurable (fun ω (u : Iic t.toNNReal) ↦ N u ω) :=
    measurable_pi_iff.mpr fun u ↦ hN.measurable u
  exact Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun m ↦ ((measurable_cexpApprox c β t ht m).comp hmeas_hist).aestronglyMeasurable)
    (hN.ae_monotone.mono fun _ hmono ↦ tendsto_cexpApprox_of_monotone c β ht hmono)) 1
    (.of_forall fun ω ↦ (norm_kacExpIntegrand N c β t ω).le)

private lemma integrable_kacCosExpIntegrand (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (kacCosExpIntegrand N c β t) P := by
  have := hN.isProbabilityMeasure
  exact Integrable.of_bound (((measurable_of_countable (fun n : ℕ ↦
      (Real.cos (Real.pi * (n : ℝ)) : ℂ))).comp (hN.measurable t.toNNReal)).aestronglyMeasurable.mul
      (integrable_kacExpIntegrand hN c β ht).aestronglyMeasurable) 1
    (.of_forall fun ω ↦ (norm_kacCosExpIntegrand N c β t ω).le)

private lemma indepFun_increment_hist (hN : IsHomogeneousPoissonProcess N r P)
    {s u : ℝ≥0} (hsu : s ≤ u) {α : Type*} [MeasurableSpace α]
    {f : ℕ → α} (hf : Measurable f) {g : (Iic s → ℕ) → α} (hg : Measurable g) :
    IndepFun (fun ω ↦ f (N u ω - N s ω)) (fun ω ↦ g (fun v ↦ N v ω)) P := by
  have hind := hN.hasIndepIncrements.indepFun_shift_nat hN.measurable hN.ae_zero hN.ae_monotone s
  have h1 : Measurable (fun z : ℝ≥0 → ℕ ↦ f (z (u - s))) := hf.comp (measurable_pi_apply (u - s))
  have hcomp := hind.comp h1 hg
  have heq : ((fun z : ℝ≥0 → ℕ ↦ f (z (u - s))) ∘ fun ω d ↦ N (s + d) ω - N s ω) =
      fun ω ↦ f (N u ω - N s ω) := by
    ext ω; dsimp only [Function.comp_apply]; rw [add_tsub_cancel_of_le hsu]
  rwa [heq] at hcomp

private def kacHistoryApprox (c β s : ℝ) (hs : 0 ≤ s) (m : ℕ) (path : Iic s.toNNReal → ℕ) : ℂ :=
  (Real.cos (Real.pi * (path ⟨s.toNNReal, le_rfl⟩ : ℝ)) : ℂ) * cexpApprox c β s hs m path

private def kacCosSubOne (n : ℕ) : ℂ := ((Real.cos (Real.pi * (n : ℝ)) - 1 : ℝ) : ℂ)

private lemma norm_kacCosSubOne_le (n : ℕ) : ‖kacCosSubOne n‖ ≤ 2 := by
  unfold kacCosSubOne; rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (Real.pi * (n : ℝ))],
    by linarith [Real.cos_le_one (Real.pi * (n : ℝ))]⟩

private lemma integral_cos_sub_one_mul_kacCosExpIntegrand
    (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    ∫ ω, ((Real.cos (Real.pi * ((N u.toNNReal ω - N s.toNNReal ω : ℕ) : ℝ)) - 1 : ℝ) : ℂ) *
        kacCosExpIntegrand N c β s ω ∂P =
      ((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 : ℝ) : ℂ) * kacAuxC N P c β s := by
  have := hN.isProbabilityMeasure
  have hsu_nn : s.toNNReal ≤ u.toNNReal := Real.toNNReal_mono hsu
  have hΔ_meas : Measurable fun ω ↦ kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) :=
    (measurable_of_countable kacCosSubOne).comp
      ((hN.measurable u.toNNReal).sub (hN.measurable s.toNNReal))
  have hΦ_meas : ∀ m : ℕ, Measurable (kacHistoryApprox c β s hs m) := fun m ↦
    ((measurable_of_countable (fun n : ℕ ↦ (Real.cos (Real.pi * (n : ℝ)) : ℂ))).comp
      (measurable_pi_apply (⟨s.toNNReal, le_rfl⟩ : Iic s.toNNReal))).mul
      (measurable_cexpApprox c β s hs m)
  have hF_meas : ∀ m : ℕ, Measurable fun ω ↦ kacHistoryApprox c β s hs m (fun v ↦ N v ω) :=
    fun m ↦ (hΦ_meas m).comp (measurable_pi_iff.mpr fun v ↦ hN.measurable v)
  have hF_norm : ∀ m ω, ‖kacHistoryApprox c β s hs m (fun v ↦ N v ω)‖ ≤ 1 := fun m ω ↦ by
    unfold kacHistoryApprox; rw [norm_mul, norm_cos_pi_mul_nat_complex, norm_cexpApprox, one_mul]
  have hmul_m : ∀ m : ℕ,
      ∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) *
        kacHistoryApprox c β s hs m (fun v ↦ N v ω) ∂P =
        (∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) ∂P) *
          ∫ ω, kacHistoryApprox c β s hs m (fun v ↦ N v ω) ∂P := fun m ↦
    (indepFun_increment_hist hN hsu_nn (measurable_of_countable kacCosSubOne)
      (hΦ_meas m)).integral_fun_mul_eq_mul_integral hΔ_meas.aestronglyMeasurable
      (hF_meas m).aestronglyMeasurable
  have htend_F : ∀ᵐ ω ∂P, Tendsto (fun m ↦ kacHistoryApprox c β s hs m (fun v ↦ N v ω)) atTop
      (nhds (kacCosExpIntegrand N c β s ω)) :=
    hN.ae_monotone.mono fun ω hmono ↦
      tendsto_const_nhds.mul (tendsto_cexpApprox_of_monotone c β hs hmono)
  have htend_lhs : Tendsto (fun m ↦ ∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) *
      kacHistoryApprox c β s hs m (fun v ↦ N v ω) ∂P) atTop
      (nhds (∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) *
        kacCosExpIntegrand N c β s ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun m ↦ (hΔ_meas.mul (hF_meas m)).aestronglyMeasurable) (integrable_const 2)
      (fun m ↦ .of_forall fun ω ↦ by
        rw [norm_mul]
        exact (mul_le_mul (norm_kacCosSubOne_le _) (hF_norm m ω) (norm_nonneg _)
          (by norm_num)).trans (by norm_num))
      (htend_F.mono fun ω hω ↦ tendsto_const_nhds.mul hω)
  have htend_rhs : Tendsto (fun m ↦ (∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) ∂P) *
      ∫ ω, kacHistoryApprox c β s hs m (fun v ↦ N v ω) ∂P) atTop
      (nhds ((∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) ∂P) *
        ∫ ω, kacCosExpIntegrand N c β s ω ∂P)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hF_meas m).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ .of_forall fun ω ↦ hF_norm m ω) htend_F)
  have heq_lim := tendsto_nhds_unique htend_lhs (by simp_rw [hmul_m]; exact htend_rhs)
  have hΔ_int_val : ∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) ∂P =
      ((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 : ℝ) : ℂ) := by
    unfold kacCosSubOne; rw [integral_complex_ofReal]
    have hlaw := hN.hasLaw_sub hsu_nn
    have hint_cos : Integrable (fun ω ↦
        Real.cos (Real.pi * ((N u.toNNReal ω - N s.toNNReal ω : ℕ) : ℝ))) P :=
      Integrable.of_bound
        (((measurable_of_countable (fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ)))).comp
          ((hN.measurable u.toNNReal).sub (hN.measurable s.toNNReal))).aestronglyMeasurable) 1
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [integral_sub hint_cos (integrable_const 1),
      integral_cos_pi_mul_of_hasLaw_poissonMeasure hlaw,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    congr 3
    rw [NNReal.coe_mul, NNReal.coe_sub hsu_nn, Real.coe_toNNReal u (hs.trans hsu),
      Real.coe_toNNReal s hs]; ring
  change ∫ ω, kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) *
      kacCosExpIntegrand N c β s ω ∂P = _
  rw [heq_lim, hΔ_int_val, integral_kacCosExpIntegrand_eq]

private lemma abs_rexp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ 2 * x ^ 2 := by
  by_cases hx1 : x ≤ 1
  · have hz : ‖(-(x : ℂ))‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]; exact hx1
    have h := Complex.exp_bound_sq 0 (-(x : ℂ)) hz
    simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    have hcast : (((Real.exp (-x) - 1 + x : ℝ) : ℂ)) =
        Complex.exp (-(x : ℂ)) - 1 - (-(x : ℂ)) := by
      rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_one, sub_neg_eq_add]
    have habs : |Real.exp (-x) - 1 + x| ≤ x ^ 2 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]; exact h
    linarith [sq_nonneg x]
  · push Not at hx1
    have hexp_pos : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]; nlinarith

private lemma prob_sub_ne_zero_le (hN : IsHomogeneousPoissonProcess N r P)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    P.real {ω | N u.toNNReal ω - N s.toNNReal ω ≠ 0} ≤ (r : ℝ) * (u - s) := by
  have := hN.isProbabilityMeasure
  have hsu_nn : s.toNNReal ≤ u.toNNReal := Real.toNNReal_mono hsu
  have hm : Measurable (fun ω ↦ N u.toNNReal ω - N s.toNNReal ω) :=
    (hN.measurable u.toNNReal).sub (hN.measurable s.toNNReal)
  have hpre_meas : MeasurableSet {ω | N u.toNNReal ω - N s.toNNReal ω = 0} :=
    hm (measurableSet_singleton 0)
  change P.real {ω | N u.toNNReal ω - N s.toNNReal ω = 0}ᶜ ≤ _
  rw [measureReal_compl hpre_meas, probReal_univ]
  have hlaw := hN.hasLaw_sub hsu_nn
  have hp0 : P.real {ω | N u.toNNReal ω - N s.toNNReal ω = 0} =
      Real.exp (-(r : ℝ) * (u - s)) := by
    change P.real ((fun ω ↦ N u.toNNReal ω - N s.toNNReal ω) ⁻¹' {0}) = _
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_singleton 0), hlaw.map_eq, ← measureReal_def, poissonMeasure_real_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]; congr 1
    rw [NNReal.coe_mul, NNReal.coe_sub hsu_nn, Real.coe_toNNReal u (hs.trans hsu),
      Real.coe_toNNReal s hs]; ring
  rw [hp0]; linarith [Real.add_one_le_exp (-(r : ℝ) * (u - s))]

private lemma norm_kacCharFun_le_one [IsProbabilityMeasure P] (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) :
    ‖kacCharFun N P c β t‖ ≤ 1 := by
  rw [← integral_kacExpIntegrand_eq]
  refine (norm_integral_le_of_norm_le (integrable_const 1)
    (.of_forall fun ω ↦ (norm_kacExpIntegrand N c β t ω).le)).trans ?_
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma norm_kacAuxC_le_one [IsProbabilityMeasure P] (N : ℝ≥0 → Ω → ℕ) (c β t : ℝ) :
    ‖kacAuxC N P c β t‖ ≤ 1 := by
  rw [← integral_kacCosExpIntegrand_eq]
  refine (norm_integral_le_of_norm_le (integrable_const 1)
    (.of_forall fun ω ↦ (norm_kacCosExpIntegrand N c β t ω).le)).trans ?_
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma norm_integral_rem_indicator_le (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) {H : Ω → ℂ}
    (hH : ∀ᵐ ω ∂P, ‖H ω‖ ≤ 2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 +
      {ω' | N u.toNNReal ω' - N s.toNNReal ω' ≠ 0}.indicator
        (fun _ ↦ 2 * |β| * |c| * (u - s)) ω) :
    ‖∫ ω, H ω ∂P‖ ≤ (2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ)) * (u - s) ^ 2 := by
  have := hN.isProbabilityMeasure
  let S_ne : Set Ω := {ω | N u.toNNReal ω - N s.toNNReal ω ≠ 0}
  have hS_meas : MeasurableSet S_ne :=
    (((hN.measurable u.toNNReal).sub (hN.measurable s.toNNReal)) (measurableSet_singleton 0)).compl
  let B : Ω → ℝ := fun ω ↦
    2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 + S_ne.indicator (fun _ ↦ 2 * |β| * |c| * (u - s)) ω
  have hB_int : Integrable B P :=
    (integrable_const _).add ((integrable_const _).indicator hS_meas)
  calc ‖∫ ω, H ω ∂P‖
      ≤ ∫ ω, B ω ∂P := norm_integral_le_of_norm_le hB_int hH
    _ = 2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 + P.real S_ne * (2 * |β| * |c| * (u - s)) := by
        dsimp [B]
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_meas),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_indicator_const _ hS_meas, smul_eq_mul]
    _ ≤ 2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 +
          ((r : ℝ) * (u - s)) * (2 * |β| * |c| * (u - s)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (prob_sub_ne_zero_le hN hs hsu)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg β)) (abs_nonneg c))
            (sub_nonneg.mpr hsu))) _
    _ = (2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ)) * (u - s) ^ 2 := by ring

private lemma norm_kconst_eq (c β : ℝ) {s u : ℝ} (hsu : s ≤ u) :
    ‖((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ))‖ = |β| * |c| * (u - s) := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hsu), Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  ring

private lemma norm_kacCharFun_sub_le (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    ‖kacCharFun N P c β u - kacCharFun N P c β s -
        ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacAuxC N P c β s)‖ ≤
      (2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ)) * (u - s) ^ 2 := by
  have hint_u := integrable_kacExpIntegrand hN c β (hs.trans hsu)
  have hint_s := integrable_kacExpIntegrand hN c β hs
  have hint_cs := integrable_kacCosExpIntegrand hN c β hs
  let kconst : ℂ := ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ))
  have hsub_int : Integrable (fun ω ↦ kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω) P :=
    hint_u.sub hint_s
  have hmul_int : Integrable (fun ω ↦ kconst * kacCosExpIntegrand N c β s ω) P :=
    hint_cs.const_mul kconst
  have hlhs : ∫ ω, (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω -
        kconst * kacCosExpIntegrand N c β s ω) ∂P =
      kacCharFun N P c β u - kacCharFun N P c β s -
        ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacAuxC N P c β s) := by
    rw [integral_sub hsub_int hmul_int, integral_sub hint_u hint_s, integral_const_mul,
      integral_kacExpIntegrand_eq, integral_kacExpIntegrand_eq, integral_kacCosExpIntegrand_eq]
    dsimp [kconst]; ring
  rw [← hlhs]
  refine norm_integral_rem_indicator_le hN c β hs hsu ?_
  filter_upwards [hN.ae_monotone] with ω hmono
  obtain ⟨hdiff, hno_jump⟩ := norm_kacExpIntegrand_rem_pointwise c β hsu hmono
  by_cases hne : ω ∈ {ω' | N u.toNNReal ω' - N s.toNNReal ω' ≠ 0}
  · rw [Set.indicator_of_mem hne]
    have h2 : ‖kconst * kacCosExpIntegrand N c β s ω‖ = |β| * |c| * (u - s) := by
      rw [norm_mul, norm_kacCosExpIntegrand, mul_one]; exact norm_kconst_eq c β hsu
    have hsq_nonneg : 0 ≤ 2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 := by positivity
    linarith [norm_sub_le (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω)
      (kconst * kacCosExpIntegrand N c β s ω)]
  · rw [Set.indicator_of_notMem hne, add_zero]
    have hsub0 : N u.toNNReal ω - N s.toNNReal ω = 0 := not_not.mp hne
    have hN_le : N s.toNNReal ω ≤ N u.toNNReal ω := hmono (Real.toNNReal_mono hsu)
    simpa only [kconst, mul_assoc] using hno_jump (by omega)

private lemma norm_kacAuxC_sub_le (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    ‖kacAuxC N P c β u - kacAuxC N P c β s -
        ((u - s : ℝ) : ℂ) * (-2 * (r : ℂ) * kacAuxC N P c β s +
          Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s)‖ ≤
      (2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ) + 8 * (r : ℝ) ^ 2) * (u - s) ^ 2 := by
  have := hN.isProbabilityMeasure
  have hu : 0 ≤ u := hs.trans hsu
  have hint_cu := integrable_kacCosExpIntegrand hN c β hu
  have hint_cs := integrable_kacCosExpIntegrand hN c β hs
  have hint_es := integrable_kacExpIntegrand hN c β hs
  let kconst : ℂ := ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ))
  let term₁ : Ω → ℂ := fun ω ↦
    (Real.cos (Real.pi * (N u.toNNReal ω : ℝ)) : ℂ) *
      (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω) -
      kconst * kacExpIntegrand N c β s ω
  let term₂ : Ω → ℂ := fun ω ↦
    kacCosSubOne (N u.toNNReal ω - N s.toNNReal ω) * kacCosExpIntegrand N c β s ω
  have hterm₂_int : Integrable term₂ P :=
    Integrable.of_bound (((measurable_of_countable kacCosSubOne).comp
      ((hN.measurable u.toNNReal).sub (hN.measurable s.toNNReal))).aestronglyMeasurable.mul
      hint_cs.aestronglyMeasurable) 2 (.of_forall fun ω ↦ by
      dsimp [term₂]; rw [norm_mul, norm_kacCosExpIntegrand, mul_one]; exact norm_kacCosSubOne_le _)
  have hsplit_ae : ∀ᵐ ω ∂P, term₁ ω + term₂ ω =
      kacCosExpIntegrand N c β u ω - kacCosExpIntegrand N c β s ω -
        kconst * kacExpIntegrand N c β s ω := by
    filter_upwards [hN.ae_monotone] with ω hmono
    have hcos_prod : Real.cos (Real.pi * (N u.toNNReal ω : ℝ)) =
        Real.cos (Real.pi * (N s.toNNReal ω : ℝ)) *
          Real.cos (Real.pi * ((N u.toNNReal ω - N s.toNNReal ω : ℕ) : ℝ)) := by
      rw [cos_pi_mul_nat, cos_pi_mul_nat, cos_pi_mul_nat, ← pow_add,
        Nat.add_sub_of_le (hmono (Real.toNNReal_mono hsu))]
    dsimp [term₁, term₂, kacCosSubOne, kacCosExpIntegrand, kconst]; rw [hcos_prod]; push_cast; ring
  have hterm₁_int : Integrable term₁ P :=
    (((hint_cu.sub hint_cs).sub (hint_es.const_mul kconst)).sub hterm₂_int).congr
      (hsplit_ae.mono fun ω h ↦ by dsimp only [Pi.sub_apply]; linear_combination -h)
  have hdecomp : kacAuxC N P c β u - kacAuxC N P c β s -
      ((u - s : ℝ) : ℂ) * (-2 * (r : ℂ) * kacAuxC N P c β s +
        Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s) =
      (∫ ω, term₁ ω ∂P) +
        (((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 + 2 * (r : ℝ) * (u - s) : ℝ) : ℂ) *
          kacAuxC N P c β s) := by
    have hc_sub : Integrable (fun ω ↦
        kacCosExpIntegrand N c β u ω - kacCosExpIntegrand N c β s ω) P := hint_cu.sub hint_cs
    have hc_mul : Integrable (fun ω ↦ kconst * kacExpIntegrand N c β s ω) P :=
      hint_es.const_mul kconst
    have hsum_int : (∫ ω, term₁ ω ∂P) + ∫ ω, term₂ ω ∂P =
        kacAuxC N P c β u - kacAuxC N P c β s -
          ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s) := by
      rw [← integral_add hterm₁_int hterm₂_int, integral_congr_ae hsplit_ae,
        integral_sub hc_sub hc_mul, integral_sub hint_cu hint_cs, integral_const_mul,
        integral_kacCosExpIntegrand_eq, integral_kacCosExpIntegrand_eq, integral_kacExpIntegrand_eq]
      dsimp [kconst]; ring
    have hterm₂_val := integral_cos_sub_one_mul_kacCosExpIntegrand hN c β hs hsu
    change (∫ ω, term₂ ω ∂P) = _ at hterm₂_val
    rw [hterm₂_val] at hsum_int
    rw [show ((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 + 2 * (r : ℝ) * (u - s) : ℝ) : ℂ) =
      ((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 : ℝ) : ℂ) + 2 * (r : ℂ) * ((u - s : ℝ) : ℂ) by
      push_cast; ring]
    linear_combination hsum_int.symm
  have hterm₁_bound : ‖∫ ω, term₁ ω ∂P‖ ≤
      (2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ)) * (u - s) ^ 2 := by
    refine norm_integral_rem_indicator_le hN c β hs hsu ?_
    filter_upwards [hN.ae_monotone] with ω hmono
    obtain ⟨hdiff, hno_jump⟩ := norm_kacExpIntegrand_rem_pointwise c β hsu hmono
    by_cases hne : ω ∈ {ω' | N u.toNNReal ω' - N s.toNNReal ω' ≠ 0}
    · rw [Set.indicator_of_mem hne]
      have h1 : ‖(Real.cos (Real.pi * (N u.toNNReal ω : ℝ)) : ℂ) *
          (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω)‖ ≤ |β| * |c| * (u - s) := by
        rw [norm_mul, norm_cos_pi_mul_nat_complex, one_mul]; exact hdiff
      have h2 : ‖kconst * kacExpIntegrand N c β s ω‖ = |β| * |c| * (u - s) := by
        rw [norm_mul, norm_kacExpIntegrand, mul_one]; exact norm_kconst_eq c β hsu
      have hsq_nonneg : 0 ≤ 2 * β ^ 2 * c ^ 2 * (u - s) ^ 2 := by positivity
      dsimp [term₁]
      linarith [norm_sub_le ((Real.cos (Real.pi * (N u.toNNReal ω : ℝ)) : ℂ) *
          (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω))
        (kconst * kacExpIntegrand N c β s ω)]
    · rw [Set.indicator_of_notMem hne, add_zero]
      have hsub0 : N u.toNNReal ω - N s.toNNReal ω = 0 := not_not.mp hne
      have hle : N s.toNNReal ω ≤ N u.toNNReal ω := hmono (Real.toNNReal_mono hsu)
      have hN_eq : N u.toNNReal ω = N s.toNNReal ω := by omega
      let cos_s : ℂ := (Real.cos (Real.pi * (N s.toNNReal ω : ℝ)) : ℂ)
      have hcos_sq : cos_s ^ 2 = 1 := by
        have hr : Real.cos (Real.pi * (N s.toNNReal ω : ℝ)) ^ 2 = 1 := by
          rw [cos_pi_mul_nat, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        dsimp [cos_s]; exact_mod_cast hr
      have hmul_rem : term₁ ω = cos_s * (kacExpIntegrand N c β u ω - kacExpIntegrand N c β s ω -
          ((u - s : ℝ) : ℂ) * (Complex.I * (c : ℂ) * (β : ℂ) * kacCosExpIntegrand N c β s ω)) := by
        dsimp [term₁, kacCosExpIntegrand, kconst]; rw [hN_eq]
        change cos_s * _ - _ * _ * _ = cos_s * (_ - _ * (_ * (cos_s * _)))
        linear_combination ((u - s : ℝ) : ℂ) * Complex.I * (c : ℂ) * (β : ℂ) *
          kacExpIntegrand N c β s ω * hcos_sq
      rw [hmul_rem, norm_mul, norm_cos_pi_mul_nat_complex, one_mul]
      exact hno_jump hN_eq
  have hexp_rem :
      ‖((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 + 2 * (r : ℝ) * (u - s) : ℝ) : ℂ) *
          kacAuxC N P c β s‖ ≤ 8 * (r : ℝ) ^ 2 * (u - s) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ 2 * (r : ℝ) * (u - s) :=
      mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg r)) (sub_nonneg.mpr hsu)
    have h1 : |Real.exp (-2 * (r : ℝ) * (u - s)) - 1 + 2 * (r : ℝ) * (u - s)| ≤
        2 * (2 * (r : ℝ) * (u - s)) ^ 2 := by
      simpa only [show -2 * (r : ℝ) * (u - s) = -(2 * (r : ℝ) * (u - s)) by ring] using
        abs_rexp_neg_sub_one_add_le hx
    exact (mul_le_mul h1 (norm_kacAuxC_le_one N c β s) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hdecomp]
  linarith [norm_add_le (∫ ω, term₁ ω ∂P)
    (((Real.exp (-2 * (r : ℝ) * (u - s)) - 1 + 2 * (r : ℝ) * (u - s) : ℝ) : ℂ) *
      kacAuxC N P c β s)]

private lemma continuousOn_Ici_of_quadratic_rem {f f' : ℝ → ℂ} {K A : ℝ}
    (hrem : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u →
      ‖f u - f s - ((u - s : ℝ) : ℂ) * f' s‖ ≤ K * (u - s) ^ 2)
    (hbound : ∀ ⦃s : ℝ⦄, 0 ≤ s → ‖f' s‖ ≤ A) :
    ContinuousOn f (Set.Ici 0) := by
  have hstep : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u →
      ‖f u - f s‖ ≤ K * (u - s) ^ 2 + A * (u - s) := fun s u hs hsu ↦ by
    have hlin : ‖((u - s : ℝ) : ℂ) * f' s‖ ≤ A * (u - s) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsu),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound hs) (sub_nonneg.mpr hsu)
    have htri : ‖f u - f s‖ ≤
        ‖f u - f s - ((u - s : ℝ) : ℂ) * f' s‖ + ‖((u - s : ℝ) : ℂ) * f' s‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (f u - f s - ((u - s : ℝ) : ℂ) * f' s) (((u - s : ℝ) : ℂ) * f' s)
    exact htri.trans (add_le_add (hrem hs hsu) hlin)
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun y : ℝ ↦ K * |y - t| ^ 2 + A * |y - t|) := by fun_prop
  have hzero : Tendsto (fun y : ℝ ↦ K * |y - t| ^ 2 + A * |y - t|)
      (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
    simpa only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] using (hc.tendsto t).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy0
  rw [dist_eq_norm]
  rcases le_total t y with hty | hyt
  · rw [abs_of_nonneg (sub_nonneg.mpr hty)]; exact hstep ht hty
  · rw [← norm_neg, neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyt)]
    exact hstep hy0 hyt

private lemma hasDerivWithinAt_Ici_of_quadratic_rem {f f' : ℝ → ℂ} {K : ℝ}
    (hf' : ContinuousOn f' (Set.Ici 0))
    (hrem : ∀ ⦃s u : ℝ⦄, 0 ≤ s → s ≤ u →
      ‖f u - f s - ((u - s : ℝ) : ℂ) * f' s‖ ≤ K * (u - s) ^ 2)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt f (f' t) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto]
  have hzero : Tendsto (fun y : ℝ ↦ K * |y - t| + ‖f' y - f' t‖)
      (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
    have hc : Continuous (fun y : ℝ ↦ K * |y - t|) := by fun_prop
    have h1 : Tendsto (fun y : ℝ ↦ K * |y - t|) (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    have hsub_c : ContinuousWithinAt (fun y : ℝ ↦ f' y - f' t) (Set.Ici 0) t :=
      (hf' t ht).sub continuousWithinAt_const
    have h2 : Tendsto (fun y : ℝ ↦ ‖f' y - f' t‖) (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
      simpa only [ContinuousWithinAt, sub_self, norm_zero] using hsub_c.norm
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs, Complex.real_smul]
  rcases lt_trichotomy y t with hyt | rfl | hty
  · have hpos : 0 < t - y := sub_pos.mpr hyt
    have halg : f y - f t - ((y - t : ℝ) : ℂ) * f' t =
        -(f t - f y - ((t - y : ℝ) : ℂ) * f' y) - ((t - y : ℝ) : ℂ) * (f' y - f' t) := by
      push_cast; ring
    have hnorm : ‖f y - f t - ((y - t : ℝ) : ℂ) * f' t‖ ≤
        K * (t - y) ^ 2 + (t - y) * ‖f' y - f' t‖ := by
      rw [halg]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact add_le_add_left (hrem hy hyt.le) _
    rw [abs_sub_comm, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])
  · simp
  · have hpos : 0 < y - t := sub_pos.mpr hty
    rw [abs_of_pos hpos]
    exact ((mul_le_mul_of_nonneg_left (hrem ht hty.le) (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])).trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma continuousOn_kacCharFun_Ici (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    ContinuousOn (kacCharFun N P c β) (Set.Ici 0) := by
  have := hN.isProbabilityMeasure
  refine continuousOn_Ici_of_quadratic_rem
    (f' := fun s ↦ Complex.I * (c : ℂ) * (β : ℂ) * kacAuxC N P c β s)
    (K := 2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ)) (A := |c| * |β|)
    (fun _ _ hs hsu ↦ norm_kacCharFun_sub_le hN c β hs hsu) (fun s _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg β))
    (norm_kacAuxC_le_one N c β s)

private lemma continuousOn_kacAuxC_Ici (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    ContinuousOn (kacAuxC N P c β) (Set.Ici 0) := by
  have := hN.isProbabilityMeasure
  refine continuousOn_Ici_of_quadratic_rem
    (f' := fun s ↦ -2 * (r : ℂ) * kacAuxC N P c β s +
      Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s)
    (K := 2 * β ^ 2 * c ^ 2 + 2 * |β| * |c| * (r : ℝ) + 8 * (r : ℝ) ^ 2)
    (A := 2 * (r : ℝ) + |c| * |β|)
    (fun _ _ hs hsu ↦ norm_kacAuxC_sub_le hN c β hs hsu) (fun s _ ↦ ?_)
  have h1 : ‖-2 * (r : ℂ) * kacAuxC N P c β s‖ ≤ 2 * (r : ℝ) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg r)]
    exact mul_le_of_le_one_right (by positivity) (norm_kacAuxC_le_one N c β s)
  have h2 : ‖Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s‖ ≤ |c| * |β| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg β))
      (norm_kacCharFun_le_one N c β s)
  linarith [norm_add_le (-2 * (r : ℂ) * kacAuxC N P c β s)
    (Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β s)]

/-- First-derivative relation `dI/dt = i c β C(t)` within `Set.Ici 0` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_kacCharFun_Ici (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (kacCharFun N P c β)
      (Complex.I * (c : ℂ) * (β : ℂ) * kacAuxC N P c β t) (Set.Ici 0) t :=
  hasDerivWithinAt_Ici_of_quadratic_rem (continuousOn_const.mul (continuousOn_kacAuxC_Ici hN c β))
    (fun _ _ hs hsu ↦ norm_kacCharFun_sub_le hN c β hs hsu) ht

/-- Coupled first-derivative relation `dC/dt = -2 r C(t) + i c β I(t)` within `Set.Ici 0`. -/
theorem hasDerivWithinAt_kacAuxC_Ici (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (kacAuxC N P c β)
      (-2 * (r : ℂ) * kacAuxC N P c β t +
        Complex.I * (c : ℂ) * (β : ℂ) * kacCharFun N P c β t) (Set.Ici 0) t :=
  hasDerivWithinAt_Ici_of_quadratic_rem
    ((continuousOn_const.mul (continuousOn_kacAuxC_Ici hN c β)).add
      (continuousOn_const.mul (continuousOn_kacCharFun_Ici hN c β)))
    (fun _ _ hs hsu ↦ norm_kacAuxC_sub_le hN c β hs hsu) ht

private lemma kacAuxC_zero (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    kacAuxC N P c β 0 = 1 := by
  have := hN.isProbabilityMeasure
  rw [kacAuxC_apply]
  have hae : (fun ω ↦ (Real.cos (Real.pi * (N (0 : ℝ).toNNReal ω : ℝ)) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) *
        (((∫ τ in (0 : ℝ)..0, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ))) =ᵐ[P]
      fun _ ↦ (1 : ℂ) := by filter_upwards [hN.ae_zero] with ω h0; simp [h0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, Complex.real_smul, Complex.ofReal_one,
    one_mul]

private lemma kacCharFun_of_nonpos (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    kacCharFun N P c β t = Complex.exp (Complex.I * (c : ℂ) * (β : ℂ) * (t : ℂ)) := by
  have := hN.isProbabilityMeasure
  rw [kacCharFun_apply]
  have hae : (fun ω ↦ Complex.exp (Complex.I * (β : ℂ) *
      (((∫ τ in (0 : ℝ)..t, Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c) : ℝ) : ℂ))) =ᵐ[P]
      fun _ ↦ Complex.exp (Complex.I * (c : ℂ) * (β : ℂ) * (t : ℂ)) := by
    filter_upwards [hN.ae_zero] with ω h0
    have hcongr : EqOn (fun τ : ℝ ↦ Real.cos (Real.pi * (N τ.toNNReal ω : ℝ)) * c)
        (fun _ ↦ c) (uIcc 0 t) := fun τ hτ ↦ by
      rw [uIcc_of_ge ht] at hτ; simp [Real.toNNReal_of_nonpos hτ.2, h0]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    congr 1; push_cast; ring
  rw [integral_congr_ae hae, integral_const, probReal_univ, Complex.real_smul, Complex.ofReal_one,
    one_mul]

/-- Right-sided initial velocity `HasDerivWithinAt (kacCharFun N P c β) (i c β) (Set.Ici 0) 0`. -/
theorem hasDerivWithinAt_kacCharFun_zero_Ici (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    HasDerivWithinAt (kacCharFun N P c β) (Complex.I * (c : ℂ) * (β : ℂ)) (Set.Ici 0) 0 := by
  simpa only [kacAuxC_zero hN c β, mul_one] using
    hasDerivWithinAt_kacCharFun_Ici hN c β (le_refl (0 : ℝ))

/-- Two-sided initial velocity `HasDerivAt (kacCharFun N P c β) (i c β) 0`. -/
theorem hasDerivAt_kacCharFun_zero (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    HasDerivAt (kacCharFun N P c β) (Complex.I * (c : ℂ) * (β : ℂ)) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (β : ℂ) * (t : ℂ)))
      (Complex.I * (c : ℂ) * (β : ℂ)) 0 := by
    simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, one_mul,
      mul_one] using
      (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul (Complex.I * (c : ℂ) * (β : ℂ))).cexp
  have hleft : HasDerivWithinAt (kacCharFun N P c β) (Complex.I * (c : ℂ) * (β : ℂ))
      (Set.Iic 0) 0 :=
    hexp.hasDerivWithinAt.congr (fun t ht ↦ kacCharFun_of_nonpos hN c β ht)
      (kacCharFun_of_nonpos hN c β (le_refl 0))
  have hunion := hleft.union (hasDerivWithinAt_kacCharFun_zero_Ici hN c β)
  rw [Iic_union_Ici] at hunion; exact hunion.hasDerivAt Filter.univ_mem

/-- Initial first derivative `deriv (kacCharFun N P c β) 0 = i c β`. -/
theorem deriv_kacCharFun_zero (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    deriv (kacCharFun N P c β) 0 = Complex.I * (c : ℂ) * (β : ℂ) :=
  (hasDerivAt_kacCharFun_zero hN c β).deriv

private lemma derivWithin_kacCharFun_Ici_eq (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (kacCharFun N P c β) (Set.Ici 0) t =
      Complex.I * (c : ℂ) * (β : ℂ) * kacAuxC N P c β t :=
  (hasDerivWithinAt_kacCharFun_Ici hN c β ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma hasDerivWithinAt_derivWithin_kacCharFun_Ici (hN : IsHomogeneousPoissonProcess N r P)
    (c β : ℝ) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (derivWithin (kacCharFun N P c β) (Set.Ici 0))
      (-2 * (r : ℂ) * derivWithin (kacCharFun N P c β) (Set.Ici 0) t -
        (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t) (Set.Ici 0) t := by
  have hC := (hasDerivWithinAt_kacAuxC_Ici hN c β ht).const_mul (Complex.I * (c : ℂ) * (β : ℂ))
  convert hC.congr (fun s hs ↦ derivWithin_kacCharFun_Ici_eq hN c β hs)
    (derivWithin_kacCharFun_Ici_eq hN c β ht) using 1
  rw [derivWithin_kacCharFun_Ici_eq hN c β ht]
  linear_combination -(c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t * Complex.I_sq

/-- `kacCharFun N P c β` is `C²` on `Set.Ici 0` for every homogeneous Poisson process `N`. -/
theorem contDiffOn_kacCharFun_Ici (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    ContDiffOn ℝ 2 (kacCharFun N P c β) (Set.Ici 0) := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hC_c1 : ContDiffOn ℝ 1 (kacAuxC N P c β) (Set.Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun s hs ↦ (hasDerivWithinAt_kacAuxC_Ici hN c β hs).differentiableWithinAt,
      (((continuousOn_const.mul (continuousOn_kacAuxC_Ici hN c β)).add
        (continuousOn_const.mul (continuousOn_kacCharFun_Ici hN c β)))).congr fun s hs ↦
        (hasDerivWithinAt_kacAuxC_Ici hN c β hs).derivWithin (hu s hs)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
  exact ⟨fun s hs ↦ (hasDerivWithinAt_kacCharFun_Ici hN c β hs).differentiableWithinAt, by simp,
    (contDiffOn_const.mul hC_c1).congr fun s hs ↦ derivWithin_kacCharFun_Ici_eq hN c β hs⟩

/-- Second-order telegraph ODE `I''(t) + 2 r I'(t) + c² β² I(t) = 0` within `Set.Ici 0`. -/
theorem kacCharFun_derivWithin_ode_Ici (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (derivWithin (kacCharFun N P c β) (Set.Ici 0)) (Set.Ici 0) t +
      2 * (r : ℂ) * derivWithin (kacCharFun N P c β) (Set.Ici 0) t +
      (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t = 0 := by
  rw [(hasDerivWithinAt_derivWithin_kacCharFun_Ici hN c β ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  ring

/-- Two-sided telegraph ODE `I''(t) + 2 r I'(t) + c² β² I(t) = 0` at every `t > 0`. -/
theorem kacCharFun_deriv_ode_of_pos (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (kacCharFun N P c β)) t +
      2 * (r : ℂ) * deriv (kacCharFun N P c β) t +
      (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t = 0 := by
  have hderiv_eq : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv (kacCharFun N P c β) s = derivWithin (kacCharFun N P c β) (Set.Ici 0) s := fun s hs ↦ by
    rw [((hasDerivWithinAt_kacCharFun_Ici hN c β hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv,
      derivWithin_kacCharFun_Ici_eq hN c β hs.le]
  have hfeq : deriv (kacCharFun N P c β) =ᶠ[nhds t]
      derivWithin (kacCharFun N P c β) (Set.Ici 0) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hderiv_eq hs
  have hd2 := (hasDerivWithinAt_derivWithin_kacCharFun_Ici hN c β ht.le).hasDerivAt
    (Ici_mem_nhds ht)
  rw [(hd2.congr_of_eventuallyEq hfeq).deriv, hderiv_eq ht]; ring

/-- **Repaired Kac characteristic function Cauchy problem**: for any homogeneous Poisson process
`N` of rate `r`, `I(t) = kacCharFun N P c β t` satisfies `I(0) = 1`, `I'(0) = i c β` (one-sided and
two-sided), `ContDiffOn ℝ 2 I (Set.Ici 0)`, and `I'' + 2 r I' + c² β² I = 0` on `[0, ∞)`. -/
theorem kacCharFun_cauchyProblem (hN : IsHomogeneousPoissonProcess N r P) (c β : ℝ) :
    kacCharFun N P c β 0 = 1 ∧
      HasDerivWithinAt (kacCharFun N P c β) (Complex.I * (c : ℂ) * (β : ℂ)) (Set.Ici 0) 0 ∧
      HasDerivAt (kacCharFun N P c β) (Complex.I * (c : ℂ) * (β : ℂ)) 0 ∧
      deriv (kacCharFun N P c β) 0 = Complex.I * (c : ℂ) * (β : ℂ) ∧
      ContDiffOn ℝ 2 (kacCharFun N P c β) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        derivWithin (derivWithin (kacCharFun N P c β) (Set.Ici 0)) (Set.Ici 0) t +
          2 * (r : ℂ) * derivWithin (kacCharFun N P c β) (Set.Ici 0) t +
          (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t = 0) ∧
      (∀ t : ℝ, 0 < t →
        deriv (deriv (kacCharFun N P c β)) t +
          2 * (r : ℂ) * deriv (kacCharFun N P c β) t +
          (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacCharFun N P c β t = 0) := by
  have := hN.isProbabilityMeasure
  exact ⟨kacCharFun_zero N P c β, hasDerivWithinAt_kacCharFun_zero_Ici hN c β,
    hasDerivAt_kacCharFun_zero hN c β, deriv_kacCharFun_zero hN c β,
    contDiffOn_kacCharFun_Ici hN c β, fun _ ht ↦ kacCharFun_derivWithin_ode_Ici hN c β ht,
    fun _ ht ↦ kacCharFun_deriv_ode_of_pos hN c β ht⟩

/-- Joint non-vacuity witness instantiating the Kac Cauchy problem on the canonical rate-`1`
homogeneous Poisson process model with `c = 1` and `β = 1`. -/
theorem exists_homogeneousPoissonProcess_kacCharFun_cauchyProblem :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P : @Measure Ω' mΩ')
      (_ : @IsProbabilityMeasure Ω' mΩ' P) (N : ℝ≥0 → Ω' → ℕ),
      Nontrivial Ω' ∧ IsHomogeneousPoissonProcess N 1 P ∧
      kacCharFun N P 1 1 0 = 1 ∧ deriv (kacCharFun N P 1 1) 0 = Complex.I ∧
      ContDiffOn ℝ 2 (kacCharFun N P 1 1) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t →
        deriv (deriv (kacCharFun N P 1 1)) t +
          2 * deriv (kacCharFun N P 1 1) t + kacCharFun N P 1 1 t = 0) := by
  obtain ⟨Ω', mΩ', P, hP, N, hnt, hN, _⟩ := exists_homogeneousPoissonProcess_model 1
  have hc := kacCharFun_cauchyProblem hN 1 1
  exact ⟨Ω', mΩ', P, hP, N, hnt, hN, hc.1, by simpa using hc.2.2.2.1, hc.2.2.2.2.1,
    fun t ht ↦ by simpa using hc.2.2.2.2.2.2 t ht⟩

end KacCauchyProblem

/-! ### Inverse Fourier transform and the telegraph PDE -/

section KacTelegraphPDE

/-- Inverse Fourier transform `ρ(x, t) = (2 π)⁻¹ ∫_{ℝ} exp(-i β x) Î(β, t) dβ`. -/
def kacInverseFourierDensity (Ihat : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * ∫ β : ℝ, Complex.exp (-Complex.I * (β : ℂ) * (x : ℂ)) * Ihat β t

/-- Function-level unfolding lemma for `kacInverseFourierDensity`. -/
theorem kacInverseFourierDensity_def (Ihat : ℝ → ℝ → ℂ) :
    kacInverseFourierDensity Ihat = fun (x t : ℝ) ↦
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ β : ℝ, Complex.exp (-Complex.I * (β : ℂ) * (x : ℂ)) * Ihat β t := rfl

/-- Pointwise evaluation formula for `kacInverseFourierDensity`. -/
@[simp, grind =]
theorem kacInverseFourierDensity_apply (Ihat : ℝ → ℝ → ℂ) (x t : ℝ) :
    kacInverseFourierDensity Ihat x t =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ β : ℝ, Complex.exp (-Complex.I * (β : ℂ) * (x : ℂ)) * Ihat β t := rfl

private lemma aestronglyMeasurable_deriv_of_ball {g : ℝ → ℝ → ℂ} {t ε s : ℝ}
    (hs : s ∈ Metric.ball t ε)
    (hmeas : ∀ u ∈ Metric.ball t ε, AEStronglyMeasurable (fun β ↦ g β u) volume)
    (hdiff : ∀ β : ℝ, DifferentiableAt ℝ (g β) s) :
    AEStronglyMeasurable (fun β : ℝ ↦ deriv (g β) s) volume := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs)
  let step : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ div_pos hδ_pos (by positivity)
  have hstep_mem : ∀ n : ℕ, s + step n ∈ Metric.ball t ε := fun n ↦ by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hstep_pos n)]
    dsimp [step]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hstep_tendsto : Tendsto step atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), .of_forall hstep_pos⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (((hmeas (s + step n) (hstep_mem n)).sub (hmeas s hs)).const_smul (step n)⁻¹))
    (.of_forall fun β ↦ (hdiff β).hasDerivAt.tendsto_slope_zero_right.comp hstep_tendsto)

private lemma abs_le_one_add_sq (β : ℝ) : |β| ≤ 1 + β ^ 2 := by
  nlinarith [sq_nonneg (1 - |β|), sq_abs β]

private def fourierKernel (z β : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (β : ℂ) * (z : ℂ))

private lemma norm_fourierKernel (z β : ℝ) : ‖fourierKernel z β‖ = 1 := by
  unfold fourierKernel
  rw [show -Complex.I * (β : ℂ) * (z : ℂ) = ((-(β * z) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(β * z))

private lemma measurable_fourierKernel (z : ℝ) : Measurable (fourierKernel z) := by
  unfold fourierKernel; fun_prop

private lemma deriv_deriv_x_kacInverseFourierDensity {Ihat : ℝ → ℝ → ℂ} {x t : ℝ}
    (hmeas_t : AEStronglyMeasurable (fun β ↦ Ihat β t) volume)
    (hint_wt : Integrable (fun β : ℝ ↦ (1 + β ^ 2) * ‖Ihat β t‖) volume) :
    Integrable (fun β : ℝ ↦ (-(β : ℂ) ^ 2 * fourierKernel x β) * Ihat β t) volume ∧
    deriv (fun y ↦ deriv (fun z ↦ kacInverseFourierDensity Ihat z t) y) x =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ β : ℝ, (-(β : ℂ) ^ 2 * fourierKernel x β) * Ihat β t := by
  have hIhat_t_int : Integrable (fun β : ℝ ↦ Ihat β t) volume :=
    Integrable.mono' hint_wt hmeas_t (.of_forall fun β ↦
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg β)))
  have hE_deriv : ∀ β y : ℝ,
      HasDerivAt (fun z : ℝ ↦ fourierKernel z β) (-Complex.I * (β : ℂ) * fourierKernel y β) y := by
    intro β y; unfold fourierKernel
    convert (((hasDerivAt_id' y).ofReal_comp).const_mul (-Complex.I * (β : ℂ))).cexp using 1
    rw [Complex.ofReal_one, mul_one]; ring
  have hderiv_x₁ : ∀ y : ℝ,
      Integrable (fun β : ℝ ↦ (-Complex.I * (β : ℂ) * fourierKernel y β) * Ihat β t) volume ∧
      HasDerivAt (fun z ↦ ∫ β : ℝ, fourierKernel z β * Ihat β t)
        (∫ β : ℝ, (-Complex.I * (β : ℂ) * fourierKernel y β) * Ihat β t) y := fun y ↦ by
    have hFy_int : Integrable (fun β : ℝ ↦ fourierKernel y β * Ihat β t) volume :=
      Integrable.mono' hIhat_t_int.norm
        ((measurable_fourierKernel y).aestronglyMeasurable.mul hmeas_t)
        (.of_forall fun β ↦ by rw [norm_mul, norm_fourierKernel, one_mul])
    have hm : Measurable (fun β : ℝ ↦ -Complex.I * (β : ℂ) * fourierKernel y β) := by
      unfold fourierKernel; fun_prop
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F' := fun z β ↦ (-Complex.I * (β : ℂ) * fourierKernel z β) * Ihat β t) Filter.univ_mem
      (.of_forall fun z ↦ (measurable_fourierKernel z).aestronglyMeasurable.mul hmeas_t)
      hFy_int (hm.aestronglyMeasurable.mul hmeas_t)
      (.of_forall fun β z _ ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_fourierKernel, mul_one]
        exact mul_le_mul_of_nonneg_right (abs_le_one_add_sq β) (norm_nonneg _))
      hint_wt (.of_forall fun β z _ ↦ (hE_deriv β z).mul_const (Ihat β t))
  have hm2 : Measurable (fun β : ℝ ↦ -(β : ℂ) ^ 2 * fourierKernel x β) := by
    unfold fourierKernel; fun_prop
  have hderiv_x₂ :
      Integrable (fun β : ℝ ↦ (-(β : ℂ) ^ 2 * fourierKernel x β) * Ihat β t) volume ∧
      HasDerivAt (fun y ↦ ∫ β : ℝ, (-Complex.I * (β : ℂ) * fourierKernel y β) * Ihat β t)
        (∫ β : ℝ, (-(β : ℂ) ^ 2 * fourierKernel x β) * Ihat β t) x := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F' := fun y β ↦ (-(β : ℂ) ^ 2 * fourierKernel y β) * Ihat β t) Filter.univ_mem
      (.of_forall fun y ↦ (hderiv_x₁ y).1.aestronglyMeasurable)
      (hderiv_x₁ x).1 (hm2.aestronglyMeasurable.mul hmeas_t)
      (.of_forall fun β y _ ↦ ?_) hint_wt (.of_forall fun β y _ ↦ ?_)
    · rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        norm_fourierKernel, mul_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    · convert ((hE_deriv β y).const_mul (-Complex.I * (β : ℂ))).mul_const (Ihat β t) using 1
      linear_combination -(β : ℂ) ^ 2 * fourierKernel y β * Ihat β t * Complex.I_sq
  refine ⟨hderiv_x₂.1, ?_⟩
  have hfeq : (fun y ↦ deriv (fun z ↦ kacInverseFourierDensity Ihat z t) y) = fun y ↦
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ β : ℝ, (-Complex.I * (β : ℂ) * fourierKernel y β) * Ihat β t :=
    funext fun y ↦ (((hderiv_x₁ y).2).const_mul (((2 * Real.pi)⁻¹ : ℂ))).deriv
  rw [hfeq]; exact (hderiv_x₂.2.const_mul (((2 * Real.pi)⁻¹ : ℂ))).deriv

/-- **Inverse Fourier transform and the telegraph PDE**: if `Î(β, ·)` solves the Kac telegraph ODE
`∂²_t Î(β, t) + 2 λ ∂_t Î(β, t) + c² β² Î(β, t) = 0` with locally `L¹(ℝ)`-dominated first and
second `t`-derivatives near `t` and `(1 + β²) ‖Î(β, t)‖` integrable over `β ∈ ℝ`, then its inverse
Fourier transform `ρ = kacInverseFourierDensity Î` satisfies the telegraph PDE
`∂²_t ρ(x, t) + 2 λ ∂_t ρ(x, t) - c² ∂²_x ρ(x, t) = 0`. -/
theorem kacInverseFourierDensity_telegraph_pde {Ihat : ℝ → ℝ → ℂ} {lam c x t ε : ℝ} {B : ℝ → ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ s ∈ Metric.ball t ε, AEStronglyMeasurable (fun β ↦ Ihat β s) volume)
    (hint_wt : Integrable (fun β : ℝ ↦ (1 + β ^ 2) * ‖Ihat β t‖) volume)
    (hdiff₁ : ∀ β : ℝ, ∀ s ∈ Metric.ball t ε, DifferentiableAt ℝ (Ihat β) s)
    (hdiff₂ : ∀ β : ℝ, ∀ s ∈ Metric.ball t ε, DifferentiableAt ℝ (deriv (Ihat β)) s)
    (hB_int : Integrable B volume)
    (hdom₁ : ∀ s ∈ Metric.ball t ε, ∀ β : ℝ, ‖deriv (Ihat β) s‖ ≤ B β)
    (hdom₂ : ∀ s ∈ Metric.ball t ε, ∀ β : ℝ, ‖deriv (deriv (Ihat β)) s‖ ≤ B β)
    (hode : ∀ β : ℝ,
      deriv (deriv (Ihat β)) t + 2 * (lam : ℂ) * deriv (Ihat β) t +
        (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * Ihat β t = 0) :
    deriv (fun s ↦ deriv (fun u ↦ kacInverseFourierDensity Ihat x u) s) t +
      2 * (lam : ℂ) * deriv (fun u ↦ kacInverseFourierDensity Ihat x u) t -
      (c : ℂ) ^ 2 * deriv (fun y ↦ deriv (fun z ↦ kacInverseFourierDensity Ihat z t) y) x = 0 := by
  let E : ℝ → ℂ := fourierKernel x
  have hE_meas : Measurable E := measurable_fourierKernel x
  have ht_mem : t ∈ Metric.ball t ε := Metric.mem_ball_self hε
  have hIhat_t_int : Integrable (fun β : ℝ ↦ Ihat β t) volume :=
    Integrable.mono' hint_wt (hmeas t ht_mem) (.of_forall fun β ↦
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg β)))
  have hdt₁_meas : ∀ s ∈ Metric.ball t ε,
      AEStronglyMeasurable (fun β : ℝ ↦ deriv (Ihat β) s) volume := fun s hs ↦
    aestronglyMeasurable_deriv_of_ball hs hmeas fun β ↦ hdiff₁ β s hs
  have hdt₂_meas : AEStronglyMeasurable (fun β : ℝ ↦ deriv (deriv (Ihat β)) t) volume :=
    aestronglyMeasurable_deriv_of_ball ht_mem hdt₁_meas fun β ↦ hdiff₂ β t ht_mem
  have hderiv_t₁ : ∀ s ∈ Metric.ball t ε,
      Integrable (fun β : ℝ ↦ E β * deriv (Ihat β) s) volume ∧
      HasDerivAt (fun u ↦ ∫ β : ℝ, E β * Ihat β u) (∫ β : ℝ, E β * deriv (Ihat β) s) s := by
    intro s hs
    have hs_nhds : Metric.ball t ε ∈ nhds s := Metric.isOpen_ball.mem_nhds hs
    have hsub_int : Integrable (fun β : ℝ ↦ Ihat β s - Ihat β t) volume :=
      Integrable.mono' (hB_int.mul_const ‖s - t‖) ((hmeas s hs).sub (hmeas t ht_mem))
        (.of_forall fun β ↦ (convex_ball t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hdiff₁ β u hu).hasDerivAt.hasDerivWithinAt)
          (fun u hu ↦ hdom₁ u hu β) ht_mem hs)
    have hIs : Integrable (fun β : ℝ ↦ Ihat β s) volume :=
      (hsub_int.add hIhat_t_int).congr (.of_forall fun β ↦ sub_add_cancel _ _)
    have hIhat_s_int : Integrable (fun β : ℝ ↦ E β * Ihat β s) volume :=
      Integrable.mono' hIs.norm (hE_meas.aestronglyMeasurable.mul (hmeas s hs))
        (.of_forall fun β ↦ by rw [norm_mul, norm_fourierKernel, one_mul])
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Filter.eventually_of_mem hs_nhds fun u hu ↦ hE_meas.aestronglyMeasurable.mul (hmeas u hu))
      hIhat_s_int (hE_meas.aestronglyMeasurable.mul (hdt₁_meas s hs))
      (.of_forall fun β u hu ↦ by rw [norm_mul, norm_fourierKernel, one_mul]; exact hdom₁ u hu β)
      hB_int (.of_forall fun β u hu ↦ (hdiff₁ β u hu).hasDerivAt.const_mul (E β))
  have hρ_dt₁_eq : ∀ s ∈ Metric.ball t ε,
      deriv (fun u ↦ kacInverseFourierDensity Ihat x u) s =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ β : ℝ, E β * deriv (Ihat β) s := fun s hs ↦
    (((hderiv_t₁ s hs).2).const_mul (((2 * Real.pi)⁻¹ : ℂ))).deriv
  have ht_nhds : Metric.ball t ε ∈ nhds t := Metric.isOpen_ball.mem_nhds ht_mem
  have hderiv_t₂ : Integrable (fun β : ℝ ↦ E β * deriv (deriv (Ihat β)) t) volume ∧
      HasDerivAt (fun s ↦ ∫ β : ℝ, E β * deriv (Ihat β) s)
        (∫ β : ℝ, E β * deriv (deriv (Ihat β)) t) t :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le ht_nhds
      (Filter.eventually_of_mem ht_nhds fun s hs ↦
        hE_meas.aestronglyMeasurable.mul (hdt₁_meas s hs))
      (hderiv_t₁ t ht_mem).1 (hE_meas.aestronglyMeasurable.mul hdt₂_meas)
      (.of_forall fun β s hs ↦ by rw [norm_mul, norm_fourierKernel, one_mul]; exact hdom₂ s hs β)
      hB_int (.of_forall fun β s hs ↦ (hdiff₂ β s hs).hasDerivAt.const_mul (E β))
  have hρ_dt₂_eq :
      deriv (fun s ↦ deriv (fun u ↦ kacInverseFourierDensity Ihat x u) s) t =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ β : ℝ, E β * deriv (deriv (Ihat β)) t :=
    (((hderiv_t₂.2.const_mul (((2 * Real.pi)⁻¹ : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ht_nhds hρ_dt₁_eq))).deriv
  obtain ⟨hx₂_int, hρ_dx₂_eq⟩ :=
    deriv_deriv_x_kacInverseFourierDensity (x := x) (hmeas t ht_mem) hint_wt
  rw [hρ_dt₂_eq, hρ_dt₁_eq t ht_mem, hρ_dx₂_eq]
  have hint₂ : Integrable (fun β : ℝ ↦ 2 * (lam : ℂ) * (E β * deriv (Ihat β) t)) volume :=
    (hderiv_t₁ t ht_mem).1.const_mul (2 * (lam : ℂ))
  have hint₃ : Integrable (fun β : ℝ ↦ (c : ℂ) ^ 2 * ((-(β : ℂ) ^ 2 * E β) * Ihat β t)) volume :=
    hx₂_int.const_mul ((c : ℂ) ^ 2)
  have h12 : Integrable (fun β : ℝ ↦ E β * deriv (deriv (Ihat β)) t +
      2 * (lam : ℂ) * (E β * deriv (Ihat β) t)) volume := hderiv_t₂.1.add hint₂
  have hsum0 : (∫ β : ℝ, E β * deriv (deriv (Ihat β)) t) +
      2 * (lam : ℂ) * (∫ β : ℝ, E β * deriv (Ihat β) t) -
      (c : ℂ) ^ 2 * (∫ β : ℝ, (-(β : ℂ) ^ 2 * E β) * Ihat β t) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hderiv_t₂.1 hint₂,
      ← integral_sub h12 hint₃]
    have hfn : (fun β : ℝ ↦ E β * deriv (deriv (Ihat β)) t +
        2 * (lam : ℂ) * (E β * deriv (Ihat β) t) -
        (c : ℂ) ^ 2 * ((-(β : ℂ) ^ 2 * E β) * Ihat β t)) = fun _ ↦ (0 : ℂ) := by
      ext β; linear_combination E β * hode β
    rw [hfn, integral_zero]
  linear_combination ((2 * Real.pi)⁻¹ : ℂ) * hsum0

private def kacModeRoot (β : ℝ) : ℂ := -1 + Complex.I * (Real.sqrt (β ^ 2 - 1) : ℂ)

private def kacWavepacketMode (β t : ℝ) : ℂ :=
  if β ∈ Set.Icc (2 : ℝ) 3 then Complex.exp (kacModeRoot β * (t : ℂ)) else 0

private lemma norm_exp_kacModeRoot (β s : ℝ) :
    ‖Complex.exp (kacModeRoot β * (s : ℂ))‖ = Real.exp (-s) := by
  rw [Complex.norm_exp]; congr 1; simp [kacModeRoot]

private lemma norm_kacModeRoot_le {β : ℝ} (hβ : β ∈ Set.Icc (2 : ℝ) 3) :
    ‖kacModeRoot β‖ ≤ 4 := by
  have hsqrt : Real.sqrt (β ^ 2 - 1) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [hβ.1, hβ.2])
  unfold kacModeRoot
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

private lemma kacModeRoot_quad {β : ℝ} (hβ : β ∈ Set.Icc (2 : ℝ) 3) :
    kacModeRoot β ^ 2 + 2 * kacModeRoot β + (β : ℂ) ^ 2 = 0 := by
  have hsq : ((Real.sqrt (β ^ 2 - 1) : ℂ)) ^ 2 = (β : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt (by nlinarith [hβ.1] : 0 ≤ β ^ 2 - 1)
  unfold kacModeRoot
  rw [show (-1 + Complex.I * (Real.sqrt (β ^ 2 - 1) : ℂ)) ^ 2 =
      1 - 2 * Complex.I * (Real.sqrt (β ^ 2 - 1) : ℂ) +
        Complex.I ^ 2 * (Real.sqrt (β ^ 2 - 1) : ℂ) ^ 2 by ring, Complex.I_sq, hsq]
  ring

private lemma kacWavepacketMode_nonconst :
    kacInverseFourierDensity kacWavepacketMode 1 0 ≠
      kacInverseFourierDensity kacWavepacketMode 0 0 := by
  intro heq
  let φ : ℝ → ℝ := (Set.Icc (2 : ℝ) 3).indicator fun _ ↦ (1 : ℝ)
  have hφ_int : Integrable φ volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hφ_nonneg : ∀ β : ℝ, 0 ≤ φ β := fun β ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) β
  have hmode0 : ∀ β : ℝ, kacWavepacketMode β 0 = (φ β : ℂ) := fun β ↦ by
    unfold kacWavepacketMode φ; split_ifs with hβ
    · rw [Set.indicator_of_mem hβ]; simp
    · rw [Set.indicator_of_notMem hβ]; simp
  have hpi_ne : (((2 * Real.pi)⁻¹ : ℂ)) ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [kacInverseFourierDensity_apply, kacInverseFourierDensity_apply] at heq
  have hint_eq := mul_left_cancel₀ hpi_ne heq
  simp_rw [hmode0] at hint_eq
  change (∫ β : ℝ, fourierKernel 1 β * (φ β : ℂ)) =
    ∫ β : ℝ, fourierKernel 0 β * (φ β : ℂ) at hint_eq
  have hf0 : ∀ β : ℝ, fourierKernel 0 β = 1 := fun β ↦ by simp [fourierKernel]
  simp_rw [hf0, one_mul] at hint_eq
  have hlhs_int : Integrable (fun β : ℝ ↦ fourierKernel 1 β * (φ β : ℂ)) volume :=
    Integrable.mono' hφ_int ((measurable_fourierKernel 1).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        hφ_int.aemeasurable).aestronglyMeasurable) (.of_forall fun β ↦ by
      rw [norm_mul, norm_fourierKernel, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hφ_nonneg β)])
  have hre_eq := congrArg Complex.re hint_eq
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hlhs_int,
    integral_complex_ofReal, Complex.ofReal_re] at hre_eq
  have hcongr_re : (∫ x : ℝ, Complex.reCLM (fourierKernel 1 x * (φ x : ℂ))) =
      ∫ β : ℝ, Real.cos β * φ β :=
    integral_congr_ae (.of_forall fun β ↦ by
      have hexp_re : (fourierKernel 1 β).re = Real.cos β := by
        unfold fourierKernel
        rw [show -Complex.I * (β : ℂ) * ((1 : ℝ) : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Real.cos_neg]
      dsimp only
      rw [Complex.reCLM_apply, Complex.mul_re, hexp_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  rw [hcongr_re] at hre_eq
  have hrhs_val : ∫ β : ℝ, φ β = 1 := by
    dsimp [φ]
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by norm_num : (2 : ℝ) ≤ 3), smul_eq_mul]; ring
  have hlhs_nonpos : ∫ β : ℝ, Real.cos β * φ β ≤ 0 :=
    integral_nonpos_of_ae (.of_forall fun β ↦ by
      dsimp [φ]; by_cases hβ : β ∈ Set.Icc (2 : ℝ) 3
      · rw [Set.indicator_of_mem hβ, mul_one]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le
          (by linarith [Real.pi_lt_four, hβ.1]) (by linarith [Real.pi_gt_three, hβ.2])
      · rw [Set.indicator_of_notMem hβ, mul_zero])
  linarith

/-- Joint non-vacuity witness for `kacInverseFourierDensity_telegraph_pde` at positive damping
`λ = 1 > 0` and wave speed `c = 1 > 0`: constructs a compactly supported telegraph wavepacket
`Ihat` satisfying every hypothesis of `kacInverseFourierDensity_telegraph_pde` globally on `ℝ × ℝ`
whose inverse Fourier density `ρ = kacInverseFourierDensity Ihat` satisfies the telegraph PDE
everywhere and is spatially non-constant (`ρ(1, 0) ≠ ρ(0, 0)`). -/
theorem exists_kacInverseFourierDensity_telegraph_witness :
    ∃ (Ihat : ℝ → ℝ → ℂ) (lam c : ℝ),
      0 < lam ∧ 0 < c ∧
      (∀ x t : ℝ, ∃ B : ℝ → ℝ,
        (∀ s ∈ Metric.ball t 1, AEStronglyMeasurable (fun β ↦ Ihat β s) volume) ∧
        Integrable (fun β : ℝ ↦ (1 + β ^ 2) * ‖Ihat β t‖) volume ∧
        (∀ β : ℝ, ∀ s ∈ Metric.ball t 1, DifferentiableAt ℝ (Ihat β) s) ∧
        (∀ β : ℝ, ∀ s ∈ Metric.ball t 1, DifferentiableAt ℝ (deriv (Ihat β)) s) ∧
        Integrable B volume ∧
        (∀ s ∈ Metric.ball t 1, ∀ β : ℝ, ‖deriv (Ihat β) s‖ ≤ B β) ∧
        (∀ s ∈ Metric.ball t 1, ∀ β : ℝ, ‖deriv (deriv (Ihat β)) s‖ ≤ B β) ∧
        (∀ β : ℝ,
          deriv (deriv (Ihat β)) t + 2 * (lam : ℂ) * deriv (Ihat β) t +
            (c : ℂ) ^ 2 * (β : ℂ) ^ 2 * Ihat β t = 0) ∧
        deriv (fun s ↦ deriv (fun u ↦ kacInverseFourierDensity Ihat x u) s) t +
          2 * (lam : ℂ) * deriv (fun u ↦ kacInverseFourierDensity Ihat x u) t -
          (c : ℂ) ^ 2 *
            deriv (fun y ↦ deriv (fun z ↦ kacInverseFourierDensity Ihat z t) y) x = 0) ∧
      kacInverseFourierDensity Ihat 1 0 ≠ kacInverseFourierDensity Ihat 0 0 := by
  refine ⟨kacWavepacketMode, 1, 1, zero_lt_one, zero_lt_one, fun x t ↦ ?_,
    kacWavepacketMode_nonconst⟩
  let J : Set ℝ := Set.Icc 2 3
  let B : ℝ → ℝ := J.indicator fun _ ↦ 16 * Real.exp (|t| + 1)
  have hB_int : Integrable B volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmeas : ∀ s : ℝ, Measurable (fun β ↦ kacWavepacketMode β s) := fun s ↦ by
    unfold kacWavepacketMode kacModeRoot
    exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hexp_deriv : ∀ β s : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (kacModeRoot β * (u : ℂ)))
      (kacModeRoot β * Complex.exp (kacModeRoot β * (s : ℂ))) s := fun β s ↦ by
    convert (((hasDerivAt_id' s).ofReal_comp).const_mul (kacModeRoot β)).cexp using 1
    simp only [Complex.ofReal_one, mul_one]; ring
  have hderiv₁ : ∀ β s : ℝ, HasDerivAt (kacWavepacketMode β)
      (if β ∈ J then kacModeRoot β * Complex.exp (kacModeRoot β * (s : ℂ)) else 0) s := fun β s ↦ by
    unfold kacWavepacketMode; dsimp [J]; split_ifs
    · exact hexp_deriv β s
    · exact hasDerivAt_const s 0
  have hderiv₁_eq : ∀ β : ℝ, deriv (kacWavepacketMode β) = fun (s : ℝ) ↦
      if β ∈ J then kacModeRoot β * Complex.exp (kacModeRoot β * (s : ℂ)) else 0 :=
    fun β ↦ funext fun s ↦ (hderiv₁ β s).deriv
  have hderiv₂ : ∀ β s : ℝ, HasDerivAt (deriv (kacWavepacketMode β))
      (if β ∈ J then kacModeRoot β ^ 2 * Complex.exp (kacModeRoot β * (s : ℂ)) else 0) s :=
    fun β s ↦ by
      rw [hderiv₁_eq β]; split_ifs
      · convert (hexp_deriv β s).const_mul (kacModeRoot β) using 1; ring
      · exact hasDerivAt_const s 0
  have hexp_ball : ∀ s ∈ Metric.ball t 1, Real.exp (-s) ≤ Real.exp (|t| + 1) := fun s hs ↦ by
    have hs_dist : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact Real.exp_le_exp.mpr (by linarith [abs_lt.mp hs_dist, neg_le_abs t])
  have hint_wt : Integrable (fun β : ℝ ↦ (1 + β ^ 2) * ‖kacWavepacketMode β t‖) volume := by
    refine Integrable.mono' hB_int
      ((by fun_prop : Continuous fun β : ℝ ↦ 1 + β ^ 2).aestronglyMeasurable.mul
        (hmeas t).norm.aestronglyMeasurable) (.of_forall fun β ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    unfold kacWavepacketMode; dsimp [B, J]; split_ifs with hβ
    · rw [Set.indicator_of_mem hβ, norm_exp_kacModeRoot]
      exact mul_le_mul (by nlinarith [hβ.1, hβ.2]) (hexp_ball t (Metric.mem_ball_self zero_lt_one))
        (Real.exp_pos _).le (by norm_num)
    · rw [Set.indicator_of_notMem hβ]; simp
  have hdom₁ : ∀ s ∈ Metric.ball t 1, ∀ β : ℝ, ‖deriv (kacWavepacketMode β) s‖ ≤ B β := by
    intro s hs β; rw [hderiv₁_eq β]; dsimp [B]; split_ifs with hβ
    · rw [Set.indicator_of_mem hβ, norm_mul, norm_exp_kacModeRoot]
      exact mul_le_mul ((norm_kacModeRoot_le hβ).trans (by norm_num)) (hexp_ball s hs)
        (Real.exp_pos _).le (by norm_num)
    · rw [Set.indicator_of_notMem hβ]; simp
  have hdom₂ : ∀ s ∈ Metric.ball t 1, ∀ β : ℝ,
      ‖deriv (deriv (kacWavepacketMode β)) s‖ ≤ B β := by
    intro s hs β; rw [(hderiv₂ β s).deriv]; dsimp [B]; split_ifs with hβ
    · rw [Set.indicator_of_mem hβ, norm_mul, norm_pow, norm_exp_kacModeRoot]
      exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (norm_kacModeRoot_le hβ) 2).trans
        (by norm_num)) (hexp_ball s hs) (Real.exp_pos _).le (by norm_num)
    · rw [Set.indicator_of_notMem hβ]; simp
  have hode : ∀ β : ℝ,
      deriv (deriv (kacWavepacketMode β)) t + 2 * (1 : ℂ) * deriv (kacWavepacketMode β) t +
        (1 : ℂ) ^ 2 * (β : ℂ) ^ 2 * kacWavepacketMode β t = 0 := fun β ↦ by
    rw [(hderiv₂ β t).deriv, (hderiv₁ β t).deriv]
    unfold kacWavepacketMode; dsimp [J]; split_ifs with hβ
    · linear_combination Complex.exp (kacModeRoot β * (t : ℂ)) * kacModeRoot_quad hβ
    · simp
  exact ⟨B, fun s _ ↦ (hmeas s).aestronglyMeasurable, hint_wt,
    fun β s _ ↦ (hderiv₁ β s).differentiableAt, fun β s _ ↦ (hderiv₂ β s).differentiableAt,
    hB_int, hdom₁, hdom₂, hode, kacInverseFourierDensity_telegraph_pde (x := x) zero_lt_one
      (fun s _ ↦ (hmeas s).aestronglyMeasurable) hint_wt
      (fun β s _ ↦ (hderiv₁ β s).differentiableAt) (fun β s _ ↦ (hderiv₂ β s).differentiableAt)
      hB_int hdom₁ hdom₂ hode⟩

end KacTelegraphPDE

end Papers.arxiv_2402_02493

end
end
