module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2405_20087.ProductCharacters

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Entire Characteristic Function Extensions, Ridge Bounds, and Complexified Heyde Nonvanishing

Complex-analytic machinery for the characteristic-function analysis in Gennadiy Feldman,
*Characterization of probability distributions on some locally compact Abelian groups containing
an element of order 2* (`arXiv:2405.20087`, `main.tex`):

1. **Zero-free entire functions of order at most 2** (`main.tex:616-631`, Theorem 3.1 Step 3):
   every zero-free entire function `f : ℂ → ℂ` with quadratic-exponential growth
   `‖f z‖ ≤ C * exp (A * ‖z‖ ^ 2 + B * ‖z‖)` has the Hadamard exponential-quadratic form
   `f z = exp (a * z ^ 2 + b * z + c)`, proved via a holomorphic logarithm branch, the
   Borel–Carathéodory polynomial growth transfer, Cauchy derivative estimates, and the entire
   Taylor series.
2. **Lukacs–Raikov entire extension and ridge inequality on `ℝ × K`** (Lemma 2.8, `\label{le4}`,
   `main.tex:427-439`): for any probability measure `μ` on `ℝ × K` (with arbitrary topological
   Abelian group `K` carrying an `OpensMeasurableSpace` structure) whose base characteristic
   slice `s ↦ μ.pontryaginCharFun (realGroupChar s 1)` extends to an entire function `F`, all
   even moments `∫ p.1 ^ (2 * k) ∂μ` and exponential moments `∫ exp (R * |p.1|) ∂μ` are finite,
   every slice `charFunSliceComplex μ l` is entire, equals `μ.pontryaginCharFun (realGroupChar s l)`
   on `ℝ`, satisfies the ridge bound `‖charFunSliceComplex μ l z‖ ≤ ‖F (I * z.im)‖`, and obeys the
   disk-maximum inequality `(\ref{14.03.1})`.
3. **Complexified Heyde functional equation and nonvanishing on `ℂ`** (`[Rima, Lemma 3.3]`,
   `main.tex:606-614`): any Heyde-type identity holding on `ℝ²` for entire functions extends to
   `ℂ²`, and for `a ≠ 0, -1` with `f 0 ≠ 0` and `g 0 ≠ 0`, solutions of
   `f (s₁ + s₂) * g (s₁ + a * s₂) = f (s₁ - s₂) * g (s₁ - a * s₂)` are zero-free on all of `ℂ`.

## Main declarations

* `Papers.«arxiv-2405.20087».entire_zeroFree_order_two_eq_exp_quadratic`
* `Papers.«arxiv-2405.20087».norm_le_exp_quadratic_of_max_le_exp_quadratic`
* `Papers.«arxiv-2405.20087».entire_quadratic_bound_of_max_le_exp_quadratic`
* `Papers.«arxiv-2405.20087».charFunSliceComplex`,
  `Papers.«arxiv-2405.20087».charFunSliceComplex_def`,
  `Papers.«arxiv-2405.20087».charFunSliceComplex_apply`,
  `Papers.«arxiv-2405.20087».charFunSliceComplex_ofReal`
* `Papers.«arxiv-2405.20087».integrable_pow_two_mul_and_iteratedDeriv_eq`,
  `Papers.«arxiv-2405.20087».iteratedDeriv_two_mul_zero_eq`,
  `Papers.«arxiv-2405.20087».integrable_exp_mul_abs_of_entire_charFun`,
  `Papers.«arxiv-2405.20087».differentiable_charFunSliceComplex`,
  `Papers.«arxiv-2405.20087».charFunSliceComplex_one_eq`,
  `Papers.«arxiv-2405.20087».norm_charFunSliceComplex_le_ridge`,
  `Papers.«arxiv-2405.20087».norm_charFunSliceComplex_le_sSup_closedBall`,
  `Papers.«arxiv-2405.20087».sSup_norm_charFunSliceComplex_le`,
  `Papers.«arxiv-2405.20087».entire_charFun_slice_and_norm_le`
* `Papers.«arxiv-2405.20087».heydeEq_complex_extension`
* `Papers.«arxiv-2405.20087».entire_heyde_ne_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 2, Lemma 2.8 (`\label{le4}`, `(\ref{14.03.1})`, `main.tex:427-439`):
  `charFunSliceComplex`, `entire_charFun_slice_and_norm_le`.
* Section 3, Theorem 3.1 Step 2 (`[Rima, Lemma 3.3]`, `main.tex:606-614`):
  `heydeEq_complex_extension`, `entire_heyde_ne_zero`.
* Section 3, Theorem 3.1 Step 3 (`main.tex:616-631`):
  `entire_quadratic_bound_of_max_le_exp_quadratic`,
  `entire_zeroFree_order_two_eq_exp_quadratic`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2405_20087

/-! ### Shared Complex-Analytic Helpers -/

private lemma eq_of_differentiable_eq_on_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hreal : ∀ s : ℝ, f (s : ℂ) = g (s : ℂ)) : f = g := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  refine hf_an.eq_of_frequently_eq (z₀ := 0) hg_an ?_
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, h0V, hVU⟩ := hU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hr_sub ?_, ?_⟩, hreal (r / 2)⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  · simp [hr_pos.ne']

/-! ### Part 1: Zero-Free Entire Functions of Order at Most 2 -/

section HadamardOrderTwo

private lemma quad_le_rpow_five_halves {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr1 : 1 ≤ r) (hrAB : (A + B) ^ 2 ≤ r) :
    A * r ^ 2 + B * r ≤ r ^ (5 / 2 : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_le_sq : r ≤ r ^ 2 := by nlinarith
  have h1 : A * r ^ 2 + B * r ≤ (A + B) * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr_le_sq hB]
  have hsqrt : A + B ≤ r ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc A + B = Real.sqrt ((A + B) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrAB
  have h2 : (A + B) * r ^ 2 ≤ r ^ (1 / 2 : ℝ) * r ^ 2 :=
    mul_le_mul_of_nonneg_right hsqrt (sq_nonneg r)
  have h3 : r ^ (1 / 2 : ℝ) * r ^ 2 = r ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]
    norm_num
  linarith

private lemma rpow_five_halves_mul_sqrt_le_pow {R : ℝ} {n : ℕ} (hR : 1 ≤ R) (hn : 3 ≤ n) :
    R ^ (5 / 2 : ℝ) * Real.sqrt R ≤ R ^ n := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have h3 : R ^ (5 / 2 : ℝ) * Real.sqrt R = R ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos]
    norm_num
  rw [h3]
  exact pow_le_pow_right₀ hR hn

/-- **Hadamard exponential-quadratic representation for zero-free entire functions of order `≤ 2`**:
every zero-free entire function `f : ℂ → ℂ` satisfying `‖f z‖ ≤ C * exp (A * ‖z‖ ^ 2 + B * ‖z‖)`
for constants `C, A, B ≥ 0` has the form `f z = exp (a * z ^ 2 + b * z + c)`. -/
theorem entire_zeroFree_order_two_eq_exp_quadratic {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∀ z : ℂ, f z ≠ 0)
    (hbound : ∃ C A B : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2 + B * ‖z‖)) :
    ∃ a b c : ℂ, ∀ z : ℂ, f z = Complex.exp (a * z ^ 2 + b * z + c) := by
  obtain ⟨C, A, B, hC, hA, hB, hf_le⟩ := hbound
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  have h0_notMem : (0 : ℂ) ∉ f '' Set.univ := by
    rintro ⟨z, -, hz⟩
    exact hf0 z hz
  obtain ⟨H, hH_on, hH_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_univ hf.differentiableOn h0_notMem
  have hH : Differentiable ℂ H := differentiableOn_univ.mp hH_on
  have hH_eq : ∀ z : ℂ, Complex.exp (H z) = f z := fun z ↦ hH_exp (Set.mem_univ z)
  have hcexp_bigO :
      (fun z : ℂ ↦ Complex.exp (H z)) =O[cobounded ℂ]
        (fun z : ℂ ↦ Real.exp (‖z‖ ^ (5 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_cobounded_le_norm (max 1 ((A + B) ^ 2))] with z hz
    have hr1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hrAB : (A + B) ^ 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
    rw [hH_eq z, Real.norm_eq_abs, Real.abs_exp]
    exact (hf_le z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (quad_le_rpow_five_halves hA hB hr1 hrAB)) hC)
  have hH_bigO : H =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ (5 / 2 : ℝ)) :=
    hH.isBigO_of_cexp_isBigO (by norm_num) hcexp_bigO
  obtain ⟨M, hM_pos, hM_bound⟩ := hH_bigO.exists_pos
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hM_bound.bound
  have hderiv_zero : ∀ n : ℕ, 3 ≤ n → iteratedDeriv n H 0 = 0 := by
    intro n hn
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let R : ℝ := max (max R₀ 1) (((n ! : ℝ) * M / ε + 1) ^ 2)
    have hR0 : R₀ ≤ R := (le_max_left R₀ 1).trans (le_max_left _ _)
    have hR1 : 1 ≤ R := (le_max_right R₀ 1).trans (le_max_left _ _)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hR_sq : ((n ! : ℝ) * M / ε + 1) ^ 2 ≤ R := le_max_right _ _
    have hsqrt_ge : (n ! : ℝ) * M / ε < Real.sqrt R := by
      have hnonneg : 0 ≤ (n ! : ℝ) * M / ε + 1 := by positivity
      calc (n ! : ℝ) * M / ε < (n ! : ℝ) * M / ε + 1 := lt_add_one _
        _ = Real.sqrt (((n ! : ℝ) * M / ε + 1) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hR_sq
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    have h_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖H z‖ ≤ M * R ^ (5 / 2 : ℝ) := by
      intro z hz
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz0 : R₀ ≤ ‖z‖ := hzR ▸ hR0
      have hb := hR₀ hz0
      rw [Set.mem_ofPred_eq, hzR, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hR_pos.le _)] at hb
      exact hb
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos
      hH.diffContOnCl h_sphere
    have hpow_le : R ^ (5 / 2 : ℝ) * Real.sqrt R ≤ R ^ n :=
      rpow_five_halves_mul_sqrt_le_pow hR1 hn
    have hdiv_le : R ^ (5 / 2 : ℝ) / R ^ n ≤ (Real.sqrt R)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hR_pos n), inv_mul_eq_div, le_div_iff₀ hsqrt_pos]
      exact hpow_le
    calc ‖iteratedDeriv n H 0‖ ≤ (n ! : ℝ) * (M * R ^ (5 / 2 : ℝ)) / R ^ n := hcauchy
      _ = (n ! : ℝ) * M * (R ^ (5 / 2 : ℝ) / R ^ n) := by ring
      _ ≤ (n ! : ℝ) * M * (Real.sqrt R)⁻¹ :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (n ! : ℝ) * M / Real.sqrt R := by rw [div_eq_mul_inv]
      _ ≤ ε := by
        rw [div_le_iff₀ hsqrt_pos]
        exact ((div_lt_iff₀ hε).mp hsqrt_ge).le.trans_eq (mul_comm _ _)
  refine ⟨(2 : ℂ)⁻¹ * iteratedDeriv 2 H 0, iteratedDeriv 1 H 0, H 0, fun z ↦ ?_⟩
  rw [← hH_eq z]
  congr 1
  have htaylor := (Complex.taylorSeries_eq_of_entire' 0 z hH).symm
  rw [htaylor]
  have hfin : (∑' n : ℕ, (n ! : ℂ)⁻¹ * iteratedDeriv n H 0 * (z - 0) ^ n) =
      ∑ n ∈ Finset.range 3, (n ! : ℂ)⁻¹ * iteratedDeriv n H 0 * (z - 0) ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
    simp [hderiv_zero n hge]
  rw [hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, iteratedDeriv_zero, sub_zero, pow_zero, pow_one, inv_one, one_mul, mul_one,
    zero_add]
  ring

/-- Explicit quadratic-exponential growth bound from a closed-ball maximum comparison against
`w ↦ ‖exp (-σ w² + i m w)‖`. -/
theorem norm_le_exp_quadratic_of_max_le_exp_quadratic {f : ℂ → ℂ} {σ m : ℝ}
    (hmax : ∀ r : ℝ, 0 ≤ r → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖f z‖ ≤ sSup ((fun w : ℂ ↦
        ‖Complex.exp (-(σ : ℂ) * w ^ 2 + Complex.I * (m : ℂ) * w)‖) ''
          Metric.closedBall (0 : ℂ) r)) :
    ∀ z : ℂ, ‖f z‖ ≤ Real.exp (|σ| * ‖z‖ ^ 2 + |m| * ‖z‖) := by
  intro z
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by
    simp [Metric.mem_closedBall]
  have hle := hmax ‖z‖ (norm_nonneg z) z hz_mem
  have hne : ((fun w : ℂ ↦
      ‖Complex.exp (-(σ : ℂ) * w ^ 2 + Complex.I * (m : ℂ) * w)‖) ''
        Metric.closedBall (0 : ℂ) ‖z‖).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self (norm_nonneg z), rfl⟩⟩
  refine hle.trans (csSup_le hne ?_)
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hw_le : ‖w‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (-(σ : ℂ) * w ^ 2 + Complex.I * (m : ℂ) * w).re
      ≤ ‖-(σ : ℂ) * w ^ 2 + Complex.I * (m : ℂ) * w‖ := Complex.re_le_norm _
    _ ≤ ‖-(σ : ℂ) * w ^ 2‖ + ‖Complex.I * (m : ℂ) * w‖ := norm_add_le _ _
    _ = |σ| * ‖w‖ ^ 2 + |m| * ‖w‖ := by
        simp [Complex.norm_real, Real.norm_eq_abs, norm_pow]
    _ ≤ |σ| * ‖z‖ ^ 2 + |m| * ‖z‖ := by
        have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) hw_le 2
        nlinarith [abs_nonneg σ, abs_nonneg m]

/-- Existential quadratic-exponential growth bound matching
`entire_zeroFree_order_two_eq_exp_quadratic` from a closed-ball maximum comparison against
`w ↦ ‖exp (-σ w² + i m w)‖`. -/
theorem entire_quadratic_bound_of_max_le_exp_quadratic {f : ℂ → ℂ} {σ m : ℝ}
    (hmax : ∀ r : ℝ, 0 ≤ r → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖f z‖ ≤ sSup ((fun w : ℂ ↦
        ‖Complex.exp (-(σ : ℂ) * w ^ 2 + Complex.I * (m : ℂ) * w)‖) ''
          Metric.closedBall (0 : ℂ) r)) :
    ∃ C A B : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖ ^ 2 + B * ‖z‖) :=
  ⟨1, |σ|, |m|, zero_le_one, abs_nonneg σ, abs_nonneg m, fun z ↦ by
    simpa [one_mul] using norm_le_exp_quadratic_of_max_le_exp_quadratic hmax z⟩

end HadamardOrderTwo

/-! ### Part 2: Lemma 2.8 (`\label{le4}`, Lukacs–Raikov Entire Extension & Ridge Bound) -/

section LukacsRaikov

section CharFunSliceDefs

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [MeasurableSpace K]

/-- Complexified Fourier–Stieltjes slice of a measure `μ` on `ℝ × K` at fixed dual character
`l : PontryaginDual (Multiplicative K)`:
`charFunSliceComplex μ l z = ∫ p, exp (i z p.1) * l(p.2) ∂μ`. -/
def charFunSliceComplex (μ : Measure (ℝ × K)) (l : PontryaginDual (Multiplicative K))
    (z : ℂ) : ℂ :=
  ∫ p : ℝ × K, Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ) ∂μ

/-- Definitional expansion of `charFunSliceComplex`. -/
theorem charFunSliceComplex_def (μ : Measure (ℝ × K)) (l : PontryaginDual (Multiplicative K)) :
    charFunSliceComplex μ l = fun z ↦
      ∫ p : ℝ × K,
        Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ) ∂μ := by
  rfl

/-- Pointwise evaluation of `charFunSliceComplex`. -/
theorem charFunSliceComplex_apply (μ : Measure (ℝ × K)) (l : PontryaginDual (Multiplicative K))
    (z : ℂ) :
    charFunSliceComplex μ l z =
      ∫ p : ℝ × K,
        Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ) ∂μ := by
  rfl

/-- On real arguments `s : ℝ`, `charFunSliceComplex μ l s` equals the LCA characteristic function
`μ.pontryaginCharFun (realGroupChar s l)`. -/
theorem charFunSliceComplex_ofReal (μ : Measure (ℝ × K))
    (l : PontryaginDual (Multiplicative K)) (s : ℝ) :
    charFunSliceComplex μ l (s : ℂ) = μ.pontryaginCharFun (realGroupChar s l) := by
  rw [charFunSliceComplex_apply, Measure.pontryaginCharFun_apply]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  rcases p with ⟨t, k⟩
  dsimp only
  rw [realGroupChar_coe_apply]
  congr 2
  ring

end CharFunSliceDefs

private lemma norm_cexp_I_mul_ofReal (z : ℂ) (x : ℝ) :
    ‖Complex.exp (Complex.I * z * (x : ℂ))‖ = Real.exp (-z.im * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_cexp_I_real (s x : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := by
  rw [norm_cexp_I_mul_ofReal]
  simp

private lemma abs_pow_le_one_add_pow_succ (x : ℝ) (n : ℕ) :
    |x| ^ n ≤ 1 + |x| ^ (n + 1) := by
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith [pow_nonneg (abs_nonneg x) (n + 1)]
  · push Not at hx
    have hle : |x| ^ n ≤ |x| ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg x) n) hx.le
    linarith

private lemma differentiable_iteratedDeriv_of_differentiable {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (n : ℕ) : Differentiable ℂ (iteratedDeriv n F) :=
  (contDiffOn_univ.mp ((Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).contDiffOn
    uniqueDiffOn_univ)).differentiable_iteratedDeriv' n

private lemma hasDerivAt_iteratedDeriv_comp_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ iteratedDeriv n F (t : ℂ)) (iteratedDeriv (n + 1) F (s : ℂ)) s := by
  have hdiff := (differentiable_iteratedDeriv_of_differentiable hF n (s : ℂ)).hasDerivAt
  rw [← iteratedDeriv_succ] at hdiff
  exact hdiff.comp_ofReal

private lemma hasDerivAt_integral_pow_mul_cexp {K : Type*} [MeasurableSpace K]
    (μ : Measure (ℝ × K)) [IsFiniteMeasure μ]
    (n : ℕ) (hpow : Integrable (fun p : ℝ × K ↦ |p.1| ^ (n + 1)) μ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ p : ℝ × K, (p.1 : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) ∂μ)
      (Complex.I *
        ∫ p : ℝ × K, (p.1 : ℂ) ^ (n + 1) * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ)) ∂μ) s := by
  let F_int : ℝ → ℝ × K → ℂ := fun t p ↦
    (p.1 : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ))
  let F'_int : ℝ → ℝ × K → ℂ := fun t p ↦
    Complex.I * ((p.1 : ℂ) ^ (n + 1) * Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)))
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (F_int t) μ := fun t ↦
    ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).measurable.comp
      measurable_fst |>.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F'_int s) μ :=
    (continuous_const.mul ((Complex.continuous_ofReal.pow (n + 1)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).measurable.comp
      measurable_fst |>.aestronglyMeasurable
  have hint_s : Integrable (F_int s) μ := by
    refine ((integrable_const (1 : ℝ)).add hpow).mono' (hmeas s) (.of_forall fun p ↦ ?_)
    simp only [F_int, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real,
      mul_one]
    exact abs_pow_le_one_add_pow_succ p.1 n
  have hbound : ∀ᵐ p ∂μ, ∀ t ∈ (Set.univ : Set ℝ), ‖F'_int t p‖ ≤ |p.1| ^ (n + 1) :=
    .of_forall fun p t _ ↦ by
      simp [F'_int, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real]
  have hdiff : ∀ᵐ p ∂μ, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F_int · p) (F'_int t p) t :=
    .of_forall fun p t _ ↦ by
      have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * z * (p.1 : ℂ)) (Complex.I * (p.1 : ℂ))
          (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul Complex.I).mul_const (p.1 : ℂ)
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (p.1 : ℂ)))
          (Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) * (Complex.I * (p.1 : ℂ))) t :=
        hlin.cexp.comp_ofReal
      have hmul := hexp.const_mul ((p.1 : ℂ) ^ n)
      convert hmul using 1
      ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (.of_forall hmeas) hint_s hmeas' hbound hpow hdiff).2
  simpa only [F_int, F'_int, integral_const_mul] using hres

private lemma iteratedDeriv_succ_real_eq {K : Type*} [MeasurableSpace K]
    (μ : Measure (ℝ × K)) [IsFiniteMeasure μ] {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (n : ℕ) (hpow : Integrable (fun p : ℝ × K ↦ |p.1| ^ (n + 1)) μ)
    (hn : ∀ s : ℝ, iteratedDeriv n F (s : ℂ) =
      Complex.I ^ n *
        ∫ p : ℝ × K, (p.1 : ℂ) ^ n * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ)) ∂μ) :
    ∀ s : ℝ, iteratedDeriv (n + 1) F (s : ℂ) =
      Complex.I ^ (n + 1) *
        ∫ p : ℝ × K, (p.1 : ℂ) ^ (n + 1) * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ)) ∂μ := by
  intro s
  have h1 := hasDerivAt_iteratedDeriv_comp_ofReal hF n s
  have h2 := (hasDerivAt_integral_pow_mul_cexp μ n hpow s).const_mul (Complex.I ^ n)
  rw [funext hn] at h1
  rw [h1.unique h2, ← mul_assoc, ← pow_succ]

private lemma tendsto_two_mul_one_sub_cos_div_sq (x : ℝ) :
    Tendsto (fun m : ℕ ↦ 2 * (1 - Real.cos (x / (m + 1 : ℝ))) / (1 / (m + 1 : ℝ)) ^ 2)
      atTop (𝓝 (x ^ 2)) := by
  have hinv_tendsto : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htrig : ∀ m : ℕ,
      2 * (1 - Real.cos (x / (m + 1 : ℝ))) / (1 / (m + 1 : ℝ)) ^ 2 =
        4 * (Real.sin (x / (2 * (m + 1 : ℝ))) / (1 / (m + 1 : ℝ))) ^ 2 := by
    intro m
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hcos : 1 - Real.cos (x / (m + 1 : ℝ)) = 2 * Real.sin (x / (2 * (m + 1 : ℝ))) ^ 2 := by
      have h2 := Real.cos_two_mul (x / (2 * (m + 1 : ℝ)))
      have harg : 2 * (x / (2 * (m + 1 : ℝ))) = x / (m + 1 : ℝ) := by field_simp [hm]
      rw [harg] at h2
      have hsc := Real.sin_sq_add_cos_sq (x / (2 * (m + 1 : ℝ)))
      linarith
    rw [hcos]
    field_simp [hm]
    ring
  simp_rw [htrig]
  by_cases hx : x = 0
  · subst hx
    simp
  · have hslope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0))
      simpa [Real.sin_zero, Real.cos_zero, sub_zero, smul_eq_mul, div_eq_inv_mul] using h
    have hseq : Tendsto (fun m : ℕ ↦ x / (2 * ((m : ℝ) + 1))) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall fun m ↦ ?_⟩
      · have hmul : Tendsto (fun m : ℕ ↦ (x / 2) * (1 / ((m : ℝ) + 1))) atTop (𝓝 ((x / 2) * 0)) :=
          tendsto_const_nhds.mul hinv_tendsto
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
      · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        exact div_ne_zero hx (by positivity)
    have hsin : Tendsto (fun m : ℕ ↦ Real.sin (x / (2 * ((m : ℝ) + 1))) /
        (x / (2 * ((m : ℝ) + 1)))) atTop (𝓝 1) := hslope.comp hseq
    have hrew : ∀ m : ℕ,
        4 * (Real.sin (x / (2 * ((m : ℝ) + 1))) / (1 / ((m : ℝ) + 1))) ^ 2 =
          x ^ 2 * (Real.sin (x / (2 * ((m : ℝ) + 1))) / (x / (2 * ((m : ℝ) + 1)))) ^ 2 := by
      intro m
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hx, hm]
      ring
    simp_rw [hrew]
    simpa using tendsto_const_nhds.mul (hsin.pow 2)

private lemma exists_tendsto_symm_second_diff_of_differentiable {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) :
    ∃ L : ℂ, Tendsto (fun m : ℕ ↦
      (2 * G 0 - G ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) -
        G ((-(1 / ((m : ℝ) + 1)) : ℝ) : ℂ)) /
          (((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ^ 2)) atTop (𝓝 L) := by
  let G₁ : ℂ → ℂ := dslope G 0
  have hG₁ : Differentiable ℂ G₁ := fun z ↦ (hG.analyticAt z).dslope 0 |>.differentiableAt
  let G₂ : ℂ → ℂ := dslope G₁ 0
  have hG₂ : Differentiable ℂ G₂ := fun z ↦ (hG₁.analyticAt z).dslope 0 |>.differentiableAt
  have hdecomp : ∀ z : ℂ, G z = G 0 + z * G₁ 0 + z ^ 2 * G₂ z := by
    intro z
    have h1 : z * G₁ z = G z - G 0 := by simpa [G₁, smul_eq_mul] using sub_smul_dslope G 0 z
    have h2 : z * G₂ z = G₁ z - G₁ 0 := by simpa [G₂, smul_eq_mul] using sub_smul_dslope G₁ 0 z
    linear_combination -h1 - z * h2
  have hdiff_eq : ∀ z : ℂ, z ≠ 0 → (2 * G 0 - G z - G (-z)) / z ^ 2 = -(G₂ z + G₂ (-z)) := by
    intro z hz
    have hnum : 2 * G 0 - G z - G (-z) = -(z ^ 2 * (G₂ z + G₂ (-z))) := by
      rw [hdecomp z, hdecomp (-z)]
      ring
    rw [hnum, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz)]
  refine ⟨-(G₂ 0 + G₂ 0), ?_⟩
  have hseq : Tendsto (fun m : ℕ ↦ ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun m : ℕ ↦
      -(G₂ ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) + G₂ (-((1 / ((m : ℝ) + 1) : ℝ) : ℂ))))
      atTop (𝓝 (-(G₂ 0 + G₂ 0))) :=
    (((hG₂.continuous.tendsto 0).comp hseq).add
      ((hG₂.continuous.tendsto 0).comp (by simpa using hseq.neg))).neg
  refine htend.congr fun m ↦ ?_
  have hm : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero one_ne_zero (by positivity : ((m : ℝ) + 1) ≠ 0))
  simpa [Complex.ofReal_neg] using (hdiff_eq _ hm).symm

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [MeasurableSpace K]

/-- **Lukacs–Raikov even moments and real derivatives**: if
`s ↦ μ.pontryaginCharFun (realGroupChar s 1)` extends to an entire function `F`, then every
even moment `p.1 ^ (2 * k)` is `μ`-integrable and every derivative `iteratedDeriv n F s`
(`n ≤ 2 * k`, `s : ℝ`) equals `i ^ n * ∫ p, p.1 ^ n * exp (i s p.1) ∂μ`. -/
theorem integrable_pow_two_mul_and_iteratedDeriv_eq (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1)) (k : ℕ) :
    Integrable (fun p : ℝ × K ↦ p.1 ^ (2 * k)) μ ∧
      ∀ n : ℕ, n ≤ 2 * k → ∀ s : ℝ,
        iteratedDeriv n F (s : ℂ) =
          Complex.I ^ n *
            ∫ p : ℝ × K, (p.1 : ℂ) ^ n * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ)) ∂μ := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro n hn s
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    simp only [iteratedDeriv_zero, pow_zero, one_mul, hF_real s, Measure.pontryaginCharFun_apply]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    rcases p with ⟨t, k⟩
    dsimp only
    rw [realGroupChar_coe_apply]
    simp only [PontryaginDual.one_apply, Circle.coe_one, mul_one]
    congr 1
    ring
  | succ k ih =>
    obtain ⟨hint_k, hderiv_k⟩ := ih
    -- Step 1: Prove integrability of `p.1 ^ (2 * (k + 1))` via Fatou on symmetric 2nd differences.
    let G : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ k * iteratedDeriv (2 * k) F z
    have hG : Differentiable ℂ G :=
      (differentiable_iteratedDeriv_of_differentiable hF (2 * k)).const_mul _
    have hG_real : ∀ s : ℝ,
        G (s : ℂ) = ∫ p : ℝ × K,
          (p.1 : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ)) ∂μ := by
      intro s
      dsimp only [G]
      rw [hderiv_k (2 * k) le_rfl s, ← mul_assoc]
      have hI : (-1 : ℂ) ^ k * Complex.I ^ (2 * k) = 1 := by
        rw [pow_mul, Complex.I_sq, ← mul_pow]
        simp
      rw [hI, one_mul]
    let hseq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    let ψ : ℕ → ℝ × K → ℝ := fun m p ↦
      p.1 ^ (2 * k) * (2 * (1 - Real.cos (p.1 / ((m : ℝ) + 1))) / (hseq m) ^ 2)
    have hψ_nonneg : ∀ m p, 0 ≤ ψ m p := fun m p ↦ by
      have hpow : 0 ≤ p.1 ^ (2 * k) := by rw [pow_mul]; positivity
      have hcos : 0 ≤ 1 - Real.cos (p.1 / ((m : ℝ) + 1)) := sub_nonneg.mpr (Real.cos_le_one _)
      exact mul_nonneg hpow (div_nonneg (by linarith) (sq_nonneg _))
    have hψ_meas : ∀ m, Measurable (ψ m) := fun m ↦
      ((continuous_pow (2 * k)).mul
        ((continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.comp (continuous_id.div_const _)))).div_const _)).measurable.comp
        measurable_fst
    have hψ_int : ∀ m, Integrable (ψ m) μ := fun m ↦ by
      refine (hint_k.const_mul (4 / (hseq m) ^ 2)).mono' (hψ_meas m).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg m p)]
      have hpow : 0 ≤ p.1 ^ (2 * k) := by rw [pow_mul]; positivity
      have hcos : 2 * (1 - Real.cos (p.1 / ((m : ℝ) + 1))) ≤ 4 := by
        linarith [Real.neg_one_le_cos (p.1 / ((m : ℝ) + 1))]
      calc p.1 ^ (2 * k) * (2 * (1 - Real.cos (p.1 / ((m : ℝ) + 1))) / (hseq m) ^ 2)
          ≤ p.1 ^ (2 * k) * (4 / (hseq m) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcos (sq_nonneg _)) hpow
        _ = 4 / (hseq m) ^ 2 * p.1 ^ (2 * k) := mul_comm _ _
    have hint_cexp : ∀ s : ℝ,
        Integrable (fun p : ℝ × K ↦
          (p.1 : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ))) μ := fun s ↦ by
      have hm : AEStronglyMeasurable (fun p : ℝ × K ↦
          (p.1 : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (s : ℂ) * (p.1 : ℂ))) μ :=
        ((Complex.continuous_ofReal.pow (2 * k)).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).measurable.comp
          measurable_fst |>.aestronglyMeasurable
      refine hint_k.mono' hm (.of_forall fun p ↦ ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real, mul_one]
      rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity)]
    have hψ_eq_diff : ∀ m : ℕ,
        ∫ p : ℝ × K, ψ m p ∂μ =
          ((2 * G 0 - G ((hseq m : ℝ) : ℂ) - G ((-hseq m : ℝ) : ℂ)) /
            ((hseq m : ℝ) : ℂ) ^ 2).re := by
      intro m
      have h0 : G 0 = G ((0 : ℝ) : ℂ) := by simp
      have hcomb :
          (2 * G 0 - G ((hseq m : ℝ) : ℂ) - G ((-hseq m : ℝ) : ℂ)) /
              ((hseq m : ℝ) : ℂ) ^ 2 =
            ∫ p : ℝ × K, ((ψ m p : ℝ) : ℂ) ∂μ := by
        have hint_sub : Integrable (fun a : ℝ × K ↦
            2 * ((a.1 : ℂ) ^ (2 * k) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (a.1 : ℂ))) -
              (a.1 : ℂ) ^ (2 * k) * Complex.exp (Complex.I * ((hseq m : ℝ) : ℂ) * (a.1 : ℂ))) μ :=
          ((hint_cexp 0).const_mul 2).sub (hint_cexp (hseq m))
        rw [h0, hG_real 0, hG_real (hseq m), hG_real (-hseq m), ← integral_const_mul,
          ← integral_sub ((hint_cexp 0).const_mul 2) (hint_cexp (hseq m)),
          ← integral_sub hint_sub (hint_cexp (-hseq m)), ← integral_div]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        have hcos_c : Complex.exp (Complex.I * ((hseq m : ℝ) : ℂ) * (p.1 : ℂ)) +
            Complex.exp (Complex.I * ((-hseq m : ℝ) : ℂ) * (p.1 : ℂ)) =
            ((2 * Real.cos (p.1 / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
          have h1 : Complex.I * ((hseq m : ℝ) : ℂ) * (p.1 : ℂ) =
              ((p.1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by simp [hseq]; ring
          have h2 : Complex.I * ((-hseq m : ℝ) : ℂ) * (p.1 : ℂ) =
              -((p.1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by simp [hseq]; ring
          rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
          ring
        simp only [ψ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        linear_combination ((p.1 : ℂ) ^ (2 * k) / ((hseq m : ℝ) : ℂ) ^ 2) * (-hcos_c) +
          (by push_cast; ring : (2 * (p.1 : ℂ) ^ (2 * k) -
            (p.1 : ℂ) ^ (2 * k) * ((2 * Real.cos (p.1 / ((m : ℝ) + 1)) : ℝ) : ℂ)) /
              ((hseq m : ℝ) : ℂ) ^ 2 -
            ((p.1 ^ (2 * k) * (2 * (1 - Real.cos (p.1 / ((m : ℝ) + 1))) / hseq m ^ 2) : ℝ) : ℂ) =
              0)
      rw [hcomb, show (∫ p : ℝ × K, ((ψ m p : ℝ) : ℂ) ∂μ) = ((∫ p : ℝ × K, ψ m p ∂μ : ℝ) : ℂ)
        from integral_ofReal, Complex.ofReal_re]
    obtain ⟨L, hL⟩ := exists_tendsto_symm_second_diff_of_differentiable hG
    have hψ_int_tendsto : Tendsto (fun m : ℕ ↦ ∫ p : ℝ × K, ψ m p ∂μ) atTop (𝓝 L.re) :=
      ((Complex.continuous_re.tendsto L).comp hL).congr fun m ↦ (hψ_eq_diff m).symm
    have hlint_tendsto :
        Tendsto (fun m : ℕ ↦ ∫⁻ p : ℝ × K, ENNReal.ofReal (ψ m p) ∂μ)
          atTop (𝓝 (ENNReal.ofReal L.re)) :=
      ((ENNReal.continuous_ofReal.tendsto L.re).comp hψ_int_tendsto).congr fun m ↦
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hψ_int m) (.of_forall (hψ_nonneg m))
    have hfatou := MeasureTheory.lintegral_liminf_le (μ := μ) (u := atTop)
      (f := fun m p ↦ ENNReal.ofReal (ψ m p)) (fun m ↦ (hψ_meas m).ennreal_ofReal)
    have hpt_lim : ∀ p : ℝ × K,
        liminf (fun m : ℕ ↦ ENNReal.ofReal (ψ m p)) atTop =
          ENNReal.ofReal (p.1 ^ (2 * (k + 1))) := fun p ↦ by
      have ht : Tendsto (fun m : ℕ ↦ ψ m p) atTop (𝓝 (p.1 ^ (2 * (k + 1)))) := by
        have hmul := tendsto_const_nhds (x := p.1 ^ (2 * k)) |>.mul
          (tendsto_two_mul_one_sub_cos_div_sq p.1)
        have hpow_eq : p.1 ^ (2 * k) * p.1 ^ 2 = p.1 ^ (2 * (k + 1)) := by ring
        simpa [ψ, hseq, hpow_eq] using hmul
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ht).liminf_eq
    have hlint_lt_top : ∫⁻ p : ℝ × K, ENNReal.ofReal (p.1 ^ (2 * (k + 1))) ∂μ < ⊤ := by
      calc ∫⁻ p : ℝ × K, ENNReal.ofReal (p.1 ^ (2 * (k + 1))) ∂μ
          = ∫⁻ p : ℝ × K, liminf (fun m : ℕ ↦ ENNReal.ofReal (ψ m p)) atTop ∂μ := by
            simp_rw [hpt_lim]
        _ ≤ liminf (fun m : ℕ ↦ ∫⁻ p : ℝ × K, ENNReal.ofReal (ψ m p) ∂μ) atTop := hfatou
        _ = ENNReal.ofReal L.re := hlint_tendsto.liminf_eq
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hint_k1 : Integrable (fun p : ℝ × K ↦ p.1 ^ (2 * (k + 1))) μ := by
      refine ⟨((continuous_pow (2 * (k + 1))).measurable.comp measurable_fst).aestronglyMeasurable,
        ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ by rw [pow_mul]; positivity)]
      exact hlint_lt_top
    -- Step 2: Differentiate under the integral sign at orders `2*k + 1` and `2*k + 2`.
    have hint_abs_2k2 : Integrable (fun p : ℝ × K ↦ |p.1| ^ (2 * k + 2)) μ := by
      refine hint_k1.congr (.of_forall fun p ↦ ?_)
      have heven : Even (2 * (k + 1)) := even_two_mul (k + 1)
      simpa [mul_add, mul_one] using (heven.pow_abs p.1).symm
    have hint_abs_2k1 : Integrable (fun p : ℝ × K ↦ |p.1| ^ (2 * k + 1)) μ := by
      refine ((integrable_const (1 : ℝ)).add hint_abs_2k2).mono'
        (((continuous_abs.pow (2 * k + 1)).measurable).comp measurable_fst).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact abs_pow_le_one_add_pow_succ p.1 (2 * k + 1)
    have hderiv_2k1 :=
      iteratedDeriv_succ_real_eq μ hF (2 * k) hint_abs_2k1 (hderiv_k (2 * k) le_rfl)
    have hderiv_2k2 :=
      iteratedDeriv_succ_real_eq μ hF (2 * k + 1) hint_abs_2k2 hderiv_2k1
    refine ⟨hint_k1, fun n hn s ↦ ?_⟩
    have hn' : n ≤ 2 * k + 2 := by omega
    rcases Nat.lt_or_eq_of_le hn' with hlt | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · exact hderiv_k n (Nat.lt_succ_iff.mp hlt') s
      · exact hderiv_2k1 s
    · exact hderiv_2k2 s

/-- Even derivatives at `0` of an entire base characteristic function equal `(-1)^k` times the
`(2k)`-th moment of the real coordinate. -/
theorem iteratedDeriv_two_mul_zero_eq (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1)) (k : ℕ) :
    iteratedDeriv (2 * k) F 0 =
      (-1 : ℂ) ^ k * ∫ p : ℝ × K, (p.1 : ℂ) ^ (2 * k) ∂μ := by
  have h := (integrable_pow_two_mul_and_iteratedDeriv_eq μ hF hF_real k).2 (2 * k) le_rfl 0
  have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by rw [pow_mul, Complex.I_sq]
  simpa [hI] using h

/-- **Exponential moment integrability**: if the base characteristic slice
`s ↦ μ.pontryaginCharFun (realGroupChar s 1)` extends to an entire function `F`, then
`p ↦ Real.exp (R * |p.1|)` is `μ`-integrable for every `R ≥ 0`. -/
theorem integrable_exp_mul_abs_of_entire_charFun (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun p : ℝ × K ↦ Real.exp (R * |p.1|)) μ := by
  let ρ : ℝ := R + 1
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F z‖ ≤ M₀ := fun z hz ↦
    (hM z hz).trans (le_max_left M 0)
  have hmoment_le : ∀ k : ℕ,
      ∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ ≤ ((2 * k)! : ℝ) * M₀ / ρ ^ (2 * k) := by
    intro k
    have h0 := iteratedDeriv_two_mul_zero_eq μ hF hF_real k
    have hreal_int : ∫ p : ℝ × K, (p.1 : ℂ) ^ (2 * k) ∂μ =
        ((∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ : ℝ) : ℂ) := by
      calc ∫ p : ℝ × K, (p.1 : ℂ) ^ (2 * k) ∂μ
          = ∫ p : ℝ × K, ((p.1 ^ (2 * k) : ℝ) : ℂ) ∂μ := by
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            simp
        _ = ((∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ : ℝ) : ℂ) := integral_ofReal
    have hnonneg : 0 ≤ ∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ :=
      integral_nonneg fun p ↦ by rw [pow_mul]; positivity
    have hnorm_eq : ‖iteratedDeriv (2 * k) F 0‖ = ∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ := by
      rw [h0, hreal_int, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [← hnorm_eq]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (2 * k) hρ_pos
      hF.diffContOnCl hM₀_sphere
  let g : ℕ → ℝ × K → ℝ := fun k p ↦ (R * p.1) ^ (2 * k) / ((2 * k)! : ℝ)
  have hg_nonneg : ∀ k p, 0 ≤ g k p := fun k p ↦ by
    have h1 : 0 ≤ (R * p.1) ^ (2 * k) := by rw [pow_mul]; positivity
    positivity
  have hg_meas : ∀ k, Measurable (fun p : ℝ × K ↦ ENNReal.ofReal (g k p)) := fun k ↦
    (((continuous_const.mul continuous_id).pow (2 * k)).div_const _).measurable.comp
      measurable_fst |>.ennreal_ofReal
  have hcosh_eq : ∀ p : ℝ × K,
      ENNReal.ofReal (Real.cosh (R * p.1)) = ∑' k : ℕ, ENNReal.ofReal (g k p) := fun p ↦ by
    have hsum := Real.hasSum_cosh (R * p.1)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg k p) hsum.summable]
  have hterm_le : ∀ k : ℕ,
      ∫⁻ p : ℝ × K, ENNReal.ofReal (g k p) ∂μ ≤
        ENNReal.ofReal (M₀ * ((R / ρ) ^ 2) ^ k) := by
    intro k
    have hint_k := (integrable_pow_two_mul_and_iteratedDeriv_eq μ hF hF_real k).1
    have hg_eq : ∀ p : ℝ × K, g k p = (R ^ (2 * k) / ((2 * k)! : ℝ)) * p.1 ^ (2 * k) := fun p ↦ by
      simp only [g, mul_pow]
      ring
    have hg_int : Integrable (g k) μ := by
      simpa only [← hg_eq] using hint_k.const_mul (R ^ (2 * k) / ((2 * k)! : ℝ))
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall (hg_nonneg k))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hg_eq]
    rw [integral_const_mul]
    have hfac_ne : ((2 * k)! : ℝ) ≠ 0 := by positivity
    calc (R ^ (2 * k) / ((2 * k)! : ℝ)) * ∫ p : ℝ × K, p.1 ^ (2 * k) ∂μ
        ≤ (R ^ (2 * k) / ((2 * k)! : ℝ)) * (((2 * k)! : ℝ) * M₀ / ρ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (hmoment_le k) (by positivity)
      _ = M₀ * ((R / ρ) ^ 2) ^ k := by
          rw [← pow_mul, div_pow]
          field_simp [hfac_ne, (pow_pos hρ_pos (2 * k)).ne']
  have hratio_lt : (R / ρ) ^ 2 < 1 := by
    have h1 : R / ρ < 1 := (div_lt_one hρ_pos).mpr (by dsimp [ρ]; linarith)
    have h0 : 0 ≤ R / ρ := div_nonneg hR hρ_pos.le
    nlinarith
  have hgeom : Summable (fun k : ℕ ↦ M₀ * ((R / ρ) ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hratio_lt).mul_left M₀
  have hcosh_lt_top : ∫⁻ p : ℝ × K, ENNReal.ofReal (Real.cosh (R * p.1)) ∂μ < ⊤ := by
    calc ∫⁻ p : ℝ × K, ENNReal.ofReal (Real.cosh (R * p.1)) ∂μ
        = ∫⁻ p : ℝ × K, ∑' k : ℕ, ENNReal.ofReal (g k p) ∂μ := by simp_rw [hcosh_eq]
      _ = ∑' k : ℕ, ∫⁻ p : ℝ × K, ENNReal.ofReal (g k p) ∂μ :=
          MeasureTheory.lintegral_tsum (fun k ↦ (hg_meas k).aemeasurable)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M₀ * ((R / ρ) ^ 2) ^ k) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' k : ℕ, M₀ * ((R / ρ) ^ 2) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hexp_le_two_cosh : ∀ x : ℝ, Real.exp (R * |x|) ≤ 2 * Real.cosh (R * x) := fun x ↦ by
    rw [Real.cosh_eq]
    have hmul : 2 * ((Real.exp (R * x) + Real.exp (-(R * x))) / 2) =
        Real.exp (R * x) + Real.exp (-(R * x)) := by ring
    rw [hmul]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-(R * x))]
    · rw [abs_of_nonpos hx, mul_neg]
      linarith [Real.exp_pos (R * x)]
  have hexp_meas : AEStronglyMeasurable (fun p : ℝ × K ↦ Real.exp (R * |p.1|)) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp
      measurable_fst).aestronglyMeasurable
  refine ⟨hexp_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ (Real.exp_pos _).le)]
  calc ∫⁻ p : ℝ × K, ENNReal.ofReal (Real.exp (R * |p.1|)) ∂μ
      ≤ ∫⁻ p : ℝ × K, ENNReal.ofReal (2 * Real.cosh (R * p.1)) ∂μ :=
        MeasureTheory.lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hexp_le_two_cosh p.1)
    _ = ∫⁻ p : ℝ × K, ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (R * p.1)) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = ENNReal.ofReal 2 * ∫⁻ p : ℝ × K, ENNReal.ofReal (Real.cosh (R * p.1)) ∂μ :=
        MeasureTheory.lintegral_const_mul _
          ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable.comp
            measurable_fst).ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcosh_lt_top

variable [OpensMeasurableSpace K]

private lemma measurable_snd_char (l : PontryaginDual (Multiplicative K)) :
    Measurable (fun p : ℝ × K ↦ (l (Multiplicative.ofAdd p.2) : ℂ)) :=
  ((continuous_subtype_val.comp ((map_continuous l).comp continuous_ofAdd)).measurable).comp
    measurable_snd

/-- **Entirety of every characteristic slice**: for every dual character
`l : PontryaginDual (Multiplicative K)`, `charFunSliceComplex μ l` is entire on `ℂ`. -/
theorem differentiable_charFunSliceComplex (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    (l : PontryaginDual (Multiplicative K)) :
    Differentiable ℂ (charFunSliceComplex μ l) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 2
  have hR : 0 ≤ R := by positivity
  have hint_exp : Integrable (fun p : ℝ × K ↦ Real.exp (R * |p.1|)) μ :=
    integrable_exp_mul_abs_of_entire_charFun μ hF hF_real hR
  let g : ℂ → ℝ × K → ℂ := fun z p ↦
    Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ)
  let g' : ℂ → ℝ × K → ℂ := fun z p ↦
    Complex.I * (p.1 : ℂ) * Complex.exp (Complex.I * z * (p.1 : ℂ)) *
      (l (Multiplicative.ofAdd p.2) : ℂ)
  have hmeas_g : ∀ z : ℂ, AEStronglyMeasurable (g z) μ := fun z ↦
    ((((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable.comp measurable_fst).mul
      (measurable_snd_char l))).aestronglyMeasurable
  have hmeas_g' : AEStronglyMeasurable (g' z₀) μ :=
    ((((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).measurable.comp measurable_fst).mul
      (measurable_snd_char l)).aestronglyMeasurable
  have hint_g0 : Integrable (g z₀) μ := by
    refine hint_exp.mono' (hmeas_g z₀) (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_cexp_I_mul_ofReal, Circle.norm_coe, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have him : |z₀.im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
    calc -z₀.im * p.1 ≤ |-z₀.im * p.1| := le_abs_self _
      _ = |z₀.im| * |p.1| := by rw [abs_mul, abs_neg]
      _ ≤ R * |p.1| := mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (abs_nonneg _)
  have hbound : ∀ᵐ p ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖g' z p‖ ≤ Real.exp (R * |p.1|) :=
    .of_forall fun p z hz ↦ by
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := add_comm _ _
      have him : -z.im * p.1 ≤ (‖z₀‖ + 1) * |p.1| := by
        calc -z.im * p.1 ≤ |-z.im * p.1| := le_abs_self _
          _ = |z.im| * |p.1| := by rw [abs_mul, abs_neg]
          _ ≤ ‖z‖ * |p.1| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _)
          _ ≤ (‖z₀‖ + 1) * |p.1| := mul_le_mul_of_nonneg_right hz_norm (abs_nonneg _)
      have habs_le_exp : |p.1| ≤ Real.exp |p.1| := by linarith [Real.add_one_le_exp |p.1|]
      have hnorm : ‖g' z p‖ = |p.1| * Real.exp (-z.im * p.1) := by
        simp [g', Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_ofReal]
      rw [hnorm]
      calc |p.1| * Real.exp (-z.im * p.1)
          ≤ Real.exp |p.1| * Real.exp ((‖z₀‖ + 1) * |p.1|) :=
            mul_le_mul habs_le_exp (Real.exp_le_exp.mpr him) (Real.exp_pos _).le
              (Real.exp_pos _).le
        _ = Real.exp (R * |p.1|) := by
            rw [← Real.exp_add]
            congr 1
            dsimp [R]
            ring
  have hdiff : ∀ᵐ p ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (g · p) (g' z p) z :=
    .of_forall fun p z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (p.1 : ℂ)) (Complex.I * (p.1 : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (p.1 : ℂ)
      have hmul := hlin.cexp.mul_const (l (Multiplicative.ofAdd p.2) : ℂ)
      convert hmul using 1
      dsimp only [g']
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (.of_forall hmeas_g) hint_g0 hmeas_g' hbound hint_exp hdiff).2.differentiableAt

/-- Uniqueness of the entire extension at `l = 1`: `charFunSliceComplex μ 1 = F`. -/
theorem charFunSliceComplex_one_eq (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1)) :
    charFunSliceComplex μ 1 = F := by
  refine eq_of_differentiable_eq_on_real (differentiable_charFunSliceComplex μ hF hF_real 1) hF
    fun s ↦ ?_
  rw [charFunSliceComplex_ofReal, hF_real]

/-- **Ridge inequality**: every complexified characteristic slice is dominated in modulus by
the base slice on the imaginary axis, `‖charFunSliceComplex μ l z‖ ≤ ‖F (i * z.im)‖`. -/
theorem norm_charFunSliceComplex_le_ridge (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    (l : PontryaginDual (Multiplicative K)) (z : ℂ) :
    ‖charFunSliceComplex μ l z‖ ≤ ‖F (Complex.I * (z.im : ℂ))‖ := by
  have hF1 : F (Complex.I * (z.im : ℂ)) =
      ((∫ p : ℝ × K, Real.exp (-z.im * p.1) ∂μ : ℝ) : ℂ) := by
    calc F (Complex.I * (z.im : ℂ))
        = charFunSliceComplex μ 1 (Complex.I * (z.im : ℂ)) := by
          rw [charFunSliceComplex_one_eq μ hF hF_real]
      _ = ∫ p : ℝ × K, ((Real.exp (-z.im * p.1) : ℝ) : ℂ) ∂μ := by
          rw [charFunSliceComplex_apply]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          simp only [PontryaginDual.one_apply, Circle.coe_one, mul_one, Complex.ofReal_exp]
          congr 1
          push_cast
          linear_combination (z.im : ℂ) * (p.1 : ℂ) * Complex.I_sq
      _ = ((∫ p : ℝ × K, Real.exp (-z.im * p.1) ∂μ : ℝ) : ℂ) := integral_ofReal
  have hnonneg : 0 ≤ ∫ p : ℝ × K, Real.exp (-z.im * p.1) ∂μ :=
    integral_nonneg fun p ↦ (Real.exp_pos _).le
  have hF_norm : ‖F (Complex.I * (z.im : ℂ))‖ = ∫ p : ℝ × K, Real.exp (-z.im * p.1) ∂μ := by
    rw [hF1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hF_norm, charFunSliceComplex_apply]
  calc ‖∫ p : ℝ × K,
          Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ) ∂μ‖
      ≤ ∫ p : ℝ × K,
          ‖Complex.exp (Complex.I * z * (p.1 : ℂ)) * (l (Multiplicative.ofAdd p.2) : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ p : ℝ × K, Real.exp (-z.im * p.1) ∂μ := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        rw [norm_mul, norm_cexp_I_mul_ofReal, Circle.norm_coe, mul_one]

/-- Pointwise disk-maximum inequality for complexified characteristic slices. -/
theorem norm_charFunSliceComplex_le_sSup_closedBall (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    (l : PontryaginDual (Multiplicative K)) {r : ℝ}
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖charFunSliceComplex μ l z‖ ≤
      sSup ((fun s : ℂ ↦ ‖F s‖) '' Metric.closedBall (0 : ℂ) r) := by
  have hw_mem : Complex.I * (z.im : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (Complex.abs_im_le_norm z).trans hz_le
  have hbdd : BddAbove ((fun s : ℂ ↦ ‖F s‖) '' Metric.closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall (0 : ℂ) r).image hF.continuous.norm).bddAbove
  exact (norm_charFunSliceComplex_le_ridge μ hF hF_real l z).trans
    (le_csSup hbdd ⟨_, hw_mem, rfl⟩)

/-- Disk-maximum inequality: on every closed disk of radius `r ≥ 0`,
`max_{|s| ≤ r} ‖charFunSliceComplex μ l s‖ ≤ max_{|s| ≤ r} ‖F s‖`. -/
theorem sSup_norm_charFunSliceComplex_le (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    (l : PontryaginDual (Multiplicative K)) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun s : ℂ ↦ ‖charFunSliceComplex μ l s‖) '' Metric.closedBall (0 : ℂ) r) ≤
      sSup ((fun s : ℂ ↦ ‖F s‖) '' Metric.closedBall (0 : ℂ) r) := by
  have hne : ((fun s : ℂ ↦ ‖charFunSliceComplex μ l s‖) '' Metric.closedBall (0 : ℂ) r).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self hr, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_charFunSliceComplex_le_sSup_closedBall μ hF hF_real l hz

/-- **Entire extension and ridge maximum bound for product characteristic functions**: for any
probability measure `μ` on `ℝ × K` whose base slice `s ↦ μ.pontryaginCharFun (realGroupChar s 1)`
extends to an entire function `F`, every slice `charFunSliceComplex μ l` is entire, extends
`s ↦ μ.pontryaginCharFun (realGroupChar s l)` from `ℝ` to `ℂ`, satisfies the ridge bound
`‖charFunSliceComplex μ l z‖ ≤ ‖F (i * z.im)‖`, and obeys the closed-disk maximum inequality. -/
theorem entire_charFun_slice_and_norm_le (μ : Measure (ℝ × K)) [IsProbabilityMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_real : ∀ s : ℝ, F (s : ℂ) = μ.pontryaginCharFun (realGroupChar s 1))
    (l : PontryaginDual (Multiplicative K)) :
    Differentiable ℂ (charFunSliceComplex μ l) ∧
      (∀ s : ℝ, charFunSliceComplex μ l (s : ℂ) = μ.pontryaginCharFun (realGroupChar s l)) ∧
      (∀ z : ℂ, ‖charFunSliceComplex μ l z‖ ≤ ‖F (Complex.I * (z.im : ℂ))‖) ∧
      (∀ r : ℝ, 0 ≤ r →
        sSup ((fun s : ℂ ↦ ‖charFunSliceComplex μ l s‖) '' Metric.closedBall (0 : ℂ) r) ≤
          sSup ((fun s : ℂ ↦ ‖F s‖) '' Metric.closedBall (0 : ℂ) r)) :=
  ⟨differentiable_charFunSliceComplex μ hF hF_real l,
   charFunSliceComplex_ofReal μ l,
   norm_charFunSliceComplex_le_ridge μ hF hF_real l,
   fun _ hr ↦ sSup_norm_charFunSliceComplex_le μ hF hF_real l hr⟩

end LukacsRaikov

/-! ### Part 3: Complexified Heyde Equation & Nonvanishing on `ℂ` -/

section ComplexHeyde

/-- **Complexification of a Heyde-type equation**: if entire functions
`f₁, f₂, g₁, g₂ : ℂ → ℂ` satisfy `f₁ (s₁ + s₂) * f₂ (s₁ + a s₂) = g₁ (s₁ - s₂) * g₂ (s₁ - a s₂)`
for all `s₁, s₂ : ℝ`, then the same identity holds for all `s₁, s₂ : ℂ`. -/
theorem heydeEq_complex_extension {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a : ℝ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (hg₁ : Differentiable ℂ g₁) (hg₂ : Differentiable ℂ g₂)
    (hreal : ∀ s₁ s₂ : ℝ,
      f₁ ((s₁ + s₂ : ℝ) : ℂ) * f₂ ((s₁ + a * s₂ : ℝ) : ℂ) =
        g₁ ((s₁ - s₂ : ℝ) : ℂ) * g₂ ((s₁ - a * s₂ : ℝ) : ℂ)) :
    ∀ s₁ s₂ : ℂ,
      f₁ (s₁ + s₂) * f₂ (s₁ + (a : ℂ) * s₂) =
        g₁ (s₁ - s₂) * g₂ (s₁ - (a : ℂ) * s₂) := by
  have hstep1 : ∀ s₂ : ℝ, ∀ s₁ : ℂ,
      f₁ (s₁ + (s₂ : ℂ)) * f₂ (s₁ + (a : ℂ) * (s₂ : ℂ)) =
        g₁ (s₁ - (s₂ : ℂ)) * g₂ (s₁ - (a : ℂ) * (s₂ : ℂ)) := by
    intro s₂
    have heq :
        (fun z : ℂ ↦ f₁ (z + (s₂ : ℂ)) * f₂ (z + (a : ℂ) * (s₂ : ℂ))) =
          (fun z : ℂ ↦ g₁ (z - (s₂ : ℂ)) * g₂ (z - (a : ℂ) * (s₂ : ℂ))) := by
      refine eq_of_differentiable_eq_on_real ?_ ?_ fun s₁ ↦ ?_
      · exact (hf₁.comp (differentiable_id.add_const _)).mul
          (hf₂.comp (differentiable_id.add_const _))
      · exact (hg₁.comp (differentiable_id.sub_const _)).mul
          (hg₂.comp (differentiable_id.sub_const _))
      · simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hreal s₁ s₂
    exact congrFun heq
  intro s₁
  have heq2 :
      (fun z : ℂ ↦ f₁ (s₁ + z) * f₂ (s₁ + (a : ℂ) * z)) =
        (fun z : ℂ ↦ g₁ (s₁ - z) * g₂ (s₁ - (a : ℂ) * z)) := by
    refine eq_of_differentiable_eq_on_real ?_ ?_ fun s₂ ↦ hstep1 s₂ s₁
    · exact (hf₁.comp (differentiable_const s₁ |>.add differentiable_id)).mul
        (hf₂.comp ((differentiable_const s₁).add (differentiable_id.const_mul (a : ℂ))))
    · exact (hg₁.comp (differentiable_const s₁ |>.sub differentiable_id)).mul
        (hg₂.comp ((differentiable_const s₁).sub (differentiable_id.const_mul (a : ℂ))))
  exact congrFun heq2

private lemma entire_heyde_ne_zero_left {f g : ℂ → ℂ} {a : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha1 : a ≠ -1) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (heq : ∀ s₁ s₂ : ℂ,
      f (s₁ + s₂) * g (s₁ + (a : ℂ) * s₂) = f (s₁ - s₂) * g (s₁ - (a : ℂ) * s₂)) :
    ∀ z : ℂ, f z ≠ 0 := by
  intro z₀ hz₀
  let F₁ : ℂ → ℂ := fun t ↦ f ((1 - 2 * t) * z₀)
  let G₁ : ℂ → ℂ := fun t ↦ g ((1 - (1 + (a : ℂ)) * t) * z₀)
  have hF₁ : AnalyticOnNhd ℂ F₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr <|
      hf.comp (((differentiable_const 1).sub (differentiable_id.const_mul 2)).mul_const z₀)
  have hG₁ : AnalyticOnNhd ℂ G₁ Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr <|
      hg.comp (((differentiable_const 1).sub
        (differentiable_id.const_mul (1 + (a : ℂ)))).mul_const z₀)
  have hprod : ∀ t ∈ (Set.univ : Set ℂ), F₁ t • G₁ t = 0 := by
    intro t _
    have h := heq ((1 - t) * z₀) (t * z₀)
    have h1 : (1 - t) * z₀ + t * z₀ = z₀ := by ring
    have h2 : (1 - t) * z₀ - t * z₀ = (1 - 2 * t) * z₀ := by ring
    have h3 : (1 - t) * z₀ - (a : ℂ) * (t * z₀) = (1 - (1 + (a : ℂ)) * t) * z₀ := by ring
    rw [h1, h2, h3, hz₀, zero_mul] at h
    simpa [F₁, G₁, smul_eq_mul] using h.symm
  rcases hF₁.eq_zero_or_eq_zero_of_smul_eq_zero hG₁ hprod isPreconnected_univ with hF0 | hG0
  · have h := hF0 (2⁻¹ : ℂ) (Set.mem_univ _)
    rw [show F₁ (2⁻¹ : ℂ) = f 0 by simp [F₁]] at h
    exact hf0 h
  · have h1a : (1 : ℂ) + (a : ℂ) ≠ 0 := by
      intro h0
      have hreal : (1 : ℝ) + a = 0 := by exact_mod_cast h0
      exact ha1 (by linarith)
    have h := hG0 ((1 + (a : ℂ))⁻¹) (Set.mem_univ _)
    have hz : (1 - (1 + (a : ℂ)) * (1 + (a : ℂ))⁻¹) * z₀ = 0 := by
      rw [mul_inv_cancel₀ h1a, sub_self, zero_mul]
    rw [show G₁ ((1 + (a : ℂ))⁻¹) = g 0 by simp [G₁, hz]] at h
    exact hg0 h

/-- **Nonvanishing of entire solutions to the complexified Heyde equation**: if entire
functions `f, g : ℂ → ℂ` satisfy `f (s₁ + s₂) * g (s₁ + a s₂) = f (s₁ - s₂) * g (s₁ - a s₂)` on
`ℂ²` with `a ≠ 0`, `a ≠ -1`, `f 0 ≠ 0`, and `g 0 ≠ 0`, then neither `f` nor `g` has any zero in
`ℂ`. -/
theorem entire_heyde_ne_zero {f g : ℂ → ℂ} {a : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha0 : a ≠ 0) (ha1 : a ≠ -1) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (heq : ∀ s₁ s₂ : ℂ,
      f (s₁ + s₂) * g (s₁ + (a : ℂ) * s₂) = f (s₁ - s₂) * g (s₁ - (a : ℂ) * s₂)) :
    (∀ z : ℂ, f z ≠ 0) ∧ (∀ z : ℂ, g z ≠ 0) := by
  refine ⟨entire_heyde_ne_zero_left hf hg ha1 hf0 hg0 heq, ?_⟩
  have hainv1 : a⁻¹ ≠ -1 := by
    intro h
    have : a = -1 := by
      have h1 := congrArg (· * a) h
      rw [inv_mul_cancel₀ ha0] at h1
      linarith
    exact ha1 this
  have hswap : ∀ s₁ s₂ : ℂ,
      g (s₁ + s₂) * f (s₁ + (a⁻¹ : ℝ) * s₂) = g (s₁ - s₂) * f (s₁ - (a⁻¹ : ℝ) * s₂) := by
    intro s₁ s₂
    have ha0c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    have h := heq s₁ ((a : ℂ)⁻¹ * s₂)
    have hmul : (a : ℂ) * ((a : ℂ)⁻¹ * s₂) = s₂ := by
      rw [← mul_assoc, mul_inv_cancel₀ ha0c, one_mul]
    rw [hmul] at h
    rw [Complex.ofReal_inv]
    linear_combination h
  exact entire_heyde_ne_zero_left hg hf hainv1 hg0 hf0 hswap

end ComplexHeyde

end Papers.arxiv_2405_20087
