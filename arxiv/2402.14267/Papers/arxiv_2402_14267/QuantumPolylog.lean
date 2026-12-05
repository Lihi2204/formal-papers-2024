module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v1), https://arxiv.org/abs/2402.14267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Real Polylogarithm Estimates for Quantum Ideal Gases

This module provides the quantum statistics selector (`QuantumStat`) and analytic bounds on the
canonical real polylogarithm `Real.polylog` (`PaperLib.Analysis.SpecialFunctions.RealPolylog`)
used in Section 6 and Appendix B of `arXiv:2402.14267v1`
under standard Lean axioms:

- **Quantum statistics sign convention**: `QuantumStat` (`.fermi` / `.bose`), `QuantumStat.sign`,
  and sign-algebra lemmas (`neg_sign_eq_one_or_neg_one`, `neg_sign_sq`, `neg_sign_ne_zero`).
- **Exponential-argument calculus**: `hasDerivAt_polylog_exp` and `contDiffAt_polylog_exp` via
  `Real.hasDerivAt_polylog`.
- **Fermi–Dirac sign and lower bounds**: `gamma_mul_polylog_neg_eq_integral`,
  `polylog_neg_of_neg`, and `quarter_le_neg_sign_mul_polylog`.
- **Boundary continuity, unit-circle values, and asymptotic bounds**:
  `continuousOn_polylog_Icc_neg_one`, `one_lt_polylog_one`, `neg_polylog_neg_one_mem_Ioo`,
  `tendsto_polylog_div_self`, `abs_polylog_le_div_one_sub`, `abs_polylog_le_div_one_sub_sq`, and
  `abs_polylog_le_zeta_sum`.

## Formalization Notes

None in this module; see `Papers/arxiv_2402_14267/ClassicalRigidGas.lean` for Appendix B.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_14267

section QuantumStatistics

/-- Quantum statistics selector: Fermi–Dirac (`+`) or Bose–Einstein (`-`). -/
inductive QuantumStat : Type
  | fermi
  | bose
  deriving DecidableEq

/-- Sign convention `+1` for Fermi–Dirac and `-1` for Bose–Einstein (`±` in Eqs. `(20)`–`(21)`). -/
def QuantumStat.sign : QuantumStat → ℝ
  | .fermi => 1
  | .bose => -1

/-- Definitional unfolding of `QuantumStat.sign`. -/
theorem QuantumStat.sign_def (st : QuantumStat) :
    st.sign = match st with | .fermi => 1 | .bose => -1 := by
  cases st <;> rfl

/-- Sign of Fermi–Dirac statistics is `+1`. -/
@[simp, grind =]
theorem QuantumStat.sign_fermi : QuantumStat.sign .fermi = 1 := by rw [QuantumStat.sign_def]

/-- Sign of Bose–Einstein statistics is `-1`. -/
@[simp, grind =]
theorem QuantumStat.sign_bose : QuantumStat.sign .bose = -1 := by rw [QuantumStat.sign_def]

/-- The negated statistics factor `-st.sign` (`∓`) equals `1` or `-1`. -/
theorem QuantumStat.neg_sign_eq_one_or_neg_one (st : QuantumStat) :
    -st.sign = 1 ∨ -st.sign = -1 := by
  cases st <;> simp

/-- Squaring `st.sign` yields `1`. -/
@[simp, grind =]
theorem QuantumStat.sign_sq (st : QuantumStat) : st.sign ^ 2 = 1 := by
  cases st <;> simp

/-- Squaring `-st.sign` yields `1`. -/
theorem QuantumStat.neg_sign_sq (st : QuantumStat) : (-st.sign) ^ 2 = 1 := by
  simp

/-- `-st.sign` is nonzero. -/
theorem QuantumStat.neg_sign_ne_zero (st : QuantumStat) : -st.sign ≠ 0 := by
  cases st <;> simp

end QuantumStatistics

section PolylogCalculusAndBounds

/-- Exponential-argument derivative of `Real.polylog` for `u < 0` and `σ ∈ {1, -1}`:
`d/du Li_s(σ exp u) = Li_{s - 1}(σ exp u)`. -/
theorem hasDerivAt_polylog_exp (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : ℝ} (hu : u < 0) :
    HasDerivAt (fun r ↦ Real.polylog s (σ * Real.exp r))
      (Real.polylog (s - 1) (σ * Real.exp u)) u := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hz : |σ * Real.exp u| < 1 := by
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos u)]
    exact Real.exp_lt_one_iff.mpr hu
  have hz0 : σ * Real.exp u ≠ 0 := mul_ne_zero hσ_ne (Real.exp_ne_zero u)
  have hcomp := (Real.hasDerivAt_polylog s hz hz0).comp u ((Real.hasDerivAt_exp u).const_mul σ)
  refine hcomp.congr_deriv ?_
  rw [div_mul_cancel₀ _ hz0]

/-- Arbitrary-order smoothness of `r ↦ Real.polylog s (σ * Real.exp r)` on `r < 0` for
`σ ∈ {1, -1}`. -/
theorem contDiffAt_polylog_exp (n : ℕ) (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : ℝ} (hu : u < 0) :
    ContDiffAt ℝ n (fun r ↦ Real.polylog s (σ * Real.exp r)) u := by
  induction n generalizing s u with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨Iio 0, Iio_mem_nhds hu, fun r hr ↦
      (hasDerivAt_polylog_exp s hσ hr).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun r ↦ Real.polylog (s - 1) (σ * Real.exp r) • ContinuousLinearMap.id ℝ ℝ,
      ⟨Iio 0, Iio_mem_nhds hu, fun r hr ↦ ?_⟩, (ih (s - 1) hu).smul contDiffAt_const⟩
    refine (hasDerivAt_polylog_exp s hσ hr).hasFDerivAt.congr_fderiv ?_
    ext; simp [smul_eq_mul]

private lemma hasSum_polylog_neg_one_mul {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * w ^ (n + 1)) (w / (1 - w) ^ 2) := by
  have hsum := Real.hasSum_polylog (-1) hw
  rw [Real.polylog_neg_one_eq hw] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

private lemma integral_rpow_mul_exp_neg_succ {s : ℝ} (hs : -1 < s) (n : ℕ) :
    (n + 1 : ℝ) * ∫ t : ℝ in Ioi 0, t ^ s * Real.exp (-((n + 1 : ℝ) * t)) =
      Real.Gamma (s + 1) / (n + 1 : ℝ) ^ s := by
  have ha : 0 < s + 1 := by linarith
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hn
  simp only [add_sub_cancel_right] at hgam
  have hpow : (n + 1 : ℝ) ^ (-(s + 1)) = ((n + 1 : ℝ) ^ s)⁻¹ * (n + 1 : ℝ)⁻¹ := by
    rw [show -(s + 1) = -s + (-1 : ℝ) by ring, Real.rpow_add hn, Real.rpow_neg hn.le,
      Real.rpow_neg_one]
  rw [hgam, one_div, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, hpow]
  field_simp [hn.ne']

/-- Euler–Gamma Laplace integral representation of `Real.polylog s (-x)` for `s > -1` and
`0 < x < 1`:
`Γ(s + 1) * Li_s(-x) = ∫ t in (0, ∞), t ^ s * ((-x * exp(-t)) / (1 + x * exp(-t)) ^ 2)`. -/
theorem gamma_mul_polylog_neg_eq_integral {s : ℝ} (hs : -1 < s) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    Real.Gamma (s + 1) * Real.polylog s (-x) =
      ∫ t : ℝ in Ioi 0, t ^ s * ((-x * Real.exp (-t)) / (1 + x * Real.exp (-t)) ^ 2) := by
  have ha : 0 < s + 1 := by linarith
  have hax : |-x| < 1 := by rwa [abs_neg, abs_of_pos hx0]
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ s * ((n + 1 : ℝ) * (-x * Real.exp (-t)) ^ (n + 1))
  have hF_rew : ∀ (n : ℕ) (t : ℝ),
      F n t = ((n + 1 : ℝ) * (-x) ^ (n + 1)) *
        (t ^ s * Real.exp (-((n + 1 : ℝ) * t))) := fun n t ↦ by
    dsimp [F]
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((n + 1 : ℕ) : ℝ) * (-t) = -((n + 1 : ℝ) * t) by push_cast; ring]
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    have h0 : IntegrableOn (fun t : ℝ ↦ ((n + 1 : ℝ) * (-x) ^ (n + 1)) *
        (t ^ ((s + 1) - 1) * Real.exp (-((n + 1 : ℝ) * t)))) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha
        (by positivity : 0 < (n + 1 : ℝ))).const_mul _
    exact IntegrableOn.congr_fun h0 (fun t _ ↦ by
      rw [hF_rew n t, add_sub_cancel_right]) measurableSet_Ioi
  have hF_norm : ∀ n : ℕ,
      ∫ t in Ioi 0, ‖F n t‖ = Real.Gamma (s + 1) * (x ^ (n + 1) / (n + 1 : ℝ) ^ s) := fun n ↦ by
    have hcongr : Set.EqOn (fun t ↦ ‖F n t‖)
        (fun t ↦ ((n + 1 : ℝ) * x ^ (n + 1)) * (t ^ s * Real.exp (-((n + 1 : ℝ) * t))))
        (Ioi 0) := fun t ht ↦ by
      rw [mem_Ioi] at ht
      change ‖F n t‖ = _
      rw [hF_rew n t, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (n + 1 : ℝ)), abs_pow, abs_neg, abs_of_pos hx0,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      show ((n + 1 : ℝ) * x ^ (n + 1)) *
          ∫ t in Ioi 0, t ^ s * Real.exp (-((n + 1 : ℝ) * t)) =
        x ^ (n + 1) * ((n + 1 : ℝ) *
          ∫ t in Ioi 0, t ^ s * Real.exp (-((n + 1 : ℝ) * t))) by ring,
      integral_rpow_mul_exp_neg_succ hs n]
    ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Ioi 0, ‖F n t‖ := by
    simp_rw [hF_norm]
    exact (Real.summable_polylog_term s (by rwa [abs_of_pos hx0])).mul_left (Real.Gamma (s + 1))
  have hexch := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hLHS : ∑' n : ℕ, ∫ t in Ioi 0, F n t = Real.Gamma (s + 1) * Real.polylog s (-x) := by
    have hterm : ∀ n : ℕ, ∫ t in Ioi 0, F n t =
        Real.Gamma (s + 1) * ((-x) ^ (n + 1) / (n + 1 : ℝ) ^ s) := fun n ↦ by
      simp_rw [hF_rew n]
      rw [integral_const_mul,
        show ((n + 1 : ℝ) * (-x) ^ (n + 1)) *
            ∫ t in Ioi 0, t ^ s * Real.exp (-((n + 1 : ℝ) * t)) =
          (-x) ^ (n + 1) * ((n + 1 : ℝ) *
            ∫ t in Ioi 0, t ^ s * Real.exp (-((n + 1 : ℝ) * t))) by ring,
        integral_rpow_mul_exp_neg_succ hs n]
      ring
    simp_rw [hterm, tsum_mul_left, ← (Real.hasSum_polylog s hax).tsum_eq]
  have hRHS : ∫ t in Ioi 0, ∑' n : ℕ, F n t =
      ∫ t in Ioi 0, t ^ s * ((-x * Real.exp (-t)) / (1 + x * Real.exp (-t)) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    have hxt1 : |-x * Real.exp (-t)| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hx0, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right hx0.le (Real.exp_le_one_iff.mpr (by linarith))).trans_lt hx1
    dsimp [F]
    rw [tsum_mul_left, (hasSum_polylog_neg_one_mul hxt1).tsum_eq]
    ring_nf
  rw [← hLHS, hexch, hRHS]

private lemma integrableOn_fermi_kernel {s x : ℝ} (hs : -1 < s) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ s * ((x * Real.exp (-t)) / (1 + x * Real.exp (-t)) ^ 2))
      (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ((s + 1) - 1) * Real.exp (-(1 * t))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) one_pos
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ s * ((x * Real.exp (-t)) / (1 + x * Real.exp (-t)) ^ 2))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    have hden_ne : (1 + x * Real.exp (-t)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [mul_pos hx0 (Real.exp_pos (-t))])
    exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl ht.ne')).mul
      ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div
        ((continuousAt_const.add (continuousAt_const.mul
          (Real.continuous_exp.continuousAt.comp continuousAt_neg))).pow 2)
        hden_ne)).continuousWithinAt
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  have hden1 : 1 ≤ 1 + x * Real.exp (-t) := by linarith [mul_pos hx0 (Real.exp_pos (-t))]
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  exact (div_le_self (by positivity) (by nlinarith)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le hx1.le)

/-- Strict negativity of `Real.polylog s (-x)` for all `s > -1` and `0 < x < 1`. -/
theorem polylog_neg_of_neg {s : ℝ} (hs : -1 < s) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.polylog s (-x) < 0 := by
  have hΓ : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
  let G : ℝ → ℝ := fun t ↦ t ^ s * ((x * Real.exp (-t)) / (1 + x * Real.exp (-t)) ^ 2)
  have hG_eq : Real.Gamma (s + 1) * (-Real.polylog s (-x)) = ∫ t in Ioi 0, G t := by
    rw [mul_neg, gamma_mul_polylog_neg_eq_integral hs hx0 hx1, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [G]; ring
  have hG_pos : 0 < ∫ t in Ioi 0, G t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support G ∩ Ioi 0 := fun t ht ↦ ⟨(by
        dsimp [G]
        exact mul_pos (Real.rpow_pos_of_pos ht _)
          (div_pos (mul_pos hx0 (Real.exp_pos _)) (by positivity)) : 0 < G t).ne', ht⟩
      have hvol := measure_mono (μ := volume) hsub
      rw [Real.volume_Ioi] at hvol
      exact lt_of_lt_of_le (by simp) hvol
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp [G]; positivity
    · exact integrableOn_fermi_kernel hs hx0 hx1
  exact neg_pos.mp (pos_of_mul_pos_right (hG_eq.symm ▸ hG_pos) hΓ.le)

private lemma le_polylog_of_pos (s : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ Real.polylog s x := by
  have hsum := Real.hasSum_polylog s (by rwa [abs_of_pos hx0])
  have hge := hsum.summable.tsum_eq_zero_add
  push_cast at hge
  have htail : 0 ≤ ∑' n : ℕ, x ^ (n + 1 + 1) / (n + 1 + 1 : ℝ) ^ s :=
    tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hx0.le _) (by positivity)
  rw [← hsum.tsum_eq, hge]
  have h0 : x ^ (0 + 1) / ((0 : ℝ) + 1) ^ s = x := by simp
  linarith

/-- Uniform lower bound `x / 4 ≤ (-st.sign) * Real.polylog s (-st.sign * x)` for `0 < x < 1`
and `s > -1`. -/
theorem quarter_le_neg_sign_mul_polylog (st : QuantumStat) {s : ℝ} (hs : -1 < s)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x / 4 ≤ (-st.sign) * Real.polylog s (-st.sign * x) := by
  cases st with
  | fermi =>
    simp only [QuantumStat.sign_fermi, neg_mul, one_mul]
    have ha : 0 < s + 1 := by linarith
    have hΓ : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos ha
    have hlow_int : IntegrableOn (fun t : ℝ ↦ (x / 4) * (t ^ s * Real.exp (-t))) (Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ ↦ (x / 4) * (t ^ ((s + 1) - 1) * Real.exp (-(1 * t))))
          (Ioi 0) := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha one_pos).const_mul (x / 4)
      exact IntegrableOn.congr_fun h0 (fun t _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi
    have hle_int := setIntegral_mono_on hlow_int (integrableOn_fermi_kernel hs hx0 hx1)
      measurableSet_Ioi fun t ht ↦ by
        rw [mem_Ioi] at ht
        have hexp1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hden0 : 0 < 1 + x * Real.exp (-t) := by positivity
        have hden : 1 + x * Real.exp (-t) < 2 := by nlinarith
        have hdiv : x / 4 ≤ x / (1 + x * Real.exp (-t)) ^ 2 :=
          div_le_div_of_nonneg_left hx0.le (by positivity) (by nlinarith)
        calc x / 4 * (t ^ s * Real.exp (-t))
            ≤ t ^ s * ((x / (1 + x * Real.exp (-t)) ^ 2) * Real.exp (-t)) := by
              rw [show x / 4 * (t ^ s * Real.exp (-t)) = t ^ s * ((x / 4) * Real.exp (-t))
                by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv
                (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
          _ = t ^ s * (x * Real.exp (-t) / (1 + x * Real.exp (-t)) ^ 2) := by ring
    have hRHS : ∫ t in Ioi 0, x / 4 * (t ^ s * Real.exp (-t)) =
        (x / 4) * Real.Gamma (s + 1) := by
      have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi ha one_pos
      simp only [add_sub_cancel_right, one_div, inv_one, Real.one_rpow, one_mul] at hgam
      rw [integral_const_mul, hgam]
    have hLHS : ∫ t in Ioi 0, t ^ s * (x * Real.exp (-t) / (1 + x * Real.exp (-t)) ^ 2) =
        Real.Gamma (s + 1) * (-Real.polylog s (-x)) := by
      rw [mul_neg, gamma_mul_polylog_neg_eq_integral hs hx0 hx1, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hRHS, hLHS] at hle_int
    exact (mul_le_mul_iff_right₀ hΓ).mp (by linarith)
  | bose =>
    simp only [QuantumStat.sign_bose, neg_neg, one_mul]
    exact (div_le_self hx0.le (by norm_num)).trans (le_polylog_of_pos s hx0 hx1)

private lemma summable_inv_succ_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ s)⁻¹ := by
  simpa [one_pow, one_div] using (Real.summable_polylog_term_one_iff s).mpr hs

/-- Continuity of `Real.polylog s` on `[-1, 1]` for `1 < s`. -/
theorem continuousOn_polylog_Icc_neg_one {s : ℝ} (hs : 1 < s) :
    ContinuousOn (Real.polylog s) (Icc (-1) 1) := by
  rw [funext (Real.polylog_def s)]
  refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
    (summable_inv_succ_rpow hs) fun n x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) s), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))

/-- Strict lower bound `1 < Real.polylog s 1` for `1 < s`. -/
theorem one_lt_polylog_one {s : ℝ} (hs : 1 < s) : 1 < Real.polylog s 1 := by
  have hs1 := (Real.summable_polylog_term_one_iff s).mpr hs
  have hsplit := hs1.tsum_eq_zero_add
  have hs_shift : Summable fun n : ℕ ↦ (1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℝ) + 1) ^ s := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs1
  have htail : 0 < ∑' n : ℕ, (1 : ℝ) ^ (n + 1 + 1) / ((n + 1 : ℝ) + 1) ^ s :=
    hs_shift.tsum_pos (fun n ↦ by positivity) 0 (by positivity)
  rw [Real.polylog_def, hsplit]
  have h0 : (1 : ℝ) ^ (0 + 1) / ((0 : ℝ) + 1) ^ s = 1 := by simp
  push_cast at h0 ⊢
  linarith

private lemma alternating_pos_of_strictAnti {a : ℕ → ℝ} {S : ℝ}
    (hsum : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) S) (ha_anti : StrictAnti a) :
    a 0 - a 1 ≤ S := by
  have hpair : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n * a n =
      ∑ k ∈ Finset.range K, (a (2 * k) - a (2 * k + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have he : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
      have ho : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, he]; ring
      rw [he, ho]
      ring
  have hge : ∀ K : ℕ, a 0 - a 1 ≤ ∑ n ∈ Finset.range (2 * (K + 1)), (-1 : ℝ) ^ n * a n :=
    fun K ↦ by
      rw [hpair (K + 1), Finset.sum_range_succ']
      have htail : 0 ≤ ∑ k ∈ Finset.range K, (a (2 * (k + 1)) - a (2 * (k + 1) + 1)) :=
        Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (ha_anti (by omega)).le
      simp only [mul_zero, zero_add]
      linarith
  have hmul : Tendsto (fun K : ℕ ↦ 2 * (K + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦ by omega⟩
  exact ge_of_tendsto (hsum.tendsto_sum_nat.comp hmul) (Eventually.of_forall hge)

/-- For `1 < s`, `-Real.polylog s (-1)` lies strictly inside `(0, 1)`. -/
theorem neg_polylog_neg_one_mem_Ioo {s : ℝ} (hs : 1 < s) :
    0 < -Real.polylog s (-1) ∧ -Real.polylog s (-1) < 1 := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ s)⁻¹
  have hs0 : 0 < s := by linarith
  have ha_anti : StrictAnti a := fun m n hmn ↦ by
    dsimp [a]
    refine inv_strictAnti₀ (by positivity) (Real.rpow_lt_rpow (by positivity) ?_ hs0)
    exact_mod_cast (by omega : m + 1 < n + 1)
  have ha_sum : Summable a := summable_inv_succ_rpow hs
  have hf_sum : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * a n := by
    refine ha_sum.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
  have h_eq : -Real.polylog s (-1) = ∑' n : ℕ, (-1 : ℝ) ^ n * a n := by
    rw [Real.polylog_def, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', neg_one_mul, neg_div, neg_neg, div_eq_mul_inv]
  have h_low : a 0 - a 1 ≤ -Real.polylog s (-1) := by
    rw [h_eq]
    exact alternating_pos_of_strictAnti hf_sum.hasSum ha_anti
  have h_pos : 0 < -Real.polylog s (-1) :=
    lt_of_lt_of_le (sub_pos.mpr (ha_anti one_pos)) h_low
  have h_tail_sum : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * a (n + 1) := by
    refine ((summable_nat_add_iff 1).2 ha_sum).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity)]
  have h_split : -Real.polylog s (-1) = a 0 - ∑' n : ℕ, (-1 : ℝ) ^ n * a (n + 1) := by
    rw [h_eq, hf_sum.tsum_eq_zero_add, pow_zero, one_mul, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun n ↦ ?_
    ring
  have h_tail_low : a 1 - a 2 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * a (n + 1) :=
    alternating_pos_of_strictAnti h_tail_sum.hasSum fun m n hmn ↦ ha_anti (by omega)
  have ha0 : a 0 = 1 := by simp [a]
  have h_lt : -Real.polylog s (-1) < 1 := by
    have htail_pos : 0 < a 1 - a 2 := sub_pos.mpr (ha_anti (by norm_num))
    linarith
  exact ⟨h_pos, h_lt⟩

/-- For `1 < s`, `-st.sign * Real.polylog s (-st.sign)` is strictly positive and unequal to `1`. -/
theorem neg_sign_mul_polylog_neg_sign_pos_and_ne_one (st : QuantumStat) {s : ℝ} (hs : 1 < s) :
    0 < -st.sign * Real.polylog s (-st.sign) ∧ -st.sign * Real.polylog s (-st.sign) ≠ 1 := by
  cases st with
  | fermi =>
    have hmem := neg_polylog_neg_one_mem_Ioo hs
    rw [QuantumStat.sign_fermi, neg_mul, one_mul]
    exact ⟨hmem.1, hmem.2.ne⟩
  | bose =>
    have hgt := one_lt_polylog_one hs
    rw [QuantumStat.sign_bose, neg_neg, one_mul]
    exact ⟨zero_lt_one.trans hgt, hgt.ne'⟩

/-- Small-argument asymptotic `Real.polylog s (σ * x) / (σ * x) → 1` as `x → 0⁺` for
`σ ∈ {1, -1}` (`App. B`, `drafta.tex:871`). -/
theorem tendsto_polylog_div_self (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun x : ℝ ↦ Real.polylog s (σ * x) / (σ * x)) (𝓝[>] 0) (𝓝 1) := by
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcont : Continuous (fun x : ℝ ↦ σ * x) := continuous_const.mul continuous_id
  have hmap : Tendsto (fun x : ℝ ↦ σ * x) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_ne_zero hσ_ne hx.ne'
  exact (Real.tendsto_polylog_div_self_nhdsNE_zero s).comp hmap

/-- Geometric bound `|Real.polylog b (σ * ξ)| ≤ ξ / (1 - ξ)` for `0 ≤ b`, `0 < ξ < 1`,
and `σ ∈ {1, -1}`. -/
theorem abs_polylog_le_div_one_sub {b ξ : ℝ} (hb : 0 ≤ b)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |Real.polylog b (σ * ξ)| ≤ ξ / (1 - ξ) := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hwx : |σ * ξ| < 1 := by rwa [abs_mul, hσ_abs, one_mul, abs_of_pos hξ0]
  have hsum := Real.hasSum_polylog b hwx
  have hgeom : HasSum (fun n : ℕ ↦ ξ ^ (n + 1)) (ξ / (1 - ξ)) := by
    have h0 := (hasSum_geometric_of_lt_one hξ0.le hξ1).mul_left ξ
    rw [← div_eq_mul_inv] at h0
    exact h0.congr_fun fun n ↦ pow_succ' ξ n
  have hle : ∀ n : ℕ, ‖(σ * ξ) ^ (n + 1) / (n + 1 : ℝ) ^ b‖ ≤ ξ ^ (n + 1) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, hσ_abs, one_mul, abs_of_pos hξ0,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) b)]
    exact div_le_self (pow_nonneg hξ0.le _) (Real.one_le_rpow hn1 hb)
  have hnsum : Summable fun n : ℕ ↦ ‖(σ * ξ) ^ (n + 1) / (n + 1 : ℝ) ^ b‖ :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm := norm_tsum_le_tsum_norm hnsum
  simp only [Real.norm_eq_abs] at hnorm hle
  rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
  exact hnorm.trans (Summable.tsum_le_tsum hle
    (by simpa only [Real.norm_eq_abs] using hnsum) hgeom.summable)

/-- Quadratic geometric bound `|Real.polylog b (σ * ξ)| ≤ ξ / (1 - ξ) ^ 2` for `-1 ≤ b`,
`0 < ξ < 1`, and `σ ∈ {1, -1}`. -/
theorem abs_polylog_le_div_one_sub_sq {b ξ : ℝ} (hb : -1 ≤ b)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |Real.polylog b (σ * ξ)| ≤ ξ / (1 - ξ) ^ 2 := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hwx : |σ * ξ| < 1 := by rwa [abs_mul, hσ_abs, one_mul, abs_of_pos hξ0]
  have hsum := Real.hasSum_polylog b hwx
  have hneg1 := hasSum_polylog_neg_one_mul (by rwa [abs_of_pos hξ0] : |ξ| < 1)
  have hle : ∀ n : ℕ, ‖(σ * ξ) ^ (n + 1) / (n + 1 : ℝ) ^ b‖ ≤ (n + 1 : ℝ) * ξ ^ (n + 1) :=
    fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hrpow : ((n + 1 : ℝ) ^ b)⁻¹ ≤ (n + 1 : ℝ) := by
        rw [← Real.rpow_neg hn_pos.le]
        exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, hσ_abs, one_mul, abs_of_pos hξ0,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos b), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hrpow (pow_nonneg hξ0.le _)
  have hnsum : Summable fun n : ℕ ↦ ‖(σ * ξ) ^ (n + 1) / (n + 1 : ℝ) ^ b‖ :=
    hneg1.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm := norm_tsum_le_tsum_norm hnsum
  simp only [Real.norm_eq_abs] at hnorm hle
  rw [← hsum.tsum_eq, ← hneg1.tsum_eq]
  exact hnorm.trans (Summable.tsum_le_tsum hle
    (by simpa only [Real.norm_eq_abs] using hnsum) hneg1.summable)

/-- Uniform zeta bound `|Real.polylog b w| ≤ ∑' n : ℕ, ((n + 1 : ℝ) ^ b)⁻¹` for `1 < b` and
`|w| ≤ 1`. -/
theorem abs_polylog_le_zeta_sum {b w : ℝ} (hb : 1 < b) (hw : |w| ≤ 1) :
    |Real.polylog b w| ≤ ∑' n : ℕ, ((n + 1 : ℝ) ^ b)⁻¹ := by
  have hle : ∀ n : ℕ, ‖w ^ (n + 1) / (n + 1 : ℝ) ^ b‖ ≤ ((n + 1 : ℝ) ^ b)⁻¹ := fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) b), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg w) hw)
  have hnsum : Summable fun n : ℕ ↦ ‖w ^ (n + 1) / (n + 1 : ℝ) ^ b‖ :=
    (summable_inv_succ_rpow hb).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm := norm_tsum_le_tsum_norm hnsum
  simp only [Real.norm_eq_abs] at hnorm hle
  rw [Real.polylog_def]
  exact hnorm.trans (Summable.tsum_le_tsum hle
    (by simpa only [Real.norm_eq_abs] using hnsum) (summable_inv_succ_rpow hb))

end PolylogCalculusAndBounds

end Papers.arxiv_2402_14267
