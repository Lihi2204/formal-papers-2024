module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_13060.Section2LampertiGirsanov
public import Papers.arxiv_2412_13060.Section5ThresholdSDE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 5 (Part II): Quadratic LIF Rejection Rates, Boundedness, and Novikov Bounds

This module formalizes the rejection rates `qlifGamma1` and `qlifGamma2`, uniform boundedness on
`[b, ∞)`, exact quadratic-drift integral expansion, repaired Novikov bounds, and compiling
counterexamples in Section 5 of Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».qlifGamma1`, `qlifGamma1_eq_gamma1`, `qlifGamma2`,
  `hasDerivAt_qlifDrift`, `qlifGamma2_eq`, `qlifGamma2_eq_gamma2`, `qlifGamma2_printed_ne`,
  `exists_bound_abs_qlifGamma2_on_Ici`: quadratic LIF rejection rates and boundedness.
* `Papers.«arxiv-2412.13060».integral_qlifDrift_sq_eq`, `integral_qlifDrift_sq_le`,
  `integrable_qlifNovikov_of_exp_tau`, `qlifNovikov_printed_bound_false`: exact Novikov integral
  expansion, repaired exponential-moment bound, and Figure 4 counterexample.

## Source correspondence

* `arXiv:2412.13060v1`, Section 5, eqs. (15)–(16) and Novikov bounds (lines 704–734).

## Formalization notes

1. Section 5, eq. (16) (line 710): the factor `exp (-σ * x)` is placed inside the parentheses
   multiplying only `V_r / (τ * σ)` instead of `I / σ + V_r / (τ * σ)` (`qlifGamma2_printed_ne`,
   repaired in `qlifGamma2_eq`).
2. Section 5, Novikov expansion and bound (lines 723, 733): the cross-term factor
   `σ / 2 - I / σ - V_r / (τ * σ)` is omitted and signs are unguarded, causing the printed upper
   bound to fail at the paper's Figure 4 parameters (`qlifNovikov_printed_bound_false`, repaired
   in `integral_qlifDrift_sq_eq`, `integral_qlifDrift_sq_le`, and
   `integrable_qlifNovikov_of_exp_tau`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Functions `γ₁`, `γ₂`, Boundedness, and Quadratic-Drift Integral Bounds -/

section QuadraticLIFGammaAndNovikov

/-- Function `γ₁(t) = -α(β(t)) * β'(t)` associated with the Lamperti-transformed quadratic LIF SDE
and moving threshold `β`. -/
def qlifGamma1 (σ τ Vr I : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(qlifDrift σ τ Vr I (β t) * deriv β t)

/-- Definitional unfolding of `qlifGamma1`. -/
theorem qlifGamma1_def (σ τ Vr I : ℝ) (β : ℝ → ℝ) :
    qlifGamma1 σ τ Vr I β = fun t ↦ -(qlifDrift σ τ Vr I (β t) * deriv β t) := rfl

/-- Pointwise evaluation of `qlifGamma1`. -/
@[simp, grind =]
theorem qlifGamma1_apply (σ τ Vr I : ℝ) (β : ℝ → ℝ) (t : ℝ) :
    qlifGamma1 σ τ Vr I β t = -(qlifDrift σ τ Vr I (β t) * deriv β t) := rfl

/-- Cross-module identification of `qlifGamma1` with `gamma1 (qlifDrift σ τ Vr I)`. -/
theorem qlifGamma1_eq_gamma1 (σ τ Vr I : ℝ) (β : ℝ → ℝ) :
    qlifGamma1 σ τ Vr I β = gamma1 (qlifDrift σ τ Vr I) β := rfl

/-- Corrected function `γ₂(x) = (α'(x) + α(x)^2) / 2` for the Lamperti-transformed quadratic LIF
SDE: `((σ/2 - I/σ - V_r/(τ σ))^2 + (1/(τ^2 σ^2)) exp(-2 σ x) -
(2/(τ σ))(I/σ + V_r/(τ σ)) exp(-σ x)) / 2`. -/
def qlifGamma2 (σ τ Vr I x : ℝ) : ℝ :=
  ((σ / 2 - I / σ - Vr / (τ * σ)) ^ 2 +
    (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * x) -
    (2 / (τ * σ)) * (I / σ + Vr / (τ * σ)) * Real.exp (-σ * x)) / 2

/-- Definitional unfolding of `qlifGamma2`. -/
theorem qlifGamma2_def (σ τ Vr I : ℝ) :
    qlifGamma2 σ τ Vr I = fun x ↦
      ((σ / 2 - I / σ - Vr / (τ * σ)) ^ 2 +
        (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * x) -
        (2 / (τ * σ)) * (I / σ + Vr / (τ * σ)) * Real.exp (-σ * x)) / 2 := rfl

/-- Pointwise evaluation of `qlifGamma2`. -/
@[simp, grind =]
theorem qlifGamma2_apply (σ τ Vr I x : ℝ) :
    qlifGamma2 σ τ Vr I x =
      ((σ / 2 - I / σ - Vr / (τ * σ)) ^ 2 +
        (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * x) -
        (2 / (τ * σ)) * (I / σ + Vr / (τ * σ)) * Real.exp (-σ * x)) / 2 := rfl

/-- Derivative of `qlifDrift σ τ Vr I` at `x`: `-(1 / τ) * exp (-σ * x)` when `σ ≠ 0`. -/
theorem hasDerivAt_qlifDrift {σ τ Vr I : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (qlifDrift σ τ Vr I) (-(1 / τ) * Real.exp (-σ * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -σ * y) (-σ) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-σ)
  have hexp := (hlin.exp.const_mul (1 / (τ * σ))).const_add (σ / 2 - I / σ - Vr / (τ * σ))
  refine hexp.congr_deriv ?_
  field_simp [hσ]

/-- **Repaired identity for `γ₂`**: for `σ ≠ 0` and `τ ≠ 0`,
`(deriv (qlifDrift σ τ Vr I) x + (qlifDrift σ τ Vr I x) ^ 2) / 2 = qlifGamma2 σ τ Vr I x`. -/
theorem qlifGamma2_eq {σ τ Vr I : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) (x : ℝ) :
    (deriv (qlifDrift σ τ Vr I) x + (qlifDrift σ τ Vr I x) ^ 2) / 2 =
      qlifGamma2 σ τ Vr I x := by
  rw [(hasDerivAt_qlifDrift hσ x).deriv, qlifDrift_apply, qlifGamma2_apply]
  have hexp2 : Real.exp (-2 * σ * x) = Real.exp (-σ * x) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [hexp2]
  field_simp [hσ, hτ]
  ring

/-- Cross-module identification of `qlifGamma2` with `gamma2 (qlifDrift σ τ Vr I)` when `σ ≠ 0` and
`τ ≠ 0`. -/
theorem qlifGamma2_eq_gamma2 {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0) (Vr I x : ℝ) :
    qlifGamma2 σ τ Vr I x = gamma2 (qlifDrift σ τ Vr I) x := by
  rw [gamma2_apply, qlifGamma2_eq hσ hτ x]

/-- **Counterexample to the ungrouped exponential formula for `γ₂`**: placing `exp (-σ * x)` inside
the parentheses multiplying only `V_r / (τ * σ)` instead of `I / σ + V_r / (τ * σ)` disagrees with
`(deriv (qlifDrift σ τ Vr I) x + (qlifDrift σ τ Vr I x) ^ 2) / 2` at `σ = τ = V_r = I = x = 1`. -/
theorem qlifGamma2_printed_ne :
    let σ : ℝ := 1; let τ : ℝ := 1; let Vr : ℝ := 1; let I : ℝ := 1; let x : ℝ := 1
    (deriv (qlifDrift σ τ Vr I) x + (qlifDrift σ τ Vr I x) ^ 2) / 2 ≠
      ((σ / 2 - I / σ - Vr / (τ * σ)) ^ 2 +
        (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * x) -
        (2 / (τ * σ)) * (I / σ + (Vr / (τ * σ)) * Real.exp (-σ * x))) / 2 := by
  intro σ τ Vr I x
  rw [qlifGamma2_eq one_ne_zero one_ne_zero x, qlifGamma2_apply]
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  intro h
  dsimp only [σ, τ, Vr, I, x] at h
  norm_num at h
  linarith

/-- **Uniform boundedness of `γ₂` on `[b, ∞)`**: for `σ > 0`, `τ ≠ 0`, and any lower bound `b`,
`|qlifGamma2 σ τ Vr I x|` is uniformly bounded for all `x ≥ b`. -/
theorem exists_bound_abs_qlifGamma2_on_Ici {σ τ Vr I : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0) (b : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Ici b, |qlifGamma2 σ τ Vr I x| ≤ M := by
  let c : ℝ := σ / 2 - I / σ - Vr / (τ * σ)
  let d : ℝ := 2 / (τ * σ) * (I / σ + Vr / (τ * σ))
  have hpos_coeff : 0 < 1 / (τ ^ 2 * σ ^ 2) := one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hτ)
    (sq_pos_of_pos hσ))
  refine ⟨(c ^ 2 + (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * b) +
      |d| * Real.exp (-σ * b)) / 2, fun x hx ↦ ?_⟩
  rw [qlifGamma2_apply, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 : Real.exp (-σ * x) ≤ Real.exp (-σ * b) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx])
  have h2 : Real.exp (-2 * σ * x) ≤ Real.exp (-2 * σ * b) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx])
  have hnum : |c ^ 2 + 1 / (τ ^ 2 * σ ^ 2) * Real.exp (-2 * σ * x) - d * Real.exp (-σ * x)| ≤
      c ^ 2 + (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * b) + |d| * Real.exp (-σ * b) := by
    calc |c ^ 2 + 1 / (τ ^ 2 * σ ^ 2) * Real.exp (-2 * σ * x) - d * Real.exp (-σ * x)|
        ≤ |c ^ 2 + 1 / (τ ^ 2 * σ ^ 2) * Real.exp (-2 * σ * x)| + |d * Real.exp (-σ * x)| :=
          abs_sub _ _
      _ ≤ (|c ^ 2| + |1 / (τ ^ 2 * σ ^ 2) * Real.exp (-2 * σ * x)|) +
            |d * Real.exp (-σ * x)| := add_le_add_left (abs_add_le _ _) _
      _ = c ^ 2 + (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * x) +
            |d| * Real.exp (-σ * x) := by
          rw [abs_of_nonneg (sq_nonneg c), abs_mul, abs_mul, abs_of_pos hpos_coeff,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ c ^ 2 + (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * b) +
            |d| * Real.exp (-σ * b) := by
          gcongr
  exact div_le_div_of_nonneg_right hnum two_pos.le

/-- **Exact algebraic expansion of the quadratic LIF Novikov integral** (restoring the factor
`c = σ / 2 - I / σ - V_r / (τ * σ)` in the cross term): for continuous `X` on `[0, T]`,
`∫ s in 0..T, qlifDrift(X s)^2 = c^2 * T + (1 / (τ^2 * σ^2)) ∫ exp(-2 σ X s) +
(2 * c / (τ * σ)) ∫ exp(-σ X s)`. -/
theorem integral_qlifDrift_sq_eq {σ τ Vr I T : ℝ} {X : ℝ → ℝ} (hX : Continuous X) :
    let c : ℝ := σ / 2 - I / σ - Vr / (τ * σ)
    ∫ s in (0 : ℝ)..T, (qlifDrift σ τ Vr I (X s)) ^ 2 =
      c ^ 2 * T +
        (1 / (τ ^ 2 * σ ^ 2)) * (∫ s in (0 : ℝ)..T, Real.exp (-2 * σ * X s)) +
        (2 * c / (τ * σ)) * (∫ s in (0 : ℝ)..T, Real.exp (-σ * X s)) := by
  intro c
  have hcont1 : Continuous (fun s : ℝ ↦ Real.exp (-2 * σ * X s)) :=
    Real.continuous_exp.comp (continuous_const.mul hX)
  have hcont2 : Continuous (fun s : ℝ ↦ Real.exp (-σ * X s)) :=
    Real.continuous_exp.comp (continuous_const.mul hX)
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 T :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * X s))
      volume 0 T := (hcont1.const_mul _).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (2 * c / (τ * σ)) * Real.exp (-σ * X s))
      volume 0 T := (hcont2.const_mul _).intervalIntegrable 0 T
  have hpt : ∀ s : ℝ, (qlifDrift σ τ Vr I (X s)) ^ 2 =
      c ^ 2 + (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * X s) +
        (2 * c / (τ * σ)) * Real.exp (-σ * X s) := fun s ↦ by
    rw [qlifDrift_apply]
    have hexp2 : Real.exp (-2 * σ * X s) = Real.exp (-σ * X s) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]
    change (c + 1 / (τ * σ) * Real.exp (-σ * X s)) ^ 2 = _
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T (c ^ 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Sharp repaired pathwise Novikov bound** for the quadratic LIF drift on `[0, T]`:
if `0 < σ`, `τ ≠ 0`, `0 ≤ T`, `X` is continuous, and `b ≤ X s` on `[0, T]`, then
`∫ s in 0..T, qlifDrift(X s)^2 ≤ (|σ/2 - I/σ - V_r/(τ σ)| +
(1 / (|τ| * σ)) * exp (-σ * b))^2 * T`. -/
theorem integral_qlifDrift_sq_le {σ τ Vr I b T : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0) (hT : 0 ≤ T)
    {X : ℝ → ℝ} (hX : Continuous X) (hXb : ∀ s ∈ Icc 0 T, b ≤ X s) :
    ∫ s in (0 : ℝ)..T, (qlifDrift σ τ Vr I (X s)) ^ 2 ≤
      (|σ / 2 - I / σ - Vr / (τ * σ)| + (1 / (|τ| * σ)) * Real.exp (-σ * b)) ^ 2 * T := by
  let M : ℝ := |σ / 2 - I / σ - Vr / (τ * σ)| + (1 / (|τ| * σ)) * Real.exp (-σ * b)
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  have hcoeff_pos : 0 < 1 / (|τ| * σ) := one_div_pos.mpr (mul_pos hτ_pos hσ)
  have hcont_lhs : Continuous (fun s : ℝ ↦ (qlifDrift σ τ Vr I (X s)) ^ 2) :=
    ((continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul hX)))).pow 2)
  have hle : ∀ s ∈ Icc 0 T, (qlifDrift σ τ Vr I (X s)) ^ 2 ≤ M ^ 2 := fun s hs ↦ by
    have habs : |qlifDrift σ τ Vr I (X s)| ≤ M := by
      rw [qlifDrift_apply]
      have hexp : Real.exp (-σ * X s) ≤ Real.exp (-σ * b) :=
        Real.exp_le_exp.mpr (by nlinarith [hXb s hs])
      calc |σ / 2 - I / σ - Vr / (τ * σ) + 1 / (τ * σ) * Real.exp (-σ * X s)|
          ≤ |σ / 2 - I / σ - Vr / (τ * σ)| + |1 / (τ * σ) * Real.exp (-σ * X s)| :=
            abs_add_le _ _
        _ = |σ / 2 - I / σ - Vr / (τ * σ)| + (1 / (|τ| * σ)) * Real.exp (-σ * X s) := by
            rw [abs_mul, one_div, abs_inv, abs_mul, abs_of_pos hσ, ← one_div,
              abs_of_pos (Real.exp_pos _)]
        _ ≤ |σ / 2 - I / σ - Vr / (τ * σ)| + (1 / (|τ| * σ)) * Real.exp (-σ * b) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hexp hcoeff_pos.le) _
    rw [← sq_abs (qlifDrift σ τ Vr I (X s))]
    exact sq_le_sq' (by linarith [abs_nonneg (qlifDrift σ τ Vr I (X s))]) habs
  calc ∫ s in (0 : ℝ)..T, (qlifDrift σ τ Vr I (X s)) ^ 2
      ≤ ∫ _ in (0 : ℝ)..T, M ^ 2 :=
        intervalIntegral.integral_mono_on hT (hcont_lhs.intervalIntegrable 0 T)
          intervalIntegrable_const hle
    _ = M ^ 2 * T := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- **Repaired Novikov integrability for the quadratic LIF drift**: when `X` has measurable
marginals and continuous sample paths staying above `b` on `[0, τ_stop ω]` and `exp ((M ^ 2 / 2) *
τ_stop)` is `P`-integrable (`M = |c| + exp (-σ b) / (|τ| σ)`), the QLIF Novikov exponential is
`P`-integrable. -/
theorem integrable_qlifNovikov_of_exp_tau {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ_stop : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {σ τ Vr I b : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0)
    (hτ_meas : Measurable τ_stop) (hτ_nn : ∀ᵐ ω ∂P, 0 ≤ τ_stop ω)
    (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ ω, Continuous (X · ω))
    (hXb : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) (τ_stop ω), b ≤ X s.toNNReal ω)
    (hExp : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      (|σ / 2 - I / σ - Vr / (τ * σ)| + (1 / (|τ| * σ)) * Real.exp (-σ * b)) ^ 2 *
        τ_stop ω)) P) :
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s in (0 : ℝ)..(τ_stop ω), (qlifDrift σ τ Vr I (X s.toNNReal ω)) ^ 2)) P := by
  have hjoint : Measurable (fun p : ℝ × Ω ↦ (qlifDrift σ τ Vr I (X p.1.toNNReal p.2)) ^ 2) := by
    have hcont : Continuous (qlifDrift σ τ Vr I) := by
      rw [qlifDrift_def]
      exact continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    exact (hcont.measurable.comp
      ((measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas).comp
        (continuous_real_toNNReal.measurable.prodMap measurable_id))).pow_const 2
  have hset : MeasurableSet {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ_stop p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd))
  have hint_meas : Measurable (fun ω ↦ ∫ s : ℝ,
      {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ_stop p.2}.indicator
        (fun p ↦ (qlifDrift σ τ Vr I (X p.1.toNNReal p.2)) ^ 2) (s, ω)) :=
    (hjoint.indicator hset).stronglyMeasurable.integral_prod_left'.measurable
  have hint_eq (ω : Ω) (hω : 0 ≤ τ_stop ω) :
      ∫ s in (0 : ℝ)..(τ_stop ω), (qlifDrift σ τ Vr I (X s.toNNReal ω)) ^ 2 =
        ∫ s : ℝ, {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ_stop p.2}.indicator
          (fun p ↦ (qlifDrift σ τ Vr I (X p.1.toNNReal p.2)) ^ 2) (s, ω) := by
    rw [intervalIntegral.integral_of_le hω, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
    by_cases hs : s ∈ Ioc 0 (τ_stop ω)
    · rw [indicator_of_mem hs, indicator_of_mem (show (s, ω) ∈ _ from hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (show (s, ω) ∉ _ from hs)]
  have haes : AEStronglyMeasurable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s in (0 : ℝ)..(τ_stop ω), (qlifDrift σ τ Vr I (X s.toNNReal ω)) ^ 2)) P :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul hint_meas)).aestronglyMeasurable.congr
      (hτ_nn.mono fun ω hω ↦
        congrArg (fun v ↦ Real.exp ((1 / 2 : ℝ) * v)) (hint_eq ω hω).symm)
  refine hExp.mono' haes ?_
  filter_upwards [hτ_nn, hXb] with ω hω_nn hω_b
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hbd := integral_qlifDrift_sq_le (σ := σ) (τ := τ) (Vr := Vr) (I := I) (b := b)
    hσ hτ hω_nn ((hX_cont ω).comp continuous_real_toNNReal) hω_b
  dsimp only [Function.comp_def] at hbd
  linarith

/-- **Counterexample to the unscaled-cross-term quadratic drift bound**: at `τ = -1`, `V_r = 1`,
`σ = 1`, `I = 20`, `b = 0`, `X ≡ 0`, and `T = 1`, the integral `∫ s in 0..T, qlifDrift(X s)^2`
equals `380.25`, strictly exceeding the expression `(σ/2 - I/σ - V_r/(τ σ))^2 T +
(1/(τ^2 σ^2)) exp(-2 σ b) T + (2/(τ σ)) exp(-σ b) T = 341.25` that omits the factor
`σ/2 - I/σ - V_r/(τ σ)` on the cross term. -/
theorem qlifNovikov_printed_bound_false :
    let σ : ℝ := 1; let τ : ℝ := -1; let Vr : ℝ := 1; let I : ℝ := 20
    let b : ℝ := 0; let T : ℝ := 1
    ((σ / 2 - I / σ - Vr / (τ * σ)) ^ 2 * T +
      (1 / (τ ^ 2 * σ ^ 2)) * Real.exp (-2 * σ * b) * T +
      (2 / (τ * σ)) * Real.exp (-σ * b) * T) <
      ∫ s in (0 : ℝ)..T, (qlifDrift σ τ Vr I ((fun _ ↦ (0 : ℝ)) s)) ^ 2 := by
  intro σ τ Vr I b T
  have hint : ∫ s in (0 : ℝ)..T, (qlifDrift σ τ Vr I ((fun _ ↦ (0 : ℝ)) s)) ^ 2 =
      (qlifDrift σ τ Vr I 0) ^ 2 * T := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  rw [hint, qlifDrift_apply]
  dsimp only [σ, τ, Vr, I, b, T]
  norm_num

end QuadraticLIFGammaAndNovikov

end Papers.arxiv_2412_13060

end
