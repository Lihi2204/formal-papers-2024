module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_05841.UpperBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Perturbation Model and Normalization Concentration (`arXiv:2401.05841`, Section 3.1)

This module defines the Gaussian smoothed-analysis model and proves the Gaussian norm tail and
normalization concentration bounds for Frederik Brüning, Anne Driemel, Alperen Ergür, and Heiko
Röglin, *On the number of iterations of the DBA algorithm* (`main.tex:293-315`).

## Main definitions

* `InUnitCube`: adversary input sequences lie in `[0, 1]^d`.
* `noiseMeasure`, `perturbedInstance`, `perturbedLaw`: the Gaussian perturbation model
  (`main.tex:296`).

## Main results

* `gaussian_vector_norm_tail`: standard Gaussian vector norm tail bound
  `ℙ(‖Y‖ ≥ u σ √d) ≤ exp(1 - u² / 2)` (`main.tex:314`).
* `normalization_tail_bound` (**Lemma `normalization_2`**, `main.tex:309-315`): holds for all
  `t ≥ 0` whenever `(2 ≤ d ∧ 2 ≤ n * m) ∨ (1 ≤ d ∧ 3 ≤ n * m)`.
* `normalization_2_counterexample_nm_one`, `normalization_2_counterexample_d1_nm2`: explicit
  counterexamples for the two boundary regimes `n * m = 1` and `(d = 1, n * m = 2)`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti.Probability

/-! ### Part 1: Gaussian Perturbation Model (`main.tex:296`) -/

/-- Adversary input condition: every coordinate of every point in `X'` lies in `[0, 1]`. -/
@[expose]
def InUnitCube {d n m : ℕ} (X' : PointSeqInstance d n m) : Prop :=
  ∀ (i : Fin n) (j : Fin m) (r : Fin d), X' i j r ∈ Set.Icc (0 : ℝ) 1

/-- Independent `𝓝(0, σ²)` noise measure on coordinate vectors `Fin n × Fin m × Fin d → ℝ`. -/
@[expose]
noncomputable def noiseMeasure (d n m : ℕ) (σ : ℝ) :
    Measure (Fin n × Fin m × Fin d → ℝ) :=
  Measure.pi fun _ : Fin n × Fin m × Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))

/-- Perturbed point-sequence instance `X' + Y` obtained by adding Gaussian noise `z` to `X'`. -/
@[expose]
noncomputable def perturbedInstance {d n m : ℕ} (X' : PointSeqInstance d n m)
    (z : Fin n × Fin m × Fin d → ℝ) : PointSeqInstance d n m :=
  fun i j ↦ X' i j + (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (i, j, r))

/-- Law of `m`-length point sequences with `𝓝(0, σ)` Gaussian perturbation around `X'`
(`main.tex:296`). -/
@[expose]
noncomputable def perturbedLaw {d n m : ℕ} (X' : PointSeqInstance d n m) (σ : ℝ) :
    Measure (PointSeqInstance d n m) :=
  (noiseMeasure d n m σ).map (perturbedInstance X')

/-- `perturbedInstance X'` is continuous (hence measurable). -/
theorem continuous_perturbedInstance {d n m : ℕ} (X' : PointSeqInstance d n m) :
    Continuous (perturbedInstance X') := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_const.add ?_
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun r ↦ continuous_apply (i, j, r))

/-- `perturbedInstance X'` is measurable. -/
theorem measurable_perturbedInstance {d n m : ℕ} (X' : PointSeqInstance d n m) :
    Measurable (perturbedInstance X') :=
  (continuous_perturbedInstance X').measurable

/-- `noiseMeasure d n m σ` is a probability measure. -/
theorem isProbabilityMeasure_noiseMeasure (d n m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseMeasure d n m σ) := by
  unfold noiseMeasure
  infer_instance

/-- `perturbedLaw X' σ` evaluates measurable sets by pulling back through `perturbedInstance X'`. -/
theorem perturbedLaw_apply {d n m : ℕ} (X' : PointSeqInstance d n m) (σ : ℝ)
    {s : Set (PointSeqInstance d n m)} (hs : MeasurableSet s) :
    perturbedLaw X' σ s = noiseMeasure d n m σ (perturbedInstance X' ⁻¹' s) := by
  rw [perturbedLaw, Measure.map_apply (measurable_perturbedInstance X') hs]

/-- `perturbedLaw X' σ` is a probability measure. -/
theorem isProbabilityMeasure_perturbedLaw {d n m : ℕ} (X' : PointSeqInstance d n m) (σ : ℝ) :
    IsProbabilityMeasure (perturbedLaw X' σ) := by
  have := isProbabilityMeasure_noiseMeasure d n m σ
  exact ⟨by
    rw [perturbedLaw, Measure.map_apply (measurable_perturbedInstance X') MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Every point of an instance in `[0, 1]^d` has Euclidean norm at most `√d`. -/
theorem norm_le_sqrt_of_inUnitCube {d n m : ℕ} {X' : PointSeqInstance d n m}
    (hX' : InUnitCube X') (i : Fin n) (j : Fin m) :
    ‖X' i j‖ ≤ √(d : ℝ) := by
  have hsq : ‖X' i j‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin d, ‖X' i j r‖ ^ 2
        ≤ ∑ _r : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          obtain ⟨h0, h1⟩ := hX' i j r
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          nlinarith
      _ = (d : ℝ) := by simp
  calc ‖X' i j‖ = √(‖X' i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(d : ℝ) := Real.sqrt_le_sqrt hsq

/-! ### Part 2: Gaussian Vector Tail, Stirling Half-Integer Bound, and Lemma `normalization_2` -/

private theorem log_one_add_le_sub_sq_div_three {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 3 := by
  let g : ℝ → ℝ := fun x ↦ x - x ^ 2 / 3 - Real.log (1 + x)
  have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (1 - 2 * x / 3 - (1 + x)⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 3) (1 - 2 * x / 3) x := by
      have ha := hasDerivAt_id x
      have hb := ((hasDerivAt_pow 2 x).div_const (3 : ℝ))
      simpa [show (2 : ℝ) * x ^ (2 - 1) / 3 = 2 * x / 3 by ring] using ha.fun_sub hb
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      have hpos : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log hpos
    exact h1.fun_sub h2
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
      rw [(hdiff x hx').deriv]
      have hpos : (0 : ℝ) < 1 + x := by linarith [hx'.1]
      have hnum : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx'.1 (by linarith [hx'.2])
      have heq : 1 - 2 * x / 3 - (1 + x)⁻¹ = x * (1 - 2 * x) / (3 * (1 + x)) := by
        field_simp; ring
      rw [heq]
      exact div_nonneg hnum (by positivity)
  have h0 : g 0 = 0 := by simp [g]
  have hge : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [h0] at hge
  dsimp only [g] at hge
  linarith

private theorem log_stirlingSeq_sub_double_le {q : ℕ} (hq : 1 ≤ q) :
    Real.log (Stirling.stirlingSeq q) - Real.log (Stirling.stirlingSeq (2 * q)) ≤
      1 / (24 * (q : ℝ)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) ≤
        1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
    intro k hk
    have h1 := Stirling.log_stirlingSeq_sdiff_le k
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have heq : (1 : ℝ) / (12 * (k : ℝ) * ((k : ℝ) + 1)) =
        1 / (12 * (k : ℝ)) - 1 / (12 * ((k : ℝ) + 1)) := by
      field_simp; ring
    linarith
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq q) - Real.log (Stirling.stirlingSeq (q + m)) ≤
        1 / (12 * (q : ℝ)) - 1 / (12 * ((q + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep (q + m) (by omega)
      have hcast : ((q + m + 1 : ℕ) : ℝ) = ((q + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [show q + (m + 1) = q + m + 1 by omega, hcast]
      linarith
  have hq2 := htele q
  rw [show q + q = 2 * q by omega] at hq2
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have heq : 1 / (12 * (q : ℝ)) - 1 / (12 * ((2 * q : ℕ) : ℝ)) = 1 / (24 * (q : ℝ)) := by
    push_cast; field_simp; ring
  linarith

/-- Half-integer Stirling lower bound: `√(2π / (d / 2)) * (d / (2 e))^(d / 2) ≤ Γ(d / 2)` for
all `d ≥ 3`. -/
private theorem stirling_half_nat_le_Gamma {d : ℕ} (hd : 3 ≤ d) :
    √(2 * Real.pi / ((d : ℝ) / 2)) * (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2) ≤
      Real.Gamma ((d : ℝ) / 2) := by
  rcases Nat.even_or_odd d with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- Even case `d = 2 * q` (`q ≥ 2`): direct from `Stirling.le_factorial_stirling`.
    have hq2 : 2 ≤ q := by omega
    have hdR : ((d : ℝ) / 2) = (q : ℝ) := by subst hq; push_cast; ring
    rw [hdR, Real.rpow_natCast]
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hG : Real.Gamma (q : ℝ) = ((q - 1).factorial : ℝ) := by
      have h1 : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [h1, Real.Gamma_nat_eq_factorial]
    have hfac : ((q.factorial : ℕ) : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
      have : q.factorial = q * (q - 1).factorial := by
        cases q with
        | zero => omega
        | succ r => simp [Nat.factorial_succ]
      exact_mod_cast this
    have hst := Stirling.le_factorial_stirling q
    rw [hG]
    have hmul : (q : ℝ) * (√(2 * Real.pi / (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q) ≤
        (q : ℝ) * ((q - 1).factorial : ℝ) := by
      rw [← hfac]
      have hsq : (q : ℝ) * √(2 * Real.pi / (q : ℝ)) = √(2 * Real.pi * (q : ℝ)) := by
        calc (q : ℝ) * √(2 * Real.pi / (q : ℝ))
            = √((q : ℝ) ^ 2) * √(2 * Real.pi / (q : ℝ)) := by rw [Real.sqrt_sq hqpos.le]
          _ = √((q : ℝ) ^ 2 * (2 * Real.pi / (q : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = √(2 * Real.pi * (q : ℝ)) := by congr 1; field_simp
      calc (q : ℝ) * (√(2 * Real.pi / (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q)
          = ((q : ℝ) * √(2 * Real.pi / (q : ℝ))) * ((q : ℝ) / Real.exp 1) ^ q := by ring
        _ = √(2 * Real.pi * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q := by rw [hsq]
        _ ≤ (q.factorial : ℝ) := hst
    exact le_of_mul_le_mul_left hmul hqpos
  · -- Odd case `d = 2 * q + 1` (`q ≥ 1`): Legendre duplication + `log_stirlingSeq_sdiff_le`.
    have hq1 : 1 ≤ q := by omega
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hdR : ((d : ℝ) / 2) = (q : ℝ) + 1 / 2 := by subst hq; push_cast; ring
    rw [hdR, Real.Gamma_nat_add_half_eq_factorial q]
    have hG_pos : 0 < ((2 * q).factorial : ℝ) * √Real.pi / (4 ^ q * (q.factorial : ℝ)) := by
      positivity
    have hLHS_pos : 0 < √(2 * Real.pi / ((q : ℝ) + 1 / 2)) *
        (((q : ℝ) + 1 / 2) / Real.exp 1) ^ ((q : ℝ) + 1 / 2) := by positivity
    rw [← Real.log_le_log_iff hLHS_pos hG_pos]
    -- Express `log ((2q)! √π / (4^q q!))` in terms of `stirlingSeq (2q)` and `stirlingSeq q`!
    have hst_2q := Stirling.log_stirlingSeq_formula (2 * q)
    have hst_q := Stirling.log_stirlingSeq_formula q
    have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    have h2q_fac_pos : (0 : ℝ) < ((2 * q).factorial : ℝ) := by positivity
    have hq_fac_pos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
    have hlog_rhs :
        Real.log (((2 * q).factorial : ℝ) * √Real.pi / (4 ^ q * (q.factorial : ℝ))) =
        Real.log (Stirling.stirlingSeq (2 * q)) - Real.log (Stirling.stirlingSeq q) +
          (1 / 2) * Real.log (2 * Real.pi) + (q : ℝ) * Real.log ((q : ℝ) / Real.exp 1) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul h2q_fac_pos.ne' (by positivity),
        Real.log_mul (by positivity) hq_fac_pos.ne', Real.log_sqrt Real.pi_pos.le, Real.log_pow]
      have h2qf : Real.log ((2 * q).factorial : ℝ) =
          Real.log (Stirling.stirlingSeq (2 * q)) + 1 / 2 * Real.log (2 * (2 * (q : ℝ))) +
            (2 * (q : ℝ)) * Real.log ((2 * (q : ℝ)) / Real.exp 1) := by
        push_cast at hst_2q; linarith
      have hqf : Real.log (q.factorial : ℝ) =
          Real.log (Stirling.stirlingSeq q) + 1 / 2 * Real.log (2 * (q : ℝ)) +
            (q : ℝ) * Real.log ((q : ℝ) / Real.exp 1) := by linarith
      rw [h2qf, hqf]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
        Real.log_mul (by norm_num) Real.pi_pos.ne'
      have hlog22q : Real.log (2 * (2 * (q : ℝ))) = Real.log 2 + Real.log (2 * (q : ℝ)) :=
        Real.log_mul (by norm_num) h2q_pos.ne'
      have hlog2qe : Real.log (2 * (q : ℝ) / Real.exp 1) =
          Real.log 2 + Real.log ((q : ℝ) / Real.exp 1) := by
        rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      rw [hlog4, hlog2pi, hlog22q, hlog2qe]; ring
    have hlog_lhs :
        Real.log (√(2 * Real.pi / ((q : ℝ) + 1 / 2)) *
          (((q : ℝ) + 1 / 2) / Real.exp 1) ^ ((q : ℝ) + 1 / 2)) =
        (1 / 2) * Real.log (2 * Real.pi) + (q : ℝ) * Real.log ((q : ℝ) / Real.exp 1) +
          (q : ℝ) * Real.log (1 + 1 / (2 * (q : ℝ))) - 1 / 2 := by
      have hqp : (0 : ℝ) < (q : ℝ) + 1 / 2 := by positivity
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_div (by positivity) hqp.ne', Real.log_rpow (by positivity),
        Real.log_div hqp.ne' (Real.exp_pos 1).ne', Real.log_exp]
      have hsplit : Real.log ((q : ℝ) + 1 / 2) =
          Real.log (q : ℝ) + Real.log (1 + 1 / (2 * (q : ℝ))) := by
        rw [← Real.log_mul hqpos.ne' (by positivity)]
        congr 1; field_simp
      have hqe : Real.log ((q : ℝ) / Real.exp 1) = Real.log (q : ℝ) - 1 := by
        rw [Real.log_div hqpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      rw [hsplit, hqe]; ring
    rw [hlog_lhs, hlog_rhs]
    have hsdiff := log_stirlingSeq_sub_double_le hq1
    have hu0 : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) := by positivity
    have hu1 : 1 / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      linarith
    have hlog_u := log_one_add_le_sub_sq_div_three hu0 hu1
    have hq_log_u : (q : ℝ) * Real.log (1 + 1 / (2 * (q : ℝ))) ≤ 1 / 2 - 1 / (12 * (q : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_u hqpos.le
      have heq : (q : ℝ) * (1 / (2 * (q : ℝ)) - (1 / (2 * (q : ℝ))) ^ 2 / 3) =
          1 / 2 - 1 / (12 * (q : ℝ)) := by field_simp; ring
      linarith
    have h12_24 : 1 / (24 * (q : ℝ)) ≤ 1 / (12 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

/-- Standard 1-dimensional Mill's ratio: for `u > 0`,
`(gaussianReal 0 1).real (Ici u) ≤ (√(2 * π))⁻¹ / u * exp (-u² / 2)`. -/
private theorem gaussianReal_zero_one_tail_le {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1).real (Ici u) ≤ (√(2 * Real.pi))⁻¹ / u * Real.exp (-u ^ 2 / 2) := by
  -- Rewrite directly via `TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf`!
  have heq : (gaussianReal 0 1).real (Ici u) = ∫ x in Ioi u, gaussianPDFReal 0 1 x := by
    rw [measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero u,
      ← integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero u]
  rw [heq]
  -- Compare `gaussianPDFReal 0 1 x` with the derivative of `-(√(2π))⁻¹ / u * exp (-x² / 2)`!
  let c : ℝ := (√(2 * Real.pi))⁻¹
  let F : ℝ → ℝ := fun x ↦ -(c / u) * Real.exp (-x ^ 2 / 2)
  let F' : ℝ → ℝ := fun x ↦ (c / u) * x * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici u, HasDerivAt F (F' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1; ring
    have h2 := h1.exp
    convert (h2.const_mul (-(c / u))) using 1
    dsimp only [F']; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have hneg : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = fun x ↦ Real.exp (-(x ^ 2 / 2)) := by
        funext x; ring_nf
      rw [hneg]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    simpa [F] using hexp.const_mul (-(c / u))
  have hF'_nn : ∀ x ∈ Ioi u, 0 ≤ F' x := fun x hx ↦ by
    dsimp only [F', c]
    have : 0 < x := hu.trans hx
    positivity
  have hF'_int : IntegrableOn F' (Ioi u) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hF'_nn hF_tendsto
  have hF'_eq : ∫ x in Ioi u, F' x = 0 - F u :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_tendsto
  have hpdf_int : IntegrableOn (gaussianPDFReal 0 1) (Ioi u) := by
    exact (integrable_gaussianPDFReal 0 1).integrableOn
  have hle : ∫ x in Ioi u, gaussianPDFReal 0 1 x ≤ ∫ x in Ioi u, F' x := by
    refine setIntegral_mono_on hpdf_int hF'_int measurableSet_Ioi fun x hx ↦ ?_
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    dsimp only [F', c]
    have hxu : 1 ≤ x / u := (one_le_div hu).mpr hx.le
    have hmul : (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤
        ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * (x / u) :=
      le_mul_of_one_le_right (by positivity) hxu
    have hrhs : (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (x / u) =
        (√(2 * Real.pi))⁻¹ / u * x * Real.exp (-x ^ 2 / 2) := by ring
    linarith
  rw [hF'_eq] at hle
  simpa [F, c] using hle

/-- Exact 1-step IBP upper bound for the chi-squared tail `χ²_d` (`d ≥ 3`) at
`A = d * x > d - 2`. -/
private theorem chiSquared_tail_le_of_ge_three {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 1 < x) :
    (chiSquaredMeasure (d : ℝ)).real (Ici ((d : ℝ) * x)) ≤
      (√(d : ℝ) / (√Real.pi * ((d : ℝ) * x - (d : ℝ) + 2))) *
        (x * Real.exp (1 - x)) ^ ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set A : ℝ := (d : ℝ) * x
  have hA_pos : 0 < A := mul_pos hd_pos (by linarith)
  have hden_pos : 0 < A - (d : ℝ) + 2 := by dsimp only [A]; nlinarith
  -- Step 1: Identify `(chiSquaredMeasure d).real (Ici A)` with `∫ y in Ioi A, chiSquaredPDFReal d
  -- y`.
  have heq_Ioi : (chiSquaredMeasure (d : ℝ)).real (Ici A) =
      (chiSquaredMeasure (d : ℝ)).real (Ioi A) := by
    have hsing : chiSquaredMeasure (d : ℝ) {A} = 0 := chiSquaredMeasure_singleton hd_pos A
    have h1 : Ici A = {A} ∪ Ioi A := by ext y; simp [le_iff_lt_or_eq, eq_comm, or_comm]
    simp only [Measure.real, h1]
    congr 1
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hsing]))
      (measure_mono Set.subset_union_right)
  have hpdf_int : IntegrableOn (chiSquaredPDFReal (d : ℝ)) (Ioi A) := by
    have hprob := isProbabilityMeasure_chiSquaredMeasure hd_pos.le
    have hlt : ∫⁻ y in Ioi A, ENNReal.ofReal (chiSquaredPDFReal (d : ℝ) y) < ⊤ := by
      have hwd := chiSquaredMeasure_eq_withDensity hd_pos
      have hmeas : (chiSquaredMeasure (d : ℝ)) (Ioi A) =
          ∫⁻ y in Ioi A, ENNReal.ofReal (chiSquaredPDFReal (d : ℝ) y) := by
        rw [hwd, withDensity_apply _ measurableSet_Ioi]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        exact chiSquaredPDF_eq_ofReal (d : ℝ) y
      rw [← hmeas]
      exact measure_lt_top _ _
    exact ⟨(measurable_chiSquaredPDFReal (d : ℝ)).aestronglyMeasurable, by
      refine lt_of_le_of_lt ?_ hlt
      refine setLIntegral_mono_ae
        ((measurable_chiSquaredPDFReal (d : ℝ)).ennreal_ofReal).aemeasurable
        (Eventually.of_forall fun y _ ↦ ?_)
      rw [Real.eNorm_eq_ofReal (chiSquaredPDFReal_nonneg hd_pos.le y)]⟩
  have hmeas_eq_int : (chiSquaredMeasure (d : ℝ)).real (Ioi A) =
      ∫ y in Ioi A, chiSquaredPDFReal (d : ℝ) y := by
    have hwd := chiSquaredMeasure_eq_withDensity hd_pos
    rw [Measure.real, hwd, withDensity_apply _ measurableSet_Ioi]
    have hcongr : ∫⁻ y in Ioi A, chiSquaredPDF (d : ℝ) y =
        ∫⁻ y in Ioi A, ENNReal.ofReal (chiSquaredPDFReal (d : ℝ) y) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ chiSquaredPDF_eq_ofReal (d : ℝ) y
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ chiSquaredPDFReal_nonneg hd_pos.le y)
      (measurable_chiSquaredPDFReal (d : ℝ)).aestronglyMeasurable]
  rw [heq_Ioi, hmeas_eq_int]
  -- Step 2: 1-step IBP on `Ioi A` using `F y = -C_ibp * y^(d/2 - 1) * exp(-y/2)`.
  set Knorm : ℝ := 2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)
  have hKnorm_pos : 0 < Knorm :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
  set C_ibp : ℝ := 2 * A / (A - (d : ℝ) + 2)
  have hC_pos : 0 < C_ibp := div_pos (by positivity) hden_pos
  let F : ℝ → ℝ := fun y ↦ -(C_ibp / Knorm) * (y ^ ((d : ℝ) / 2 - 1) * Real.exp (-y / 2))
  let F' : ℝ → ℝ := fun y ↦
    (C_ibp / Knorm) * (1 / 2 - ((d : ℝ) / 2 - 1) / y) *
      (y ^ ((d : ℝ) / 2 - 1) * Real.exp (-y / 2))
  have hderiv : ∀ y ∈ Ici A, HasDerivAt F (F' y) y := by
    intro y hy
    have hypos : 0 < y := hA_pos.trans_le hy
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ ((d : ℝ) / 2 - 1))
        (((d : ℝ) / 2 - 1) * y ^ ((d : ℝ) / 2 - 1 - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        ((-1 / 2) * Real.exp (-y / 2)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) y := by
        simpa [neg_div] using (hasDerivAt_id y).neg.div_const (2 : ℝ)
      simpa [mul_comm] using hlin.exp
    have hprod := hrp.mul hexp
    have hpow_eq : y ^ ((d : ℝ) / 2 - 1 - 1) = y ^ ((d : ℝ) / 2 - 1) / y := by
      rw [Real.rpow_sub hypos, Real.rpow_one]
    convert hprod.const_mul (-(C_ibp / Knorm)) using 1
    dsimp only [F']; rw [hpow_eq]; field_simp; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2 - 1) (1 / 2)
      (by norm_num)
    have hfun : F = fun y ↦ -(C_ibp / Knorm) *
        (y ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2) * y)) := by
      funext y; dsimp only [F]; rw [show -y / 2 = -(1 / 2) * y by ring]
    rw [hfun]
    simpa [mul_zero] using hlim.const_mul (-(C_ibp / Knorm))
  have hd2_ge : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hF'_ge : ∀ y ∈ Ioi A, chiSquaredPDFReal (d : ℝ) y ≤ F' y := by
    intro y hy
    have hypos : 0 < y := hA_pos.trans hy
    rw [chiSquaredPDFReal_of_nonneg hypos.le]
    dsimp only [F', C_ibp, Knorm]
    have hfrac : ((d : ℝ) / 2 - 1) / y ≤ ((d : ℝ) / 2 - 1) / A :=
      div_le_div_of_nonneg_left hd2_ge.le hA_pos hy.le
    have h1 : (A - (d : ℝ) + 2) / (2 * A) ≤ 1 / 2 - ((d : ℝ) / 2 - 1) / y := by
      have : 1 / 2 - ((d : ℝ) / 2 - 1) / A = (A - (d : ℝ) + 2) / (2 * A) := by field_simp; ring
      linarith
    have h2 : 1 ≤ (2 * A / (A - (d : ℝ) + 2)) * (1 / 2 - ((d : ℝ) / 2 - 1) / y) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hC_pos.le
      have hcanc : (2 * A / (A - (d : ℝ) + 2)) * ((A - (d : ℝ) + 2) / (2 * A)) = 1 := by
        field_simp
      linarith
    have hterm_nn : 0 ≤ y ^ ((d : ℝ) / 2 - 1) * Real.exp (-y / 2) /
        (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 hterm_nn
    have hrhs : (2 * A / (A - (d : ℝ) + 2)) * (1 / 2 - ((d : ℝ) / 2 - 1) / y) *
        (y ^ ((d : ℝ) / 2 - 1) * Real.exp (-y / 2) /
          (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) =
        2 * A / (A - (d : ℝ) + 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
          (1 / 2 - ((d : ℝ) / 2 - 1) / y) * (y ^ ((d : ℝ) / 2 - 1) * Real.exp (-y / 2)) := by
      ring
    linarith
  have hF'_nn : ∀ y ∈ Ioi A, 0 ≤ F' y := fun y hy ↦
    (chiSquaredPDFReal_nonneg hd_pos.le y).trans (hF'_ge y hy)
  have hF'_int : IntegrableOn F' (Ioi A) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hF'_nn hF_tendsto
  have hint_le : ∫ y in Ioi A, chiSquaredPDFReal (d : ℝ) y ≤ -F A := by
    have h1 := setIntegral_mono_on hpdf_int hF'_int measurableSet_Ioi hF'_ge
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_tendsto, zero_sub] at h1
    exact h1
  -- Step 3: Simplify `-F A` and substitute `stirling_half_nat_le_Gamma hd`.
  refine hint_le.trans ?_
  dsimp only [F, C_ibp, Knorm]
  rw [neg_mul, neg_neg]
  have hst := stirling_half_nat_le_Gamma hd
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hst_pos : 0 < √(2 * Real.pi / ((d : ℝ) / 2)) *
      (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2) := by positivity
  have hA_pow : A * A ^ ((d : ℝ) / 2 - 1) = A ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hA_pos.le (by linarith : (1 : ℝ) + ((d : ℝ) / 2 - 1) ≠ 0)]
    ring_nf
  -- Algebraic identity: `-F A = (2 / (A - d + 2)) * (A / 2)^(d/2) * exp(-A/2) / Γ(d/2)`.
  have hFA_eq :
      2 * A / (A - (d : ℝ) + 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
        (A ^ ((d : ℝ) / 2 - 1) * Real.exp (-A / 2)) =
      (2 / (A - (d : ℝ) + 2)) * ((A / 2) ^ ((d : ℝ) / 2) * Real.exp (-A / 2)) /
        Real.Gamma ((d : ℝ) / 2) := by
    rw [Real.div_rpow hA_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * A / (A - (d : ℝ) + 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
            (A ^ ((d : ℝ) / 2 - 1) * Real.exp (-A / 2))
        = (2 / (A - (d : ℝ) + 2)) * ((A * A ^ ((d : ℝ) / 2 - 1)) / 2 ^ ((d : ℝ) / 2) *
            Real.exp (-A / 2)) / Real.Gamma ((d : ℝ) / 2) := by ring
      _ = (2 / (A - (d : ℝ) + 2)) * (A ^ ((d : ℝ) / 2) / 2 ^ ((d : ℝ) / 2) *
            Real.exp (-A / 2)) / Real.Gamma ((d : ℝ) / 2) := by rw [hA_pow]
  rw [hFA_eq]
  have hstep1 :
      (2 / (A - (d : ℝ) + 2)) * ((A / 2) ^ ((d : ℝ) / 2) * Real.exp (-A / 2)) /
        Real.Gamma ((d : ℝ) / 2) ≤
      (2 / (A - (d : ℝ) + 2)) * ((A / 2) ^ ((d : ℝ) / 2) * Real.exp (-A / 2)) /
        (√(2 * Real.pi / ((d : ℝ) / 2)) * (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2)) :=
    div_le_div_of_nonneg_left (by positivity) hst_pos hst
  refine hstep1.trans (le_of_eq ?_)
  -- Cancel `(d/2)^(d/2)` and `2` cleanly!
  have hsqrt : √(2 * Real.pi / ((d : ℝ) / 2)) = 2 * √Real.pi / √(d : ℝ) := by
    rw [show 2 * Real.pi / ((d : ℝ) / 2) = 4 * Real.pi / (d : ℝ) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpow1 : (A / 2) ^ ((d : ℝ) / 2) = ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) := by
    rw [show A / 2 = ((d : ℝ) / 2) * x by dsimp only [A]; ring,
      Real.mul_rpow (by positivity) (by linarith)]
  have hpow2 : (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2) =
      ((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2)) := by
    rw [Real.div_rpow (by positivity) (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      div_eq_mul_inv, ← Real.exp_neg]
  have hpow3 : (x * Real.exp (1 - x)) ^ ((d : ℝ) / 2) =
      x ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - A / 2) := by
    rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; dsimp only [A]; ring
  rw [hsqrt, hpow1, hpow2, hpow3]
  have hexp_div : Real.exp (-A / 2) / Real.exp (-((d : ℝ) / 2)) =
      Real.exp ((d : ℝ) / 2 - A / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hd2_ne : ((d : ℝ) / 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hden_ne : A - (d : ℝ) + 2 ≠ 0 := hden_pos.ne'
  calc (2 / (A - (d : ℝ) + 2)) *
          (((d : ℝ) / 2) ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) * Real.exp (-A / 2)) /
          (2 * √Real.pi / √(d : ℝ) * (((d : ℝ) / 2) ^ ((d : ℝ) / 2) * Real.exp (-((d : ℝ) / 2))))
      = (√(d : ℝ) / (√Real.pi * (A - (d : ℝ) + 2))) *
          (x ^ ((d : ℝ) / 2) * (Real.exp (-A / 2) / Real.exp (-((d : ℝ) / 2)))) := by
        field_simp
    _ = √(d : ℝ) / (√Real.pi * ((d : ℝ) * x - (d : ℝ) + 2)) *
          (x ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 2 - A / 2)) := by
        rw [hexp_div]

/-- Helper connecting the Euclidean norm squared of a `d`-dimensional `𝓝(0, σ²)` Gaussian vector
to `chiSquaredMeasure d`. -/
private theorem pi_gaussian_norm_ge_eq_chiSquared {d : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
        {y | r ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖} =
      (chiSquaredMeasure (d : ℝ)).real (Ici (r ^ 2 / σ ^ 2)) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hmap := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) v
  simp only [Fintype.card_fin] at hmap
  have hset : {y : Fin d → ℝ | r ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖} =
      (fun y : Fin d → ℝ ↦ ∑ i : Fin d, (y i) ^ 2) ⁻¹' Ici (r ^ 2) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Ici]
    have hnsq : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    constructor
    · intro h; rw [← hnsq]; exact pow_le_pow_left₀ hr h 2
    · intro h; rw [← hnsq] at h; nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin d) ℝ).symm y)]
  have hmeas_sum : Measurable (fun y : Fin d → ℝ ↦ ∑ i : Fin d, (y i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have h1 : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).real
      ((fun y : Fin d → ℝ ↦ ∑ i : Fin d, (y i) ^ 2) ⁻¹' Ici (r ^ 2)) =
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map
        (fun y : Fin d → ℝ ↦ ∑ i : Fin d, (y i) ^ 2)).real (Ici (r ^ 2)) := by
    simp only [Measure.real, Measure.map_apply hmeas_sum measurableSet_Ici]
  rw [hset, h1, hmap, Measure.real,
    Measure.map_apply (measurable_const_mul (v : ℝ)) measurableSet_Ici]
  have hpre : ((v : ℝ) * ·) ⁻¹' Ici (r ^ 2) = Ici (r ^ 2 / σ ^ 2) := by
    ext x
    simp only [mem_preimage, mem_Ici, hv_coe]
    rw [div_le_iff₀ (sq_pos_of_pos hσ), mul_comm]
  rw [hpre, ← Measure.real]

/-- Standard Gaussian vector tail bound (`main.tex:314`): if `Y ∈ ℝ^d` (`d ≥ 1`) has i.i.d.
`𝓝(0, σ²)` coordinates, then `ℙ(‖Y‖ ≥ u σ √d) ≤ exp(1 - u² / 2)` for all `u ≥ 0`. -/
theorem gaussian_vector_norm_tail {d : ℕ} (hd : 1 ≤ d) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
        {y | u * σ * √(d : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖} ≤
      Real.exp (1 - u ^ 2 / 2) := by
  by_cases hu2 : u ^ 2 ≤ 2
  · have hone : (1 : ℝ) ≤ Real.exp (1 - u ^ 2 / 2) := Real.one_le_exp (by linarith)
    have hprob : IsProbabilityMeasure
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by infer_instance
    exact (measureReal_le_one (μ := _)).trans hone
  · push Not at hu2
    have hchi := pi_gaussian_norm_ge_eq_chiSquared (d := d) hσ
      (by positivity : 0 ≤ u * σ * √(d : ℝ))
    rw [hchi]
    have harg : (u * σ * √(d : ℝ)) ^ 2 / σ ^ 2 = (d : ℝ) * u ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      field_simp
    rw [harg]
    by_cases hd1 : d = 1
    · subst hd1
      -- For `d = 1`: `χ²_1` tail via `gaussianReal 0 1` Chernoff (`2 exp(-u²/2) ≤ exp(1 - u²/2)`).
      have hmap1 := TauCeti.Probability.gaussianReal_map_sq
      have h1 : (chiSquaredMeasure (1 : ℝ)).real (Ici ((1 : ℝ) * u ^ 2)) =
          (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} := by
        rw [one_mul, ← hmap1, Measure.real,
          Measure.map_apply (continuous_pow 2).measurable measurableSet_Ici, ← Measure.real]
        congr 1; ext x; simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
        constructor
        · intro h; nlinarith [sq_abs x, abs_nonneg x]
        · intro h; rw [← sq_abs x]; exact pow_le_pow_left₀ hu h 2
      rw [Nat.cast_one, h1]
      have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := by
        intro x hx; rcases le_or_gt 0 x with h | h
        · left; simpa [abs_of_nonneg h] using hx
        · right; simpa [abs_of_neg h] using hx
      have hpos_mgf : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
        have hint : Integrable (fun x : ℝ ↦ Real.exp (u * x)) (gaussianReal 0 1) :=
          integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u
        have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1)
          (X := id) u hu hint
        rw [ProbabilityTheory.mgf_id_gaussianReal] at hch
        simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hch
        exact hch.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      have hneg_mgf : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} ≤ Real.exp (-u ^ 2 / 2) := by
        have hmap_neg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
          simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
        have heq : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
            (gaussianReal 0 1).real {x : ℝ | u ≤ x} := by
          have hmeas_set : MeasurableSet {x : ℝ | u ≤ x} := measurableSet_Ici
          conv_rhs => rw [← hmap_neg]
          rw [Measure.real, Measure.real, Measure.map_apply measurable_neg hmeas_set]
          rfl
        rw [heq]; exact hpos_mgf
      have hle2 : (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
        calc (gaussianReal 0 1).real {x : ℝ | u ≤ |x|}
            ≤ (gaussianReal 0 1).real ({x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x}) :=
              measureReal_mono hsub
          _ ≤ (gaussianReal 0 1).real {x : ℝ | u ≤ x} +
                (gaussianReal 0 1).real {x : ℝ | u ≤ -x} := measureReal_union_le _ _
          _ ≤ 2 * Real.exp (-u ^ 2 / 2) := by linarith
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (gaussianReal 0 1).real {x : ℝ | u ≤ |x|}
          ≤ 2 * Real.exp (-u ^ 2 / 2) := hle2
        _ ≤ Real.exp 1 * Real.exp (-u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (1 - u ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    · -- For `d ≥ 2`: Chernoff bound on `χ²_d` with `λ = (1 - u⁻²) / 2 ∈ (0, 1 / 2)`!
      have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have := isProbabilityMeasure_chiSquaredMeasure hd_pos.le
      set x : ℝ := u ^ 2
      set lam : ℝ := (1 - x⁻¹) / 2
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        have : x⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
        linarith
      have hlam_lt : lam < 1 / 2 := by
        dsimp only [lam]
        have : 0 < x⁻¹ := inv_pos.mpr (by linarith)
        linarith
      have hint : Integrable (fun y : ℝ ↦ Real.exp (lam * y)) (chiSquaredMeasure (d : ℝ)) := by
        have hmem : lam ∈ integrableExpSet id (chiSquaredMeasure (d : ℝ)) := by
          rw [integrableExpSet_id_chiSquaredMeasure hd_pos]; exact hlam_lt
        exact hmem
      have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure (d : ℝ))
        (X := id) ((d : ℝ) * x) hlam_pos.le hint
      rw [mgf_id_chiSquaredMeasure hd_pos.le (by simpa using hlam_lt)] at hch
      have h12lam : 1 - 2 * lam = x⁻¹ := by dsimp only [lam]; ring
      have hrhs_eq : Real.exp (-lam * ((d : ℝ) * x)) * (1 - 2 * lam) ^ (-((d : ℝ) / 2)) =
          Real.exp (((d : ℝ) / 2) * (1 - x + Real.log x)) := by
        rw [h12lam, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv,
          Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
        congr 1; dsimp only [lam]; field_simp; ring
      rw [hrhs_eq] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hlogx : Real.log x ≤ x / 2 := by
        have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
        have h2 : Real.log x = Real.log 2 + Real.log (x / 2) := by
          rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hd2R : (1 : ℝ) ≤ (d : ℝ) / 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        linarith
      nlinarith

/-- **Lemma `normalization_2`** (`main.tex:309-315`): for any `X' ∈ ([0, 1]^d)^{nm}`, `σ > 0`, and
`t ≥ 0`, whenever `(2 ≤ d ∧ 2 ≤ n * m)` or `(1 ≤ d ∧ 3 ≤ n * m)`,
`ℙ(max_{i,j} ‖X_{i,j}‖ ≥ √d + t σ √(2 d ln(nm))) ≤ exp(1 - t²)`. -/
theorem normalization_tail_bound {d n m : ℕ}
    (hdom : (2 ≤ d ∧ 2 ≤ n * m) ∨ (1 ≤ d ∧ 3 ≤ n * m))
    {X' : PointSeqInstance d n m} (hX' : InUnitCube X') {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (perturbedLaw X' σ).real
        {X | ∃ (i : Fin n) (j : Fin m),
          √(d : ℝ) + t * σ * √(2 * (d : ℝ) * Real.log ((n * m : ℕ) : ℝ)) ≤ ‖X i j‖} ≤
      Real.exp (1 - t ^ 2) := by
  have := isProbabilityMeasure_noiseMeasure d n m σ
  have := isProbabilityMeasure_perturbedLaw X' σ
  by_cases ht1 : t ≤ 1
  · exact (measureReal_le_one (μ := perturbedLaw X' σ)).trans
      (Real.one_le_exp (by nlinarith))
  · push Not at ht1
    have hd1 : 1 ≤ d := by rcases hdom with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hnm2 : 2 ≤ n * m := by rcases hdom with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hL_ge : Real.log 2 ≤ Real.log ((n * m : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hnm2)
    have hL_pos : 0 < Real.log ((n * m : ℕ) : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hL_ge
    set L : ℝ := Real.log ((n * m : ℕ) : ℝ)
    set R : ℝ := t * σ * √(2 * (d : ℝ) * L)
    have hR_nn : 0 ≤ R := by positivity
    -- Pull back to `noiseMeasure` and union bound over all `(i, j) : Fin n × Fin m`!
    have hmeas_ev : MeasurableSet
        {X : PointSeqInstance d n m |
          ∃ (i : Fin n) (j : Fin m), √(d : ℝ) + R ≤ ‖X i j‖} := by
      have heq : {X : PointSeqInstance d n m |
          ∃ (i : Fin n) (j : Fin m), √(d : ℝ) + R ≤ ‖X i j‖} =
          ⋃ p : Fin n × Fin m, {X | √(d : ℝ) + R ≤ ‖X p.1 p.2‖} := by
        ext X; simp [Prod.exists]
      rw [heq]
      refine MeasurableSet.iUnion fun p ↦ ?_
      have hcont : Continuous (fun X : PointSeqInstance d n m ↦ ‖X p.1 p.2‖) :=
        continuous_norm.comp ((continuous_apply p.2).comp (continuous_apply p.1))
      exact isClosed_le continuous_const hcont |>.measurableSet
    have hpull : (perturbedLaw X' σ).real
        {X | ∃ (i : Fin n) (j : Fin m), √(d : ℝ) + R ≤ ‖X i j‖} ≤
        ∑ p : Fin n × Fin m, (noiseMeasure d n m σ).real
          {z | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (p.1, p.2, r))‖} := by
      rw [perturbedLaw, Measure.real,
        Measure.map_apply (measurable_perturbedInstance X') hmeas_ev, ← Measure.real]
      have hsub : (perturbedInstance X') ⁻¹'
          {X | ∃ (i : Fin n) (j : Fin m), √(d : ℝ) + R ≤ ‖X i j‖} ⊆
          ⋃ p : Fin n × Fin m,
            {z | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (p.1, p.2, r))‖} := by
        intro z ⟨i, j, hnorm⟩
        refine mem_iUnion.mpr ⟨(i, j), ?_⟩
        have htri := norm_add_le (X' i j)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (i, j, r)))
        have hcube := norm_le_sqrt_of_inUnitCube hX' i j
        dsimp only [perturbedInstance] at hnorm
        change R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (i, j, r))‖
        linarith
      exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    -- Every `(i, j)` marginal equals the `d`-dimensional `𝓝(0, σ²)` product measure!
    have hmarg : ∀ p : Fin n × Fin m,
        (noiseMeasure d n m σ).real
          {z | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (p.1, p.2, r))‖} =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))).real
          {y | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖} := by
      intro p
      let proj : (Fin n × Fin m × Fin d → ℝ) → (Fin d → ℝ) := fun z r ↦ z (p.1, p.2, r)
      have hproj_mp : MeasurePreserving proj (noiseMeasure d n m σ)
          (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
        -- Factor `proj` via `piEquivPiSubtypeProd` + `Prod.fst` + `Equiv.piCongrLeft`!
        let P : Fin n × Fin m × Fin d → Prop := fun q ↦ q.1 = p.1 ∧ q.2.1 = p.2
        have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (μ := fun _ : Fin n × Fin m × Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) P
        have h2 := MeasureTheory.measurePreserving_fst
          (μ := Measure.pi fun _ : Subtype P ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)))
          (ν := Measure.pi fun _ : {q // ¬P q} ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)))
        let eqv : Fin d ≃ Subtype P :=
          { toFun := fun r ↦ ⟨(p.1, p.2, r), rfl, rfl⟩
            invFun := fun q ↦ q.1.2.2
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨_, _, _⟩, ⟨hi, hj⟩⟩ ↦
              Subtype.ext (Prod.ext hi.symm (Prod.ext hj.symm rfl)) }
        have h3 := MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) eqv.symm
        have hcomp : ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eqv.symm) ∘
            Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd _ P)) = proj := by
          funext z r
          simp [proj, eqv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
            Equiv.piCongrLeft_apply]
        rw [← hcomp]
        exact h3.comp (h2.comp h1)
      have hset_meas : MeasurableSet
          {y : Fin d → ℝ | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm y‖} :=
        isClosed_le continuous_const
          (continuous_norm.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous) |>.measurableSet
      rw [← hproj_mp.map_eq]
      simp only [Measure.real, Measure.map_apply hproj_mp.measurable hset_meas]
      rfl
    have hsum_eq :
        ∑ p : Fin n × Fin m, (noiseMeasure d n m σ).real
          {z | R ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (fun r ↦ z (p.1, p.2, r))‖} =
        ((n * m : ℕ) : ℝ) *
          (chiSquaredMeasure (d : ℝ)).real (Ici ((d : ℝ) * (2 * L * t ^ 2))) := by
      simp_rw [hmarg, pi_gaussian_norm_ge_eq_chiSquared hσ hR_nn]
      have harg : R ^ 2 / σ ^ 2 = (d : ℝ) * (2 * L * t ^ 2) := by
        dsimp only [R]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
    refine hpull.trans (hsum_eq ▸ ?_)
    -- Split by dimension: `d = 1` (with `n * m ≥ 3`), `d = 2` (with `n * m ≥ 2`), `d ≥ 3` (`n * m ≥
    -- 2`).
    set s : ℝ := t ^ 2
    have hs1 : 1 < s := by dsimp only [s]; nlinarith
    by_cases hd1_eq : d = 1
    · -- Case `d = 1`, `n * m ≥ 3`: Mill's ratio gives `P(|G| ≥ u) ≤ exp(-u²/2)`.
      have hnm3 : 3 ≤ n * m := by
        rcases hdom with ⟨h2, _⟩ | ⟨_, h3⟩
        · omega
        · exact h3
      subst hd1_eq
      rw [Nat.cast_one, one_mul]
      set u : ℝ := t * √(2 * L)
      have hu_pos : 0 < u := by positivity
      have hu_sq : u ^ 2 = 2 * L * s := by
        dsimp only [u, s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hmap1 := TauCeti.Probability.gaussianReal_map_sq
      have hchi1 : (chiSquaredMeasure (1 : ℝ)).real (Ici (2 * L * s)) ≤
          2 * ((√(2 * Real.pi))⁻¹ / u * Real.exp (-u ^ 2 / 2)) := by
        have h1 : (chiSquaredMeasure (1 : ℝ)).real (Ici (u ^ 2)) =
            (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} := by
          rw [← hmap1, Measure.real,
            Measure.map_apply (continuous_pow 2).measurable measurableSet_Ici, ← Measure.real]
          congr 1; ext x; simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
          constructor
          · intro h; nlinarith [sq_abs x, abs_nonneg x]
          · intro h; rw [← sq_abs x]; exact pow_le_pow_left₀ hu_pos.le h 2
        rw [← hu_sq, h1]
        have hsub : {x : ℝ | u ≤ |x|} ⊆ Ici u ∪ {x : ℝ | u ≤ -x} := by
          intro x hx; rcases le_or_gt 0 x with h | h
          · left; simpa [abs_of_nonneg h] using hx
          · right; simpa [abs_of_neg h] using hx
        have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
            (gaussianReal 0 1).real (Ici u) := by
          have hmn : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
            simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
          conv_rhs => rw [← hmn]
          simp only [Measure.real, Measure.map_apply measurable_neg measurableSet_Ici]
          rfl
        have hle := (measureReal_mono (μ := gaussianReal 0 1) hsub).trans
          (measureReal_union_le _ _)
        rw [hneg] at hle
        linarith [gaussianReal_zero_one_tail_le hu_pos]
      -- Show `2 * ((√(2π))⁻¹ / u) ≤ 1`, i.e. `2 ≤ π * u²` (`u² = 2 L s ≥ 2 log 3 > 2`, `π > 3`).
      have hL3 : (1 : ℝ) < L := by
        have h3e : Real.exp 1 < (3 : ℝ) := by
          have : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          linarith
        have h1 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h3e
        rw [Real.log_exp] at h1
        exact h1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hnm3))
      have hcoeff_le : 2 * ((√(2 * Real.pi))⁻¹ / u) ≤ 1 := by
        have hsq : (2 : ℝ) ^ 2 ≤ (√(2 * Real.pi) * u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hu_sq]
          have hpi := Real.pi_gt_three
          nlinarith
        have hsqrt_le : (2 : ℝ) ≤ √(2 * Real.pi) * u := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * Real.pi)) hu_pos.le]
        have heq : 2 * ((√(2 * Real.pi))⁻¹ / u) = 2 / (√(2 * Real.pi) * u) := by ring
        rw [heq]
        exact (div_le_one (by positivity)).mpr hsqrt_le
      have hexp_u : ((n * m : ℕ) : ℝ) * Real.exp (-u ^ 2 / 2) ≤ Real.exp (1 - s) := by
        have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.exp_log hnm_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hu_sq]
        have heq : L + -(2 * L * s) / 2 = L * (1 - s) := by ring
        rw [heq]
        nlinarith
      calc ((n * m : ℕ) : ℝ) * (chiSquaredMeasure (1 : ℝ)).real (Ici (2 * L * s))
          ≤ ((n * m : ℕ) : ℝ) * (2 * ((√(2 * Real.pi))⁻¹ / u * Real.exp (-u ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left hchi1 (Nat.cast_nonneg _)
        _ = ((n * m : ℕ) : ℝ) * (2 * ((√(2 * Real.pi))⁻¹ / u) * Real.exp (-u ^ 2 / 2)) := by ring
        _ ≤ ((n * m : ℕ) : ℝ) * (1 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
        _ = ((n * m : ℕ) : ℝ) * Real.exp (-u ^ 2 / 2) := by ring
        _ ≤ Real.exp (1 - s) := hexp_u
    · by_cases hd2_eq : d = 2
      · -- Case `d = 2`, `n * m ≥ 2`: exact exponential tail `exp(-2 L s)`!
        subst hd2_eq
        have hsing : chiSquaredMeasure (2 : ℝ) {(2 : ℝ) * (2 * L * s)} = 0 :=
          chiSquaredMeasure_singleton (by norm_num) _
        have hIci : (chiSquaredMeasure (2 : ℝ)).real (Ici ((2 : ℝ) * (2 * L * s))) =
            Real.exp (-(2 * L * s)) := by
          have h1 : Ici ((2 : ℝ) * (2 * L * s)) = {(2 : ℝ) * (2 * L * s)} ∪
              Ioi ((2 : ℝ) * (2 * L * s)) := by ext y; simp [le_iff_lt_or_eq, eq_comm, or_comm]
          have hreal : (chiSquaredMeasure (2 : ℝ)).real (Ici ((2 : ℝ) * (2 * L * s))) =
              (chiSquaredMeasure (2 : ℝ)).real (Ioi ((2 : ℝ) * (2 * L * s))) := by
            simp only [Measure.real, h1]
            congr 1
            exact le_antisymm ((measure_union_le _ _).trans (by simp [hsing]))
              (measure_mono Set.subset_union_right)
          rw [hreal, chiSquaredMeasure_two,
            measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)]
          simp only [show (0 : ℝ) ≤ 2 * (2 * L * s) by positivity, ↓reduceIte]
          congr 1; ring
        rw [Nat.cast_ofNat, hIci]
        have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.exp_log hnm_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h2L : (1 : ℝ) < 2 * L := by linarith [Real.log_two_gt_d9]
        nlinarith
      · -- Case `d ≥ 3`, `n * m ≥ 2`: 1-step IBP + Stirling + zero-calculus log identity!
        have hd3 : 3 ≤ d := by omega
        set x : ℝ := 2 * L * s
        have hx_gt : (4 / 3 : ℝ) < x := by
          dsimp only [x]; have := Real.log_two_gt_d9; nlinarith
        have hx1_pos : 0 < x - 1 := by linarith
        have hchi3 := chiSquared_tail_le_of_ge_three hd3 (by linarith : 1 < x)
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hden_pos : 0 < (d : ℝ) * x - (d : ℝ) + 2 := by nlinarith
        -- AM-GM: `√d / (d x - d + 2) ≤ 1 / (2 √(2 (x - 1)))`.
        have hamgm : √(d : ℝ) / (√Real.pi * ((d : ℝ) * x - (d : ℝ) + 2)) ≤
            (√(8 * Real.pi * (x - 1)))⁻¹ := by
          have h1 : 2 * √(2 * (x - 1)) ≤ √(d : ℝ) * (x - 1) + 2 / √(d : ℝ) := by
            have hsq : 0 ≤ (√(√(d : ℝ) * (x - 1)) - √(2 / √(d : ℝ))) ^ 2 := sq_nonneg _
            have hprod : √(√(d : ℝ) * (x - 1)) * √(2 / √(d : ℝ)) = √(2 * (x - 1)) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; field_simp
            have ha := Real.sq_sqrt (show 0 ≤ √(d : ℝ) * (x - 1) by positivity)
            have hb := Real.sq_sqrt (show 0 ≤ 2 / √(d : ℝ) by positivity)
            nlinarith
          have h2 : √(d : ℝ) * (x - 1) + 2 / √(d : ℝ) = ((d : ℝ) * x - (d : ℝ) + 2) / √(d : ℝ) := by
            have hsd : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
            have hne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            field_simp; nlinarith
          have h3 : √(8 * Real.pi * (x - 1)) = 2 * √Real.pi * √(2 * (x - 1)) := by
            rw [show 8 * Real.pi * (x - 1) = 4 * Real.pi * (2 * (x - 1)) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show √(4 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [h3, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left (h2 ▸ h1) (Real.sqrt_pos.mpr Real.pi_pos).le
          have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_pos.mpr hd_pos).le
          have hcanc : ((d : ℝ) * x - (d : ℝ) + 2) / √(d : ℝ) * √(d : ℝ) =
              (d : ℝ) * x - (d : ℝ) + 2 := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd_pos).ne'
          have hrhs_eq : √Real.pi * (((d : ℝ) * x - (d : ℝ) + 2) / √(d : ℝ)) * √(d : ℝ) =
              √Real.pi * ((d : ℝ) * x - (d : ℝ) + 2) := by
            rw [mul_assoc, hcanc]
          linarith
        -- Monotonicity in `d ≥ 3`: `(x e^(1 - x))^(d/2) ≤ (x e^(1 - x))^(3/2)` since `x e^(1-x) ≤
        -- 1`.
        have hxe_pos : 0 < x * Real.exp (1 - x) := by positivity
        have hxe_le1 : x * Real.exp (1 - x) ≤ 1 := by
          have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
          calc x * Real.exp (1 - x)
              ≤ Real.exp (x - 1) * Real.exp (1 - x) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have hpow_le : (x * Real.exp (1 - x)) ^ ((d : ℝ) / 2) ≤
            (x * Real.exp (1 - x)) ^ ((3 : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_ge hxe_pos hxe_le1 ?_
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
          linarith
        have hbound : ((n * m : ℕ) : ℝ) * (chiSquaredMeasure (d : ℝ)).real (Ici ((d : ℝ) * x)) ≤
            ((n * m : ℕ) : ℝ) * ((√(8 * Real.pi * (x - 1)))⁻¹ *
              (x * Real.exp (1 - x)) ^ ((3 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (hchi3.trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul hamgm hpow_le (by positivity) (by positivity)
        refine hbound.trans ?_
        have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hLHS_pos : 0 < ((n * m : ℕ) : ℝ) *
            ((√(8 * Real.pi * (x - 1)))⁻¹ * (x * Real.exp (1 - x)) ^ ((3 : ℝ) / 2)) := by
          positivity
        rw [← Real.log_le_log_iff hLHS_pos (Real.exp_pos _), Real.log_exp]
        rw [Real.log_mul hnm_pos.ne' (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_inv, Real.log_sqrt (by positivity),
          Real.log_rpow hxe_pos, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
        -- Zero-calculus log chain!
        have hlog_den : 1 + Real.log x ≤ Real.log (8 * Real.pi * (x - 1)) := by
          have h1 : Real.exp 1 * x ≤ 8 * Real.pi * (x - 1) := by
            have hpi := Real.pi_gt_three
            have he := Real.exp_one_lt_d9
            nlinarith
          calc 1 + Real.log x = Real.log (Real.exp 1) + Real.log x := by rw [Real.log_exp]
            _ = Real.log (Real.exp 1 * x) := (Real.log_mul (Real.exp_pos 1).ne' (by linarith)).symm
            _ ≤ Real.log (8 * Real.pi * (x - 1)) := Real.log_le_log (by positivity) h1
        have hlog_x : Real.log x ≤ Real.log 2 + L * s - 1 := by
          have h1 : Real.log (L * s) ≤ L * s - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have h2 : Real.log x = Real.log 2 + Real.log (L * s) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; dsimp only [x]; ring_nf
          linarith
        have h2L : (1 : ℝ) < 2 * L := by linarith [Real.log_two_gt_d9]
        -- Key identity: `(1 - s) - (L + log 2 - 2 L s) = (2 L - 1)(s - 1) + (L - log 2) ≥ 0`!
        have hident : (1 - s) - (L + Real.log 2 - 2 * L * s) =
            (2 * L - 1) * (s - 1) + (L - Real.log 2) := by ring
        have hfinal : L + Real.log 2 - 2 * L * s ≤ 1 - s := by nlinarith
        dsimp only [x] at hlog_den hlog_x ⊢
        linarith

/-- Boundary counterexample 1 for Lemma `normalization_2` (`main.tex:309-312`): when `n = m = 1`,
`ln(nm) = 0`, so at `d = 2, σ = 1, X' = 0, t = 2` the LHS is `ℙ(‖Y‖ ≥ √2) > exp(-3)`. -/
theorem normalization_2_counterexample_nm_one :
    let X' : PointSeqInstance 2 1 1 := fun _ _ ↦ 0
    InUnitCube X' ∧
    Real.exp (1 - (2 : ℝ) ^ 2) <
      (perturbedLaw X' 1).real
        {X | ∃ (i : Fin 1) (j : Fin 1),
          √(2 : ℝ) + 2 * 1 * √(2 * (2 : ℝ) * Real.log ((1 * 1 : ℕ) : ℝ)) ≤ ‖X i j‖} := by
  intro X'
  refine ⟨fun _ _ _ ↦ ⟨by simp [X'], by simp [X']⟩, ?_⟩
  simp only [Nat.mul_one, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, add_zero]
  have hmeas_ev : MeasurableSet
      {X : PointSeqInstance 2 1 1 | ∃ (i : Fin 1) (j : Fin 1), √(2 : ℝ) ≤ ‖X i j‖} := by
    have heq : {X : PointSeqInstance 2 1 1 | ∃ (i : Fin 1) (j : Fin 1), √(2 : ℝ) ≤ ‖X i j‖} =
        {X | √(2 : ℝ) ≤ ‖X 0 0‖} := by ext X; simp
    rw [heq]
    exact isClosed_le continuous_const
      (continuous_norm.comp ((continuous_apply 0).comp (continuous_apply 0))) |>.measurableSet
  rw [perturbedLaw, Measure.real,
    Measure.map_apply (measurable_perturbedInstance X') hmeas_ev, ← Measure.real]
  -- Pull back to `Fin 2 → ℝ` (`χ²_2 = Exp(1/2)`): `ℙ(χ²_2 ≥ 2) = exp(-1) > exp(-3)`.
  let eqv : (Fin 1 × Fin 1 × Fin 2) ≃ Fin 2 :=
    { toFun := fun p ↦ p.2.2
      invFun := fun r ↦ (0, 0, r)
      left_inv := fun ⟨i, j, r⟩ ↦ by fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl }
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))) eqv
  have hset_meas : MeasurableSet
      {y : Fin 2 → ℝ | √(2 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm y‖} :=
    isClosed_le continuous_const
      (continuous_norm.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous) |>.measurableSet
  have hpre_eq : (perturbedInstance X') ⁻¹'
      {X | ∃ (i : Fin 1) (j : Fin 1), √(2 : ℝ) ≤ ‖X i j‖} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eqv) ⁻¹'
        {y : Fin 2 → ℝ | √(2 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm y‖} := by
    ext z
    have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eqv) z =
        fun r ↦ z (0, 0, r) := by
      funext r
      simp [eqv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    simp [perturbedInstance, X', hfun]
  rw [hpre_eq, show noiseMeasure 2 1 1 1 =
      Measure.pi fun _ : Fin 1 × Fin 1 × Fin 2 ↦
        gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)) from rfl]
  have heq_prob : (Measure.pi fun _ : Fin 1 × Fin 1 × Fin 2 ↦
        gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))).real
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eqv) ⁻¹'
        {y : Fin 2 → ℝ | √(2 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm y‖}) =
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))).real
        {y : Fin 2 → ℝ | √(2 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm y‖} := by
    rw [← hmp.map_eq]
    simp only [Measure.real, Measure.map_apply hmp.measurable hset_meas]
  rw [heq_prob, pi_gaussian_norm_ge_eq_chiSquared one_pos (Real.sqrt_nonneg 2)]
  have harg : (√(2 : ℝ)) ^ 2 / (1 : ℝ) ^ 2 = 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [harg, Nat.cast_ofNat]
  have hsing : chiSquaredMeasure (2 : ℝ) {2} = 0 := chiSquaredMeasure_singleton (by norm_num) 2
  have h1 : Ici (2 : ℝ) = {2} ∪ Ioi 2 := by ext y; simp [le_iff_lt_or_eq, eq_comm, or_comm]
  have hreal : (chiSquaredMeasure (2 : ℝ)).real (Ici 2) =
      (chiSquaredMeasure (2 : ℝ)).real (Ioi 2) := by
    simp only [Measure.real, h1]
    congr 1
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hsing]))
      (measure_mono Set.subset_union_right)
  rw [hreal, chiSquaredMeasure_two,
    measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- Boundary counterexample 2 for Lemma `normalization_2` (`main.tex:309-312`): when `d = 1` and
`n * m = 2`, `2 ln 2 < 2`, so at `σ = 1, X' = 0, t = 10` the Gaussian tail strictly exceeds
`exp(1 - 10²)`. -/
theorem normalization_2_counterexample_d1_nm2 :
    let X' : PointSeqInstance 1 1 2 := fun _ _ ↦ 0
    InUnitCube X' ∧
    Real.exp (1 - (10 : ℝ) ^ 2) <
      (perturbedLaw X' 1).real
        {X | ∃ (i : Fin 1) (j : Fin 2),
          √(1 : ℝ) + 10 * 1 * √(2 * (1 : ℝ) * Real.log ((1 * 2 : ℕ) : ℝ)) ≤ ‖X i j‖} := by
  intro X'
  refine ⟨fun _ _ _ ↦ ⟨by simp [X'], by simp [X']⟩, ?_⟩
  set s : ℝ := √(1 : ℝ) + 10 * 1 * √(2 * (1 : ℝ) * Real.log ((1 * 2 : ℕ) : ℝ))
  have hs_nn : 0 ≤ s := by positivity
  have hs_lt : s < 1278 / 100 := by
    have hlog2 : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
    have hsq : 2 * Real.log 2 < (1178 / 1000 : ℝ) ^ 2 := by nlinarith
    have hrt : √(2 * Real.log 2) < 1178 / 1000 := by
      have := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    dsimp only [s]
    simp only [Nat.one_mul, Nat.cast_ofNat, Real.sqrt_one, mul_one]
    linarith
  have hmeas_ev : MeasurableSet
      {X : PointSeqInstance 1 1 2 | ∃ (i : Fin 1) (j : Fin 2), s ≤ ‖X i j‖} := by
    have heq : {X : PointSeqInstance 1 1 2 | ∃ (i : Fin 1) (j : Fin 2), s ≤ ‖X i j‖} =
        ⋃ p : Fin 1 × Fin 2, {X | s ≤ ‖X p.1 p.2‖} := by ext X; simp [Prod.exists]
    rw [heq]
    refine MeasurableSet.iUnion fun p ↦ ?_
    exact isClosed_le continuous_const
      (continuous_norm.comp ((continuous_apply p.2).comp (continuous_apply p.1))) |>.measurableSet
  have := isProbabilityMeasure_noiseMeasure 1 1 2 1
  rw [perturbedLaw, Measure.real,
    Measure.map_apply (measurable_perturbedInstance X') hmeas_ev, ← Measure.real]
  -- Lower bound by the single coordinate event `s < z (0, 0, 0)`!
  have hsub : {z : Fin 1 × Fin 2 × Fin 1 → ℝ | s < z (0, 0, 0)} ⊆
      (perturbedInstance X') ⁻¹' {X | ∃ (i : Fin 1) (j : Fin 2), s ≤ ‖X i j‖} := by
    intro z hz
    refine ⟨0, 0, ?_⟩
    simp only [perturbedInstance, X', zero_add]
    have hnorm : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun r ↦ z (0, 0, r))‖ =
        |z (0, 0, 0)| := by
      have hsq : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun r ↦ z (0, 0, r))‖ ^ 2 =
          |z (0, 0, 0)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun r ↦ z (0, 0, r))),
        abs_nonneg (z (0, 0, 0))]
    rw [hnorm, abs_of_pos (lt_of_le_of_lt hs_nn hz)]
    exact hz.le
  have hmarg : (noiseMeasure 1 1 2 1).real {z | s < z (0, 0, 0)} =
      (gaussianReal 0 1).real (Ioi s) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin 1 × Fin 2 × Fin 1 ↦ gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)))
      ((0 : Fin 1), (0 : Fin 2), (0 : Fin 1))
    have hv1 : Real.toNNReal ((1 : ℝ) ^ 2) = 1 := by simp
    rw [hv1] at hmp
    rw [← hmp.map_eq]
    simp only [Measure.real, Measure.map_apply hmp.measurable measurableSet_Ioi, noiseMeasure, hv1]
    rfl
  refine lt_of_lt_of_le ?_ ((hmarg ▸ measureReal_mono hsub : _))
  -- Lower bound `(gaussianReal 0 1).real (Ioi s)` by `1 * gaussianPDFReal 0 1 (s + 1)`!
  have hlb := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := s) (t := 1) 1 hs_nn
  rw [one_mul, gaussianPDFReal_def] at hlb
  simp only [NNReal.coe_one, mul_one, sub_zero] at hlb
  refine lt_of_lt_of_le ?_ hlb
  have hsq_lt : (s + 1) ^ 2 / 2 < 95 := by nlinarith
  have hpi4 : √(2 * Real.pi) < 3 := by
    have : 2 * Real.pi < (3 : ℝ) ^ 2 := by linarith [Real.pi_lt_four]
    have h := Real.sqrt_lt_sqrt (by positivity) this
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hinv_gt : (1 / 3 : ℝ) < (√(2 * Real.pi))⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by positivity) hpi4
  have hexp_gt : Real.exp (-95) < Real.exp (-(s + 1) ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have he4 : (3 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  calc Real.exp (1 - (10 : ℝ) ^ 2)
      = Real.exp (-99) := by norm_num
    _ = (Real.exp 4)⁻¹ * Real.exp (-95) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    _ < (1 / 3 : ℝ) * Real.exp (-95) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) he4
    _ < (√(2 * Real.pi))⁻¹ * Real.exp (-(s + 1) ^ 2 / 2) :=
        mul_lt_mul'' hinv_gt hexp_gt (by norm_num) (Real.exp_pos _).le

end Papers.arxiv_2401_05841
