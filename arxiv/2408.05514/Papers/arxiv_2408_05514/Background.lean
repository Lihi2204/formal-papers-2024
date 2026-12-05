module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2408_05514.Defs
public import PaperLib.Probability.Moments.Rosenthal

import PaperLib.Analysis.Matrix.EffectiveRank
import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Background Asymptotics, Matrix Bounds, and Elliptical Polar Reductions

Asymptotic calculus in probability (`o_P`, `O_P`, and Slutsky closure rules) for triangular arrays,
matrix and correlation trace inequalities, the canonical `PaperLib` elliptical distribution
bridge, polar factorization for homogeneous expectations under elliptical observations, closed-form
even moments of `‖z‖` under `stdGaussian`, coordinatewise equal kurtosis, and linear-constant
Rosenthal inequalities.

## Main declarations

* `TendstoInProbZero`, `TendstoInProb`, `BoundedInProb`: triangular-array convergence and
  boundedness in probability, with algebraic, `L¹`/`L²` Markov, and Slutsky wrappers.
* `card_le_matEntryL4Pow_corrMatrix`, `matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow`,
  `eight_div_three_le_sigmaSq1`, `nu_two_le_nu_one_sq`, `nu_four_le_nu_two_sq`,
  `nu_three_le_nu_two_pow`, `nu_one_sq_le_card_mul_nu_two`, `trace_hadamard_sq_cube_le`,
  `trace_hadamard_sq_four_le`, `abs_trace_hadamard_sq_mul_hadamard_sq_le`: matrix and correlation
  trace bounds.
* `sphericalGen`, `isSphericallySymmetric_sphericalGen`, `isEllipticalWith_ellipticalObs`,
  `isEllipticallySymmetric_ellipticalObs`: canonical bridge to `PaperLib` elliptical laws.
* `integral_norm_pow_two_mul_stdGaussian`, `integral_ellipticalObs_homogeneous`,
  `integral_ellipticalObs_homogeneous_multivariateGaussian`: polar-coordinate reduction to Gaussian
  and multivariate normal expectations.
* `ellipticalObs_coord_kurtosis_eq`, `rosenthal_ineq_linear`: equal marginal kurtosis and
  linear-in-`r` Rosenthal bound.

## Source correspondence

Formalizes Appendix B.0 preliminaries (`eq:xi`, `eqn:extrark`, `app:notation`), correlation matrix
inequalities, and Appendix D background lemmas `lem:equal_kurt` and `lem:Rosenthal` of
`JASA_resubmit.tex`.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Asymptotic Calculus in Probability for Triangular Arrays -/

section AsymptoticProbability

/-- Triangular-array convergence in probability to zero (`X_k = o_P(1)`): for every `ε > 0`,
`P_k({ω | ε ≤ |X_k(ω)|}) → 0` as `k → ∞`. -/
def TendstoInProbZero {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω|}) atTop (𝓝 0)

theorem tendstoInProbZero_def {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) :
    TendstoInProbZero P X ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω|}) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem tendstoInProbZero_iff {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) :
    TendstoInProbZero P X ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Triangular-array convergence in probability to a deterministic sequence `c`
(`X_k - c_k = o_P(1)`). -/
def TendstoInProb {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (c : ℕ → ℝ) : Prop :=
  TendstoInProbZero P (fun k ω ↦ X k ω - c k)

theorem tendstoInProb_def {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (c : ℕ → ℝ) :
    TendstoInProb P X c ↔ TendstoInProbZero P (fun k ω ↦ X k ω - c k) :=
  Iff.rfl

@[simp, grind =]
theorem tendstoInProb_iff {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (c : ℕ → ℝ) :
    TendstoInProb P X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω - c k|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Triangular-array boundedness in probability (`X_k = O_P(1)`): for every `ε > 0`, there is
`M > 0` such that eventually `(P k).real {ω | M < |X k ω|} < ε`. -/
def BoundedInProb {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, (P k).real {ω | M < |X k ω|} < ε

theorem boundedInProb_def {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) :
    BoundedInProb P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, (P k).real {ω | M < |X k ω|} < ε :=
  Iff.rfl

@[simp, grind =]
theorem boundedInProb_iff {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) :
    BoundedInProb P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, (P k).real {ω | M < |X k ω|} < ε :=
  Iff.rfl

section ProbCalculus

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  {X Y : ∀ k, Ω k → ℝ}

/-- Tightness for a sequence of real-valued measurable variables upgrades `∀ᶠ k` in
`BoundedInProb` to a uniform bound across all `k : ℕ`. -/
theorem BoundedInProb.forall_lt_of_aemeasurable [∀ k, IsFiniteMeasure (P k)]
    (hX : BoundedInProb P X) (hmeas : ∀ k, AEMeasurable (X k) (P k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, (P k).real {ω | M < |X k ω|} < ε := by
  obtain ⟨M₀, hM₀, hev⟩ := hX ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hfin (k : ℕ) : ∃ M : ℝ, 0 < M ∧ (P k).real {ω | M < |X k ω|} < ε := by
    let A (n : ℕ) : Set (Ω k) := {ω | (n : ℝ) < |X k ω|}
    have hanti : Antitone A := fun m n hmn ω (hω : (n : ℝ) < |X k ω|) ↦
      lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω
    have hinter : (⋂ n : ℕ, A n) = ∅ := by
      ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A,
        Set.mem_ofPred_eq, not_lt]
      exact exists_nat_ge |X k ω|
    have hnull : ∀ n : ℕ, NullMeasurableSet (A n) (P k) := fun n ↦
      nullMeasurableSet_lt aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable (hmeas k))
    have htend : Tendsto (fun n : ℕ ↦ (P k).real (A n)) atTop (𝓝 0) := by
      have hm : Tendsto (fun n : ℕ ↦ (P k) (A n)) atTop (𝓝 ((P k) (⋂ n : ℕ, A n))) :=
        tendsto_measure_iInter_atTop (fun n ↦ hnull n) hanti ⟨0, measure_ne_top (P k) (A 0)⟩
      rw [hinter, measure_empty] at hm
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨((N + 1 : ℕ) : ℝ), by positivity, ?_⟩
    have hsub : {ω | ((N + 1 : ℕ) : ℝ) < |X k ω|} ⊆ A N := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, A] at hω ⊢
      exact lt_trans (by norm_cast; omega) hω
    exact (measureReal_mono hsub).trans_lt (hN N le_rfl)
  choose Mfun _ hMlt using hfin
  let M : ℝ := max M₀ ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ Mfun)
  refine ⟨M, lt_of_lt_of_le hM₀ (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : K ≤ k
  · have hsub : {ω | M < |X k ω|} ⊆ {ω | M₀ < |X k ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hω
    exact (measureReal_mono hsub).trans_lt (hK k hk)
  · have hk' : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hle : Mfun k ≤ M := (Finset.le_sup' Mfun hk').trans (le_max_right _ _)
    have hsub : {ω | M < |X k ω|} ⊆ {ω | Mfun k < |X k ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt hle hω
    exact (measureReal_mono hsub).trans_lt (hMlt k)

/-- The zero array converges in probability to zero. -/
theorem tendstoInProbZero_zero : TendstoInProbZero P (fun _ _ ↦ 0) := by
  intro ε hε
  refine Tendsto.congr (fun k ↦ ?_) tendsto_const_nhds
  have hmt : {ω : Ω k | ε ≤ |(0 : ℝ)|} = ∅ := by ext ω; simp [hε.not_ge]
  rw [hmt, measureReal_empty]

/-- Convergence in probability to zero from strict-inequality tails `P_k({ε < |X_k|}) → 0`. -/
theorem tendstoInProbZero_of_lt [∀ k, IsFiniteMeasure (P k)] (h : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k ↦ (P k).real {ω | ε < |X k ω|}) atTop (𝓝 0)) : TendstoInProbZero P X := by
  intro ε hε
  have hsub (k : ℕ) : {ω | ε ≤ |X k ω|} ⊆ {ω | ε / 2 < |X k ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_lt_of_le (half_lt_self hε) hω
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono (hsub k))
    (h (ε / 2) (half_pos hε))

/-- Adding two `o_P(1)` arrays gives an `o_P(1)` array. -/
theorem TendstoInProbZero.add [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProbZero P X) (hY : TendstoInProbZero P Y) :
    TendstoInProbZero P (fun k ω ↦ X k ω + Y k ω) := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ |X k ω + Y k ω|} ⊆ {ω | ε / 2 ≤ |X k ω|} ∪ {ω | ε / 2 ≤ |Y k ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hboth; linarith [abs_add_le (X k ω) (Y k ω)]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Negating an `o_P(1)` array gives an `o_P(1)` array. -/
theorem TendstoInProbZero.neg (hX : TendstoInProbZero P X) :
    TendstoInProbZero P (fun k ω ↦ -X k ω) := by
  intro ε hε; simpa only [abs_neg] using hX ε hε

/-- Subtracting two `o_P(1)` arrays gives an `o_P(1)` array. -/
theorem TendstoInProbZero.sub [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProbZero P X) (hY : TendstoInProbZero P Y) :
    TendstoInProbZero P (fun k ω ↦ X k ω - Y k ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Scaling an `o_P(1)` array by a constant preserves `o_P(1)`. -/
theorem TendstoInProbZero.const_mul (hX : TendstoInProbZero P X) (c : ℝ) :
    TendstoInProbZero P (fun k ω ↦ c * X k ω) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [zero_mul] using tendstoInProbZero_zero
  · intro ε hε
    simpa only [abs_mul, ← div_le_iff₀' (abs_pos.mpr hc)] using
      hX (ε / |c|) (div_pos hε (abs_pos.mpr hc))

/-- Multiplying an `o_P(1)` array by a bounded deterministic constant dominates `Y` into `o_P(1)`.
-/
theorem TendstoInProbZero.mono_const_mul_le [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProbZero P X) {C : ℝ} (hC : 0 < C)
    (hle : ∀ᶠ k in atTop, ∀ ω, |Y k ω| ≤ C * |X k ω|) : TendstoInProbZero P Y := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX (ε / C) (div_pos hε hC)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with k hk
  have hsub : {ω | ε ≤ |Y k ω|} ⊆ {ω | ε / C ≤ |X k ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_le_iff₀' hC]
    exact hω.trans (hk ω)
  exact measureReal_mono hsub

/-- Any deterministic sequence tending to zero is `o_P(1)`. -/
theorem tendstoInProbZero_of_tendsto_zero {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) : TendstoInProbZero P (fun k _ ↦ c k) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 hε)] with k hk
  have hlt : |c k| < ε := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  have hmt : {ω : Ω k | ε ≤ |c k|} = ∅ := by ext ω; simp [hlt.not_ge]
  rw [hmt, measureReal_empty]

/-- Markov `L¹` criterion: if `∫ |X_k| ∂P_k → 0`, then `X_k = o_P(1)`. -/
theorem TendstoInProbZero.of_integral_abs_tendsto
    (hint : ∀ᶠ k in atTop, Integrable (X k) (P k))
    (htend : Tendsto (fun k ↦ ∫ ω, |X k ω| ∂P k) atTop (𝓝 0)) :
    TendstoInProbZero P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend.const_mul ε⁻¹) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hint] with k hk
  have hmkv := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg (X k ω))
    hk.abs ε
  exact (le_inv_mul_iff₀ hε).mpr hmkv

/-- Markov `L²` criterion: if `∫ X_k^2 ∂P_k → 0`, then `X_k = o_P(1)`. -/
theorem TendstoInProbZero.of_integral_sq_tendsto [∀ k, IsFiniteMeasure (P k)]
    (hint : ∀ᶠ k in atTop, Integrable (fun ω ↦ X k ω ^ 2) (P k))
    (htend : Tendsto (fun k ↦ ∫ ω, X k ω ^ 2 ∂P k) atTop (𝓝 0)) :
    TendstoInProbZero P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend.const_mul (ε ^ 2)⁻¹)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hint] with k hk
  have hmkv := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (X k ω))
    hk (ε ^ 2)
  have hsub : {ω | ε ≤ |X k ω|} ⊆ {ω | ε ^ 2 ≤ X k ω ^ 2} := fun ω hω ↦ by
    simpa only [sq_abs, Set.mem_ofPred_eq] using pow_le_pow_left₀ hε.le hω 2
  exact (measureReal_mono hsub).trans ((le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr hmkv)

/-- Squaring an `o_P(1)` array preserves `o_P(1)`. -/
theorem TendstoInProbZero.sq [∀ k, IsFiniteMeasure (P k)] (hX : TendstoInProbZero P X) :
    TendstoInProbZero P (fun k ω ↦ X k ω ^ 2) := by
  intro ε hε
  have hsub (k : ℕ) : {ω | ε ≤ |X k ω ^ 2|} ⊆ {ω | √ε ≤ |X k ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_pow] at hω ⊢
    nlinarith [Real.sq_sqrt hε.le, sq_nonneg (|X k ω| - √ε), abs_nonneg (X k ω)]
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono (hsub k))
    (hX (√ε) (Real.sqrt_pos.mpr hε))

/-- Every `o_P(1)` array is `O_P(1)`. -/
theorem BoundedInProb.of_tendstoInProbZero [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProbZero P X) : BoundedInProb P X := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [(hX 1 one_pos).eventually (gt_mem_nhds hε)] with k hk
  have hsub : {ω | (1 : ℝ) < |X k ω|} ⊆ {ω | (1 : ℝ) ≤ |X k ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  exact (measureReal_mono hsub).trans_lt hk

/-- A constant sequence bounded in absolute value is `O_P(1)`. -/
theorem boundedInProb_of_eventually_abs_le
    {c : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hc : ∀ᶠ k in atTop, |c k| ≤ C) :
    BoundedInProb P (fun k _ ↦ c k) := by
  intro ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with k hk
  have hmt : {ω : Ω k | C < |c k|} = ∅ := by ext ω; simp [hk.not_gt]
  rw [hmt, measureReal_empty]; exact hε

/-- Markov `L¹` tightness: an array with eventually bounded `L¹` norms is `O_P(1)`. -/
theorem BoundedInProb.of_integral_abs_bdd [∀ k, IsFiniteMeasure (P k)] {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᶠ k in atTop, Integrable (X k) (P k) ∧ ∫ ω, |X k ω| ∂P k ≤ C) :
    BoundedInProb P X := by
  intro ε hε
  let M : ℝ := max 1 ((C + 1) / ε)
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbdd] with k ⟨hk_int, hk_le⟩
  have hmkv := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg (X k ω))
    hk_int.abs M
  have hsub : {ω | M < |X k ω|} ⊆ {ω | M ≤ |X k ω|} := fun ω h ↦ by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have hreal : (P k).real {ω | M < |X k ω|} ≤ C / M :=
    (measureReal_mono hsub).trans ((le_div_iff₀' hM).mpr (hmkv.trans hk_le))
  have hCM : C / M < ε := by
    rw [div_lt_iff₀ hM]
    calc C < C + 1 := lt_add_one C
      _ = ((C + 1) / ε) * ε := by field_simp [hε.ne']
      _ ≤ M * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
      _ = ε * M := mul_comm M ε
  exact hreal.trans_lt hCM

/-- Tightness from convergence in distribution on `ℝ`: any array converging in distribution to a
probability variable is `O_P(1)`. -/
theorem BoundedInProb.of_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [∀ k, IsProbabilityMeasure (P k)]
    {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z P P') : BoundedInProb P X := by
  intro ε hε
  let A (n : ℕ) : Set ℝ := {x : ℝ | (n : ℝ) ≤ |x|}
  have hanti : Antitone A := fun m n hmn x hx ↦ by
    simp only [Set.mem_ofPred_eq, A] at hx ⊢
    exact le_trans (Nat.cast_le.mpr hmn) hx
  have hinter : (⋂ n : ℕ, A n) = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, Set.mem_ofPred_eq,
      not_le]
    exact exists_nat_gt |x|
  have htend_tail : Tendsto (fun n : ℕ ↦ (P'.map Z).real (A n)) atTop (𝓝 0) := by
    have hmeas : ∀ n : ℕ, NullMeasurableSet (A n) (P'.map Z) := fun n ↦
      (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet
    have hm := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top (P'.map Z) (A 0)⟩
    rw [hinter, measure_empty] at hm
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_tail.eventually (gt_mem_nhds (half_pos hε)))
  let g : BoundedContinuousFunction ℝ ℝ :=
    { toFun := fun x ↦ max 0 (min 1 (|x| - (N : ℝ)))
      continuous_toFun := by fun_prop
      map_bounded' := ⟨1, fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (|x| - N)) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (|x| - N)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (|y| - N)) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (|y| - N)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith⟩ }
  have hg_lim : Tendsto (fun k ↦ ∫ ω, g (X k ω) ∂P k) atTop (𝓝 (∫ ω', g (Z ω') ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hXZ.forall_aemeasurable hXZ.aemeasurable_limit).mp hXZ g
  have hlim_le : ∫ ω', g (Z ω') ∂P' < ε / 2 := by
    have hpm : IsProbabilityMeasure (P'.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hXZ.aemeasurable_limit).mpr inferInstance
    have h1 : ∀ x : ℝ, g x ≤ (A N).indicator (1 : ℝ → ℝ) x := fun x ↦ by
      simp only [g, BoundedContinuousFunction.coe_mk, A, Set.indicator_apply, Set.mem_ofPred_eq,
        Pi.one_apply]
      split_ifs with h
      · exact max_le zero_le_one (min_le_left _ _)
      · have hneg : |x| - (N : ℝ) ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
        exact max_le le_rfl (min_le_of_right_le hneg)
    have hint_ind : Integrable ((A N).indicator (1 : ℝ → ℝ)) (P'.map Z) :=
      (integrable_const 1).indicator (measurableSet_le measurable_const continuous_abs.measurable)
    have hg_int : Integrable g (P'.map Z) := g.integrable (μ := P'.map Z)
    have hle := integral_mono hg_int hint_ind h1
    rw [integral_indicator_one (measurableSet_le measurable_const continuous_abs.measurable)] at hle
    rw [← integral_map hXZ.aemeasurable_limit g.continuous.aestronglyMeasurable]
    exact hle.trans_lt (hN N le_rfl)
  refine ⟨((N + 1 : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hg_lim.eventually (gt_mem_nhds (by linarith : ∫ ω', g (Z ω') ∂P' < ε))]
    with k hk
  let B : Set ℝ := {x : ℝ | ((N + 1 : ℕ) : ℝ) < |x|}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const continuous_abs.measurable
  have hpush : (P k).real {ω | ((N + 1 : ℕ) : ℝ) < |X k ω|} = ((P k).map (X k)).real B := by
    rw [Measure.real, Measure.real, Measure.map_apply₀ (hXZ.forall_aemeasurable k)
      hB_meas.nullMeasurableSet]; rfl
  have hle_g : ((P k).map (X k)).real B ≤ ∫ ω, g (X k ω) ∂P k := by
    have hpmk : IsProbabilityMeasure ((P k).map (X k)) :=
      (Measure.isProbabilityMeasure_map_iff (hXZ.forall_aemeasurable k)).mpr inferInstance
    have hint_ind : Integrable (B.indicator (1 : ℝ → ℝ)) ((P k).map (X k)) :=
      (integrable_const 1).indicator hB_meas
    have h1 : ∀ x : ℝ, B.indicator (1 : ℝ → ℝ) x ≤ g x := fun x ↦ by
      simp only [B, g, BoundedContinuousFunction.coe_mk, Set.indicator_apply, Set.mem_ofPred_eq,
        Pi.one_apply]
      split_ifs with h
      · have hge : (1 : ℝ) ≤ |x| - (N : ℝ) := by push_cast at h; linarith
        exact le_max_of_le_right (le_min le_rfl hge)
      · exact le_max_left _ _
    have hg_int : Integrable g ((P k).map (X k)) := g.integrable (μ := (P k).map (X k))
    have hm := integral_mono hint_ind hg_int h1
    rw [integral_indicator_one hB_meas] at hm
    rwa [← integral_map (hXZ.forall_aemeasurable k) g.continuous.aestronglyMeasurable]
  exact (hpush.symm ▸ hle_g).trans_lt hk

/-- Adding two `O_P(1)` arrays produces an `O_P(1)` array. -/
theorem BoundedInProb.add [∀ k, IsFiniteMeasure (P k)]
    (hX : BoundedInProb P X) (hY : BoundedInProb P Y) :
    BoundedInProb P (fun k ω ↦ X k ω + Y k ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev₁, hev₂] with k hk₁ hk₂
  have hsub : {ω | M₁ + M₂ < |X k ω + Y k ω|} ⊆
      {ω | M₁ < |X k ω|} ∪ {ω | M₂ < |Y k ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hboth; linarith [abs_add_le (X k ω) (Y k ω)]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Multiplying two `O_P(1)` arrays produces an `O_P(1)` array. -/
theorem BoundedInProb.mul [∀ k, IsFiniteMeasure (P k)]
    (hX : BoundedInProb P X) (hY : BoundedInProb P Y) :
    BoundedInProb P (fun k ω ↦ X k ω * Y k ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev₁, hev₂] with k hk₁ hk₂
  have hsub : {ω | M₁ * M₂ < |X k ω * Y k ω|} ⊆
      {ω | M₁ < |X k ω|} ∪ {ω | M₂ < |Y k ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union, abs_mul] at hω ⊢
    by_contra! hboth
    have hmul : |X k ω| * |Y k ω| ≤ M₁ * M₂ :=
      mul_le_mul hboth.1 hboth.2 (abs_nonneg _) hM₁.le
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Product of `o_P(1)` and `O_P(1)` arrays is `o_P(1)`. -/
theorem TendstoInProbZero.mul_boundedInProb [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProbZero P X) (hY : BoundedInProb P Y) :
    TendstoInProbZero P (fun k ω ↦ X k ω * Y k ω) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM, hevY⟩ := hY (δ / 2) (half_pos hδ)
  have hevX := (hX (ε / M) (div_pos hε hM)).eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hevX.and hevY)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub : {ω | ε ≤ |X k ω * Y k ω|} ⊆
      {ω | ε / M ≤ |X k ω|} ∪ {ω | M < |Y k ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union, abs_mul] at hω ⊢
    by_contra! hboth
    have hmul : |X k ω| * |Y k ω| < ε := by
      calc |X k ω| * |Y k ω| ≤ |X k ω| * M := mul_le_mul_of_nonneg_left hboth.2 (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hboth.1 hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    linarith
  have hle : (P k).real {ω | ε ≤ |X k ω * Y k ω|} < δ :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt
      (by linarith [(hK k hk).1, (hK k hk).2])
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hle

/-- Product of `O_P(1)` and `o_P(1)` arrays is `o_P(1)`. -/
theorem BoundedInProb.mul_tendstoInProbZero [∀ k, IsFiniteMeasure (P k)]
    (hX : BoundedInProb P X) (hY : TendstoInProbZero P Y) :
    TendstoInProbZero P (fun k ω ↦ X k ω * Y k ω) := by
  simpa only [mul_comm] using hY.mul_boundedInProb hX

/-- Ratio of `O_P(1)` and `1 + o_P(1)`: if `X_k - c_k = o_P(1)` (with `X_k = O_P(1)`) and
`Y_k - 1 = o_P(1)`, then `X_k / Y_k - X_k = o_P(1)`. -/
theorem BoundedInProb.div_sub_self_of_tendsto_one [∀ k, IsFiniteMeasure (P k)]
    (hX : BoundedInProb P X) (hY : TendstoInProbZero P (fun k ω ↦ Y k ω - 1)) :
    TendstoInProbZero P (fun k ω ↦ X k ω / Y k ω - X k ω) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM, hevX⟩ := hX (δ / 2) (half_pos hδ)
  let η : ℝ := min (1 / 2) (ε / (2 * M))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hevY := (hY η hη).eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hevX.and hevY)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsub : {ω | ε ≤ |X k ω / Y k ω - X k ω|} ⊆
      {ω | M < |X k ω|} ∪ {ω | η ≤ |Y k ω - 1|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hboth
    have hXle : |X k ω| ≤ M := hboth.1
    have hYlt : |Y k ω - 1| < η := hboth.2
    have hYhalf : 1 / 2 < Y k ω := by linarith [(abs_lt.mp (hYlt.trans_le (min_le_left _ _))).1]
    have hYne : Y k ω ≠ 0 := by linarith
    have heq : X k ω / Y k ω - X k ω = X k ω * (1 - Y k ω) / Y k ω := by
      field_simp [hYne]
    rw [heq, abs_div, abs_mul, abs_sub_comm 1 (Y k ω), abs_of_pos (by linarith : 0 < Y k ω)] at hω
    have hstrict : |X k ω| * |Y k ω - 1| < M * (ε / (2 * M)) := by
      calc |X k ω| * |Y k ω - 1| ≤ M * |Y k ω - 1| :=
            mul_le_mul_of_nonneg_right hXle (abs_nonneg _)
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hYlt.trans_le (min_le_right _ _)) hM
    have hdiv2 : |X k ω| * |Y k ω - 1| / Y k ω < ε := by
      calc |X k ω| * |Y k ω - 1| / Y k ω < (M * (ε / (2 * M))) / Y k ω :=
            div_lt_div_of_pos_right hstrict (by linarith)
        _ ≤ (M * (ε / (2 * M))) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hYhalf.le
        _ = ε := by field_simp [hM.ne']
    linarith
  have hle : (P k).real {ω | ε ≤ |X k ω / Y k ω - X k ω|} < δ :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt
      (by linarith [(hK k hk).1, (hK k hk).2])
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hle

/-- If `Y_k →_P 1`, then `√(Y_k) →_P 1` unconditionally on `ℝ`. -/
theorem TendstoInProbZero.sqrt_one [∀ k, IsFiniteMeasure (P k)]
    (hY : TendstoInProbZero P (fun k ω ↦ Y k ω - 1)) :
    TendstoInProbZero P (fun k ω ↦ √(Y k ω) - 1) := by
  refine hY.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  rw [one_mul]
  rcases le_or_gt (Y k ω) 0 with hy | hy
  · rw [Real.sqrt_eq_zero'.mpr hy, zero_sub, abs_neg, abs_one, abs_of_nonpos (by linarith)]
    linarith
  · have hpos : 1 ≤ √(Y k ω) + 1 := by linarith [Real.sqrt_nonneg (Y k ω)]
    have hid : (√(Y k ω) - 1) * (√(Y k ω) + 1) = Y k ω - 1 := by
      nlinarith [Real.sq_sqrt hy.le]
    have habs : |√(Y k ω) - 1| * (√(Y k ω) + 1) = |Y k ω - 1| := by
      rw [← abs_of_pos (by linarith : 0 < √(Y k ω) + 1), ← abs_mul, hid]
    nlinarith [abs_nonneg (√(Y k ω) - 1)]

/-- Additive Slutsky theorem across varying probability spaces: if `X_k ⇒ Z` and `Y_k = o_P(1)`,
then `X_k + Y_k ⇒ Z`. -/
theorem tendstoInDistribution_add_of_tendstoInProbZero
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [∀ k, IsProbabilityMeasure (P k)] {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z P P')
    (hY_meas : ∀ k, AEMeasurable (Y k) (P k)) (hY : TendstoInProbZero P Y) :
    TendstoInDistribution (fun k ω ↦ X k ω + Y k ω) atTop Z P P' := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hXZ
    (fun k ↦ (hXZ.forall_aemeasurable k).add (hY_meas k)) fun ε hε ↦ ?_
  simpa only [Real.dist_eq, add_sub_cancel_left] using hY ε hε

/-- Studentized Gaussian Slutsky theorem when `X_k / σ_k ⇒ Z ~ N(0, 1)` and `s_k / σ_k →_P 1`
with `σ_k ≠ 0` eventually. -/
theorem tendstoInDistribution_div_of_ratio_tendsto_one
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [∀ k, IsProbabilityMeasure (P k)] {Z : Ω' → ℝ} {s : ∀ k, Ω k → ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ᶠ k in atTop, σ k ≠ 0) (hX_meas : ∀ k, AEMeasurable (X k) (P k))
    (hXZ : TendstoInDistribution (fun k ω ↦ X k ω / σ k) atTop Z P P')
    (hs_meas : ∀ k, AEMeasurable (s k) (P k))
    (hs_ratio : TendstoInProbZero P (fun k ω ↦ s k ω / σ k - 1)) :
    TendstoInDistribution (fun k ω ↦ X k ω / s k ω) atTop Z P P' := by
  have hinv := (hXZ.div_of_tendsto_measure_abs_sub_ge one_ne_zero
    (fun k ↦ (hs_meas k).div_const (σ k)) fun ε hε ↦ by
      simpa only [Real.dist_eq] using hs_ratio ε hε)
  have hdiv_meas : ∀ k, AEMeasurable (fun ω ↦ X k ω / s k ω) (P k) :=
    fun k ↦ (hX_meas k).div (hs_meas k)
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hdiv_meas hXZ.aemeasurable_limit).mpr fun f ↦ ?_
  have hf_lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hinv.forall_aemeasurable hinv.aemeasurable_limit).mp hinv f
  simp only [div_one] at hf_lim
  refine hf_lim.congr' ?_
  filter_upwards [hσ] with k hk
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact congrArg f (by field_simp [hk])

end ProbCalculus

end AsymptoticProbability

/-! ### 2. Matrix, Correlation, and Hadamard Trace Bounds -/

section MatrixAndCorrelationBounds

variable {p : ℕ}

/-- Every `(p, p)` correlation matrix has `p ≤ ‖R‖₄⁴`. -/
theorem card_le_matEntryL4Pow_corrMatrix (S : Matrix (Fin p) (Fin p) ℝ) :
    (p : ℝ) ≤ matEntryL4Pow (corrMatrix S) := by
  rw [matEntryL4Pow_def]
  calc (p : ℝ) = ∑ j : Fin p, (1 : ℝ) := by simp
    _ = ∑ j : Fin p, corrMatrix S j j ^ 4 := Finset.sum_congr rfl fun j _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, corrMatrix_diag_sq, one_pow]
    _ ≤ ∑ j : Fin p, ∑ k : Fin p, corrMatrix S j k ^ 4 :=
        Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (f := fun k ↦ corrMatrix S j k ^ 4)
          (fun k _ ↦ by positivity) (Finset.mem_univ j)

/-- Cauchy–Schwarz bound `‖A‖₂⁴ ≤ p² ‖A‖₄⁴` on entrywise matrix norms. -/
theorem matEntryL2Sq_sq_le_card_sq_mul_matEntryL4Pow (A : Matrix (Fin p) (Fin p) ℝ) :
    matEntryL2Sq A ^ 2 ≤ (p : ℝ) ^ 2 * matEntryL4Pow A := by
  rw [matEntryL2Sq_def, matEntryL4Pow_def, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
    (fun _ ↦ (1 : ℝ)) (fun jk ↦ A jk.1 jk.2 ^ 2)
  have h1 : (∑ _x : Fin p × Fin p, (1 : ℝ) ^ 2) = (p : ℝ) ^ 2 := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have h2 : (∑ x : Fin p × Fin p, (1 : ℝ) * A x.1 x.2 ^ 2) =
      ∑ x : Fin p × Fin p, A x.1 x.2 ^ 2 := by simp
  have h3 : (∑ x : Fin p × Fin p, (A x.1 x.2 ^ 2) ^ 2) = ∑ x : Fin p × Fin p, A x.1 x.2 ^ 4 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  rwa [h1, h2, h3] at hcs

/-- Correlation-matrix bound `‖R‖₂² ≤ √p ‖R‖₄⁴`. -/
theorem matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow (S : Matrix (Fin p) (Fin p) ℝ) :
    matEntryL2Sq (corrMatrix S) ≤ √(p : ℝ) * matEntryL4Pow (corrMatrix S) := by
  set R := corrMatrix S
  have h1 : matEntryL2Sq R ≤ (p : ℝ) * √(matEntryL4Pow R) := by
    have hsq : matEntryL2Sq R ≤ √((p : ℝ) ^ 2 * matEntryL4Pow R) :=
      Real.le_sqrt_of_sq_le (matEntryL2Sq_sq_le_card_sq_mul_matEntryL4Pow R)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg p)] at hsq
  have hp_le : √(p : ℝ) ≤ √(matEntryL4Pow R) :=
    Real.sqrt_le_sqrt (card_le_matEntryL4Pow_corrMatrix S)
  calc matEntryL2Sq R ≤ √(p : ℝ) * √(p : ℝ) * √(matEntryL4Pow R) := by
        simpa only [Real.mul_self_sqrt (Nat.cast_nonneg p)] using h1
    _ ≤ √(p : ℝ) * √(matEntryL4Pow R) * √(matEntryL4Pow R) := by
        gcongr
    _ = √(p : ℝ) * matEntryL4Pow R := by
        rw [mul_assoc, Real.mul_self_sqrt (matEntryL4Pow_nonneg R)]

/-- Entrywise `ℓ²` bound `‖R‖₂² ≤ p²` when `S` is PSD with positive diagonal entries. -/
theorem matEntryL2Sq_corrMatrix_le_card_sq {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, 0 < S j j) : matEntryL2Sq (corrMatrix S) ≤ (p : ℝ) ^ 2 := by
  rw [matEntryL2Sq_def]
  calc ∑ j : Fin p, ∑ k : Fin p, corrMatrix S j k ^ 2
      ≤ ∑ _j : Fin p, ∑ _k : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_corrMatrix_le_one hS hdiag j k) 2).trans_eq
            (one_pow 2)
    _ = (p : ℝ) ^ 2 := by simp [sq]

/-- Unconditional lower bound `8 / 3 ≤ σ_{n,1}²` whenever `0 < p`. -/
theorem eight_div_three_le_sigmaSq1 (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ) :
    (8 : ℝ) / 3 ≤ sigmaSq1 S := by
  rw [sigmaSq1_def]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [card_le_matEntryL4Pow_corrMatrix S]

/-- For positive semidefinite `S` with positive diagonal entries and `0 < p`, `ν₁, ν₂, ν₄ > 0`. -/
theorem nu_pos_of_diag_pos (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, 0 < S j j) : 0 < nu S 1 ∧ 0 < nu S 2 ∧ 0 < nu S 4 := by
  let j₀ : Fin p := ⟨0, hp⟩
  have hnu1 : 0 < nu S 1 := by
    rw [nu_one, Matrix.trace]
    exact Finset.sum_pos' (fun j _ ↦ (hdiag j).le) ⟨j₀, Finset.mem_univ j₀, hdiag j₀⟩
  have hnu2 : 0 < nu S 2 := by
    rw [nu_two_eq_matEntryL2Sq hS.isHermitian.isSymm, matEntryL2Sq_def]
    refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (hdiag j₀)⟩⟩
  have hnu4 : 0 < nu S 4 := by
    have h4 : nu S 4 = matEntryL2Sq (S ^ 2) := by
      rw [nu_def, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← nu_def,
        nu_two_eq_matEntryL2Sq ((hS.pow 2).isHermitian.isSymm)]
    rw [h4, matEntryL2Sq_def]
    have hS2 : (S ^ 2).PosSemidef := hS.pow 2
    have htr2 : 0 < (S ^ 2).trace := by simpa only [nu_def] using hnu2
    have hex : ∃ j : Fin p, 0 < (S ^ 2) j j := by
      by_contra! hall
      have hle : (S ^ 2).trace ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j₁, hj₁⟩ := hex
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨j₁, Finset.mem_univ j₁, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₁, Finset.mem_univ j₁, sq_pos_of_pos hj₁⟩⟩
  exact ⟨hnu1, hnu2, hnu4⟩

/-- For PSD `S`, `ν₂ ≤ ν₁²`. -/
theorem nu_two_le_nu_one_sq {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    nu S 2 ≤ nu S 1 ^ 2 := by
  simpa only [nu_def, pow_one, sq] using hS.trace_mul_self_le_trace_sq

/-- For PSD `S`, `ν₄ ≤ ν₂²`. -/
theorem nu_four_le_nu_two_sq {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    nu S 4 ≤ nu S 2 ^ 2 := by
  have h4 : nu S 4 = ((S * S) * (S * S)).trace := by
    rw [nu_def, show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
  have h2 : nu S 2 = (S * S).trace := by rw [nu_def, pow_two]
  rw [h4, h2]
  have hS2 : (S * S).PosSemidef := by simpa only [← pow_two] using hS.pow 2
  exact hS2.trace_mul_self_le_trace_sq

/-- For PSD `S`, `ν₃ ≤ √(ν₂) * ν₂` (and `ν₃² ≤ ν₂³`). -/
theorem nu_three_le_sqrt_nu_two_mul_nu_two {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    nu S 3 ≤ √(nu S 2) * nu S 2 := by
  open scoped Matrix.Norms.L2Operator in
  have h3 : nu S 3 = (S * (S * S)).trace := by
    rw [nu_def, show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, pow_two]
  have h2 : nu S 2 = (S * S).trace := by rw [nu_def, pow_two]
  have hS2 : (S * S).PosSemidef := by simpa only [← pow_two] using hS.pow 2
  rw [h3, h2]
  calc (S * (S * S)).trace ≤ ‖S‖ * (S * S).trace := hS.trace_mul_le_l2_opNorm_mul_trace hS2
    _ ≤ √((S * S).trace) * (S * S).trace :=
        mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hS.l2_opNorm_sq_le_trace_sq)
          hS2.trace_nonneg

/-- For PSD `S`, `ν₁² ≤ p * ν₂`. -/
theorem nu_one_sq_le_card_mul_nu_two {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    nu S 1 ^ 2 ≤ (p : ℝ) * nu S 2 := by
  rw [nu_one, nu_def, pow_two S]
  calc S.trace ^ 2 ≤ (S.rank : ℝ) * (S * S).trace := hS.sq_trace_le_rank_mul_trace_sq
    _ ≤ (p : ℝ) * (S * S).trace := by
        have hrank : S.rank ≤ p := by simpa using S.rank_le_card_height
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrank)
          (by simpa only [← pow_two] using (hS.pow 2).trace_nonneg)

/-- Stable rank bounds `1 ≤ r(S) ≤ p` for PSD `S` with positive diagonal entries and `0 < p`. -/
theorem one_le_stableRank_and_le_card (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) :
    1 ≤ stableRank S ∧ stableRank S ≤ p := by
  have hnu2 : 0 < nu S 2 := (nu_pos_of_diag_pos hp hS hdiag).2.1
  rw [stableRank_def, divOne_of_ne_zero hnu2.ne']
  exact ⟨(one_le_div hnu2).mpr (nu_two_le_nu_one_sq hS),
    (div_le_iff₀ hnu2).mpr (by simpa only [mul_comm] using nu_one_sq_le_card_mul_nu_two hS)⟩

/-- For symmetric matrices `A, B`, `|(A * B).trace| ≤ √(matEntryL2Sq A) * √(matEntryL2Sq B)`. -/
theorem abs_trace_mul_le_sqrt_matEntryL2Sq {A B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) : |(A * B).trace| ≤ √(matEntryL2Sq A) * √(matEntryL2Sq B) := by
  have htr : (A * B).trace = ∑ jk : Fin p × Fin p, A jk.1 jk.2 * B jk.1 jk.2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hB.apply k j]
  rw [htr]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
    (fun jk ↦ A jk.1 jk.2) (fun jk ↦ B jk.1 jk.2)
  have hA : ∑ jk : Fin p × Fin p, A jk.1 jk.2 ^ 2 = matEntryL2Sq A := by
    rw [matEntryL2Sq_def, ← Fintype.sum_prod_type']
  have hB' : ∑ jk : Fin p × Fin p, B jk.1 jk.2 ^ 2 = matEntryL2Sq B := by
    rw [matEntryL2Sq_def, ← Fintype.sum_prod_type']
  rw [hA, hB'] at hcs
  rw [← Real.sqrt_sq_eq_abs]
  calc √((∑ jk : Fin p × Fin p, A jk.1 jk.2 * B jk.1 jk.2) ^ 2)
      ≤ √(matEntryL2Sq A * matEntryL2Sq B) := Real.sqrt_le_sqrt hcs
    _ = √(matEntryL2Sq A) * √(matEntryL2Sq B) := Real.sqrt_mul (matEntryL2Sq_nonneg A) _

/-- For PSD `M`, the quadratic form on the all-ones vector satisfies `1ᵀ M 1 ≤ p * tr(M)`. -/
theorem ones_dotProduct_mulVec_le_card_mul_trace {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) :
    ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))) ≤ (p : ℝ) * M.trace := by
  open scoped Matrix.Norms.L2Operator in
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hdot :
      ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))) = ⟪v, M.toEuclideanLin v⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, mulVec, v, mul_one, one_mul]
  have hv_sq : ‖v‖ ^ 2 = p := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v]
  calc ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))) = ⟪v, M.toEuclideanLin v⟫_ℝ := hdot
    _ ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖M‖ := by ring
    _ = (p : ℝ) * ‖M‖ := by rw [hv_sq]
    _ ≤ (p : ℝ) * M.trace := mul_le_mul_of_nonneg_left hM.l2_opNorm_le_trace (Nat.cast_nonneg p)

/-- Hadamard cube-trace bound for symmetric PSD `R`:
`tr((R ⊙ R) ^ 3) ≤ √(‖R‖₄⁴) * ‖R‖₄⁴`. -/
theorem trace_hadamard_sq_cube_le {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosSemidef) :
    ((R ⊙ R) ^ 3).trace ≤ √(matEntryL4Pow R) * matEntryL4Pow R := by
  let A := R ⊙ R
  have hA : A.PosSemidef := hR.hadamard hR
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hL2 : matEntryL2Sq A = matEntryL4Pow R := by
    rw [matEntryL2Sq_def, matEntryL4Pow_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [A, Matrix.hadamard_apply]; ring
  have hA2_symm : (A ^ 2).IsSymm := (hA.pow 2).isHermitian.isSymm
  have hA2_l2 : matEntryL2Sq (A ^ 2) ≤ matEntryL4Pow R ^ 2 := by
    rw [← nu_two_eq_matEntryL2Sq hA2_symm, nu_def, ← pow_mul, show 2 * 2 = 4 by rfl]
    calc (A ^ 4).trace = ((A ^ 2) * (A ^ 2)).trace := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
      _ ≤ (A ^ 2).trace ^ 2 := (hA.pow 2).trace_mul_self_le_trace_sq
      _ = matEntryL4Pow R ^ 2 := by
          rw [← nu_def, nu_two_eq_matEntryL2Sq hA_symm, hL2]
  calc (A ^ 3).trace = (A * A ^ 2).trace := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
    _ ≤ |(A * A ^ 2).trace| := le_abs_self _
    _ ≤ √(matEntryL2Sq A) * √(matEntryL2Sq (A ^ 2)) := abs_trace_mul_le_sqrt_matEntryL2Sq hA2_symm
    _ ≤ √(matEntryL4Pow R) * √(matEntryL4Pow R ^ 2) := by
        rw [hL2]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA2_l2) (Real.sqrt_nonneg _)
    _ = √(matEntryL4Pow R) * matEntryL4Pow R := by rw [Real.sqrt_sq (matEntryL4Pow_nonneg R)]

/-- Hadamard fourth-power trace bound for symmetric `R`: `tr((R ⊙ R) ^ 4) ≤ (‖R‖₄⁴)²`. -/
theorem trace_hadamard_sq_four_le {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosSemidef) :
    ((R ⊙ R) ^ 4).trace ≤ matEntryL4Pow R ^ 2 := by
  let A := R ⊙ R
  have hA : A.PosSemidef := hR.hadamard hR
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hL2 : matEntryL2Sq A = matEntryL4Pow R := by
    rw [matEntryL2Sq_def, matEntryL4Pow_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [A, Matrix.hadamard_apply]; ring
  calc (A ^ 4).trace = ((A * A) * (A * A)).trace := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    _ ≤ (A * A).trace ^ 2 := by
        simpa only [← pow_two] using (hA.pow 2).trace_mul_self_le_trace_sq
    _ = matEntryL4Pow R ^ 2 := by
        rw [← pow_two, ← nu_def, nu_two_eq_matEntryL2Sq hA_symm, hL2]

/-- Mixed Hadamard trace bound `|tr((R ⊙ R) (R ⊙ R²) (R ⊙ R))| ≤ ‖R‖₄⁴ ‖R‖₂²` for PSD `R` with
unit diagonal entries. -/
theorem abs_trace_hadamard_sq_mul_hadamard_mul_self_le {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ j, R j j = 1) :
    |((R ⊙ R) * (R ⊙ (R * R)) * (R ⊙ R)).trace| ≤ matEntryL4Pow R * matEntryL2Sq R := by
  open scoped Matrix.Norms.L2Operator in
  let A := R ⊙ R
  let B := R ⊙ (R * R)
  have hA : A.PosSemidef := hR.hadamard hR
  have hA2 : (A * A).PosSemidef := by simpa only [← pow_two] using hA.pow 2
  have hR2 : (R * R).PosSemidef := by simpa only [← pow_two] using hR.pow 2
  have hB : B.PosSemidef := hR.hadamard hR2
  have hnonneg : 0 ≤ (A * B * A).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (A * A) B]
    exact hB.trace_mul_nonneg hA2
  have hB_tr : B.trace = matEntryL2Sq R := by
    rw [← nu_two_eq_matEntryL2Sq hR.isHermitian.isSymm, nu_def, pow_two, Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [B, Matrix.hadamard_apply, hdiag j]
  have hA2_tr : (A * A).trace = matEntryL4Pow R := by
    rw [← pow_two, ← nu_def, nu_two_eq_matEntryL2Sq hA.isHermitian.isSymm,
      matEntryL2Sq_def, matEntryL4Pow_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [A, Matrix.hadamard_apply]; ring
  rw [abs_of_nonneg hnonneg, Matrix.trace_mul_cycle, Matrix.trace_mul_comm (A * A) B]
  calc (B * (A * A)).trace ≤ ‖B‖ * (A * A).trace := hB.trace_mul_le_l2_opNorm_mul_trace hA2
    _ ≤ B.trace * (A * A).trace := mul_le_mul_of_nonneg_right hB.l2_opNorm_le_trace hA2.trace_nonneg
    _ = matEntryL4Pow R * matEntryL2Sq R := by rw [hB_tr, hA2_tr, mul_comm]

end MatrixAndCorrelationBounds

/-! ### 3. Elliptical Bridge and Polar Factorization Master Theorem -/

section EllipticalBridgeAndPolar

/-- Spherical generator measure `Q = P.map (ξ * u)` on `EuclideanSpace ℝ (Fin p)`. -/
def sphericalGen {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) (ξ : Ω → ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  P.map (fun ω ↦ ξ ω • (u ω : EuclideanSpace ℝ (Fin p)))

theorem sphericalGen_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) (ξ : Ω → ℝ) :
    sphericalGen P u ξ = P.map (fun ω ↦ ξ ω • (u ω : EuclideanSpace ℝ (Fin p))) := rfl

/-- The spherical generator `(ξ * u)` of independent `u ~ uniformSphereMeasure` and `ξ` is
spherically symmetric (`PaperLib.Probability.Distributions.Elliptical`). -/
theorem isSphericallySymmetric_sphericalGen {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hind : IndepFun u ξ P) :
    IsSphericallySymmetric (sphericalGen P u ξ) := by
  intro U
  let E := EuclideanSpace ℝ (Fin p)
  let g : Metric.sphere (0 : E) 1 × ℝ → E := fun q ↦ q.2 • (q.1 : E)
  have hg : Measurable g :=
    measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
  have hmap_prod : P.map (fun ω ↦ (u ω, ξ ω)) =
      (TauCeti.Probability.uniformSphereMeasure E).prod (P.map ξ) := by
    rw [hind.map_prod_eq_prod_map_map hu.aemeasurable hξ, hu.map_eq]
  have hgen : sphericalGen P u ξ =
      ((TauCeti.Probability.uniformSphereMeasure E).prod (P.map ξ)).map g := by
    rw [sphericalGen_def, ← hmap_prod,
      hg.aemeasurable.map_map_of_aemeasurable (hu.aemeasurable.prodMk hξ)]; rfl
  let Usph : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hUsph_meas : Measurable Usph := U.continuous.measurable.subtype_map _
  have hcomp : (U : E → E) ∘ g = g ∘ Prod.map Usph id := by
    funext q; simp [g, Usph, map_smul]
  have : SFinite (P.map ξ) := inferInstance
  have : SFinite (TauCeti.Probability.uniformSphereMeasure E) := inferInstance
  rw [hgen, Measure.map_map U.continuous.measurable hg, hcomp,
    ← Measure.map_map hg (hUsph_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hUsph_meas measurable_id,
    U.map_uniformSphereMeasure, Measure.map_id]

/-- Canonical `PaperLib` elliptical representation: `obs ~ IsEllipticalWith 0 √S Q`. -/
theorem isEllipticalWith_ellipticalObs {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Matrix (Fin p) (Fin p) ℝ)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hind : IndepFun u ξ P) :
    IsEllipticalWith 0 (CFC.sqrt S) (sphericalGen P u ξ)
      (P.map fun ω ↦ ellipticalObs S (ξ ω) (u ω)) := by
  refine ⟨isSphericallySymmetric_sphericalGen hu hξ hind, ?_⟩
  have hsm_meas : AEMeasurable (fun ω ↦ ξ ω • (u ω : EuclideanSpace ℝ (Fin p))) P :=
    hξ.smul (continuous_subtype_val.measurable.comp_aemeasurable hu.aemeasurable)
  rw [sphericalGen_def,
    (measurable_ellipticalTransform 0 (CFC.sqrt S)).aemeasurable.map_map_of_aemeasurable hsm_meas]
  congr 1; funext ω
  simp only [Function.comp_apply, ellipticalTransform_apply, map_smul, add_zero, ellipticalObs_def]

/-- Pushforward law of `ellipticalObs S ξ u` satisfies `ProbabilityTheory.IsEllipticallySymmetric`.
-/
theorem isEllipticallySymmetric_ellipticalObs {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Matrix (Fin p) (Fin p) ℝ)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hind : IndepFun u ξ P) :
    IsEllipticallySymmetric (P.map fun ω ↦ ellipticalObs S (ξ ω) (u ω)) := by
  have hsm_meas : AEMeasurable (fun ω ↦ ξ ω • (u ω : EuclideanSpace ℝ (Fin p))) P :=
    hξ.smul (continuous_subtype_val.measurable.comp_aemeasurable hu.aemeasurable)
  have : IsProbabilityMeasure (sphericalGen P u ξ) :=
    (Measure.isProbabilityMeasure_map_iff hsm_meas).mpr inferInstance
  exact ⟨0, CFC.sqrt S, sphericalGen P u ξ, inferInstance,
    isEllipticalWith_ellipticalObs S hu hξ hind⟩

/-- Closed-form even norm moment of a standard normal vector in `ℝ^p` (`0 < p`):
`E[‖z‖^(2m)] = ∏_{l=0}^{m-1} (p + 2l)`. -/
theorem integral_norm_pow_two_mul_stdGaussian {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) =
      ∏ l ∈ Finset.range m, ((p : ℝ) + 2 * (l : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq E
  have hdim : (Module.finrank ℝ E : ℝ) = p := by simp [E]
  rw [hdim] at hmap
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmeas : AEMeasurable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) := (by fun_prop)
  have hint_eq : ∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E =
      ∫ t : ℝ, t ^ (m : ℝ) ∂TauCeti.Probability.chiSquaredMeasure p := by
    have hpow : (fun z : E ↦ ‖z‖ ^ (2 * m)) = fun z : E ↦ (‖z‖ ^ 2) ^ m := by
      ext z; rw [pow_mul]
    have hchi_eq : ∫ t : ℝ, t ^ (m : ℝ) ∂TauCeti.Probability.chiSquaredMeasure p =
        ∫ t : ℝ, t ^ m ∂TauCeti.Probability.chiSquaredMeasure p := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure p] with t ht
      rw [Real.rpow_natCast]
    rw [hpow, hchi_eq, ← hmap, integral_map hmeas (by fun_prop)]
  rw [hint_eq, TauCeti.Probability.integral_rpow_chiSquaredMeasure hp_real (by linarith)]
  have hgamma_ne : Real.Gamma ((p : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos hp_real)).ne'
  rw [div_eq_iff hgamma_ne]
  clear hint_eq
  induction m with
  | zero => simp
  | succ k ih =>
    have harg : (p : ℝ) / 2 + (k : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one harg,
      Real.rpow_add zero_lt_two, Real.rpow_one]
    have hlhs : 2 ^ (k : ℝ) * 2 * (((p : ℝ) / 2 + (k : ℝ)) * Real.Gamma ((p : ℝ) / 2 + (k : ℝ))) =
        (2 ^ (k : ℝ) * Real.Gamma ((p : ℝ) / 2 + (k : ℝ))) * ((p : ℝ) + 2 * (k : ℝ)) := by ring
    rw [hlhs, ih]
    ring

/-- Lower bound `(p : ℝ) ^ m ≤ E[‖z‖^(2m)]` and strict positivity for `0 < p`. -/
theorem card_pow_le_integral_norm_pow_two_mul_stdGaussian {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (p : ℝ) ^ m ≤
      ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  rw [integral_norm_pow_two_mul_stdGaussian hp m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

theorem integral_norm_pow_two_mul_stdGaussian_pos {p : ℕ} (hp : 0 < p) (m : ℕ) :
    0 < ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 * m) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) :=
  lt_of_lt_of_le (pow_pos (Nat.cast_pos.mpr hp) m)
    (card_pow_le_integral_norm_pow_two_mul_stdGaussian hp m)

/-- **Polar Factorization Master Theorem**: for any measurable function `f` on `ℝ^p` that is
positively homogeneous of even degree `2m`, `f(ξ S^{1/2} u)` is integrable whenever `ξ^{2m}` and
`f(S^{1/2} z)` (`z ~ N(0, I_p)`) are integrable, and
`E[f(ξ S^{1/2} u)] = r_m * E[f(S^{1/2} z)]`. -/
theorem integral_ellipticalObs_homogeneous {p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Matrix (Fin p) (Fin p) ℝ)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nonneg : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (m : ℕ) (hξ_int : Integrable (fun ω ↦ ξ ω ^ (2 * m)) P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_meas : Measurable f)
    (hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin p)), 0 ≤ c → f (c • v) = c ^ (2 * m) * f v)
    (hf_int : Integrable (fun z ↦ f (Matrix.toEuclideanLin (CFC.sqrt S) z))
      (stdGaussian (EuclideanSpace ℝ (Fin p)))) :
    Integrable (fun ω ↦ f (ellipticalObs S (ξ ω) (u ω))) P ∧
      ∫ ω, f (ellipticalObs S (ξ ω) (u ω)) ∂P =
        ellipticalRatio P p ξ m *
          ∫ z : EuclideanSpace ℝ (Fin p), f (Matrix.toEuclideanLin (CFC.sqrt S) z)
            ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  let E := EuclideanSpace ℝ (Fin p)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nontrivial E := inferInstance
  let e₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 ⟨0, hp⟩⟩
  let g : E → ℝ := fun v ↦ f (Matrix.toEuclideanLin (CFC.sqrt S) v)
  have hg_meas : Measurable g :=
    hf_meas.comp (Matrix.toEuclideanLin (CFC.sqrt S)).continuous_of_finiteDimensional.measurable
  have hg_hom : ∀ (c : ℝ) (v : E), 0 ≤ c → g (c • v) = c ^ (2 * m) * g v := fun c v hc ↦ by
    simp only [g, map_smul]; exact hf_hom c _ hc
  let sph := TauCeti.Probability.uniformSphereMeasure E
  let chi := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1
  have : IsProbabilityMeasure sph := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have : IsProbabilityMeasure chi :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  let Φ : Metric.sphere (0 : E) 1 × ℝ → ℝ := fun q ↦ q.2 ^ (2 * m) * g (q.1 : E)
  have hΦ_meas : Measurable Φ :=
    (measurable_snd.pow_const _).mul
      (hg_meas.comp (continuous_subtype_val.measurable.comp measurable_fst))
  have hdir_norm : (stdGaussian E).map (fun z ↦ (TauCeti.sphereDirection e₀ z, ‖z‖)) =
      sph.prod chi := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
  have hdn_meas : Measurable (fun z : E ↦ (TauCeti.sphereDirection e₀ z, ‖z‖)) :=
    (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
  have hΦ_eq_g : ∀ z : E, Φ (TauCeti.sphereDirection e₀ z, ‖z‖) = g z := fun z ↦ by
    dsimp [Φ]; rw [← hg_hom ‖z‖ _ (norm_nonneg z), TauCeti.norm_smul_sphereDirection]
  have hΦ_int : Integrable Φ (sph.prod chi) := by
    rw [← hdir_norm]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable hdn_meas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hΦ_eq_g] using hf_int)
  have hchi_pos : ∀ᵐ r ∂chi, 0 < r := by
    have hnorm_sq : ∀ᵐ z : E ∂stdGaussian E, 0 < ‖z‖ ^ 2 := by
      have hsq := TauCeti.Probability.stdGaussian_map_norm_sq E
      have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure
        (k := (Module.finrank ℝ E : ℝ)) (by simp [E, hp])
      rw [← hsq] at hae
      exact ae_of_ae_map (by fun_prop) hae
    have hnorm_pos : ∀ᵐ z : E ∂stdGaussian E, 0 < ‖z‖ :=
      hnorm_sq.mono fun z hz ↦ by
        rcases (norm_nonneg z).eq_or_lt with h0 | hpos
        · simp [← h0] at hz
        · exact hpos
    dsimp only [chi]
    rw [← TauCeti.Probability.stdGaussian_map_norm E]
    exact (ae_map_iff (f := fun z : E ↦ ‖z‖) measurable_norm.aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr hnorm_pos
  have hsph_int : Integrable (fun v : Metric.sphere (0 : E) 1 ↦ g (v : E)) sph := by
    have hslice := ((integrable_prod_iff' hΦ_int.aestronglyMeasurable).mp hΦ_int).1
    obtain ⟨r, hr_pos, hr_int⟩ := (hchi_pos.and hslice).exists
    have hpow_ne : r ^ (2 * m) ≠ 0 := (pow_pos hr_pos (2 * m)).ne'
    simpa only [Φ, inv_mul_cancel_left₀ hpow_ne] using hr_int.const_mul ((r ^ (2 * m))⁻¹)
  have hnorm_pow_int : Integrable (fun z : E ↦ ‖z‖ ^ (2 * m)) (stdGaussian E) := by
    by_cases hm : m = 0
    · simp [hm]
    · exact (IsGaussian.memLp_id (stdGaussian E) (2 * m : ℕ)
        (ENNReal.natCast_ne_top _)).integrable_norm_pow (by positivity)
  have hgauss_factor : ∫ z : E, g z ∂stdGaussian E =
      (∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E) *
        ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph := by
    have h1 :
        ∫ z : E, g z ∂stdGaussian E = ∫ q : Metric.sphere (0 : E) 1 × ℝ, Φ q ∂(sph.prod chi) := by
      rw [← hdir_norm, integral_map hdn_meas.aemeasurable hΦ_meas.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ (hΦ_eq_g z).symm)
    have h2 : ∫ q : Metric.sphere (0 : E) 1 × ℝ, Φ q ∂(sph.prod chi) =
        (∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph) * ∫ r : ℝ, r ^ (2 * m) ∂chi := by
      simp_rw [Φ, mul_comm _ (g _)]
      exact integral_prod_mul (fun v : Metric.sphere (0 : E) 1 ↦ g (v : E)) (fun r ↦ r ^ (2 * m))
    have h3 : ∫ r : ℝ, r ^ (2 * m) ∂chi = ∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E := by
      dsimp only [chi]
      rw [← TauCeti.Probability.stdGaussian_map_norm E,
        integral_map measurable_norm.aemeasurable (by fun_prop)]
    rw [h1, h2, h3, mul_comm]
  have hobs_eq : (fun ω ↦ f (ellipticalObs S (ξ ω) (u ω))) =
      fun ω ↦ g (u ω) * ξ ω ^ (2 * m) := by
    ext ω
    rw [ellipticalObs_apply, show f (ξ ω • (Matrix.toEuclideanLin (CFC.sqrt S) (u ω : E))) =
      g (ξ ω • (u ω : E)) by simp only [g, map_smul], hg_hom (ξ ω) (u ω : E) (hξ_nonneg ω),
      mul_comm]
  have hu_int : Integrable (fun ω ↦ g (u ω)) P := by
    have hsph' : Integrable (fun v : Metric.sphere (0 : E) 1 ↦ g (v : E)) (P.map u) := by
      rw [hu.map_eq]; exact hsph_int
    exact (integrable_map_measure
      (hg_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable hu.aemeasurable).mp
      hsph'
  have hind_mul : IndepFun (fun ω ↦ g (u ω)) (fun ω ↦ ξ ω ^ (2 * m)) P :=
    hind.comp (hg_meas.comp continuous_subtype_val.measurable) (measurable_id.pow_const (2 * m))
  have hP_int : Integrable (fun ω ↦ f (ellipticalObs S (ξ ω) (u ω))) P := by
    rw [hobs_eq]
    exact hind_mul.integrable_mul hu_int hξ_int
  have hP_factor : ∫ ω, f (ellipticalObs S (ξ ω) (u ω)) ∂P =
      (∫ ω, ξ ω ^ (2 * m) ∂P) * ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph := by
    rw [hobs_eq]
    have hcomp := hind.integral_fun_comp_mul_comp hu.aemeasurable hξ_meas
      (by
        rw [hu.map_eq]
        exact (hg_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable)
      (measurable_id.pow_const (2 * m)).aestronglyMeasurable
    have hgu : ∫ ω, (g ∘ Subtype.val) (u ω) ∂P = ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph := by
      change ∫ ω, (g ∘ Subtype.val) (u ω) ∂P =
        ∫ v : Metric.sphere (0 : E) 1, (g ∘ Subtype.val) v
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
      rw [← hu.map_eq, integral_map hu.aemeasurable
        (hg_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable]
    change ∫ ω, (g ∘ Subtype.val) (u ω) * id (ξ ω) ^ (2 * m) ∂P =
      (∫ ω, ξ ω ^ (2 * m) ∂P) * ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph
    rw [hcomp, hgu, mul_comm]; rfl
  have hden_pos : 0 < ∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E :=
    integral_norm_pow_two_mul_stdGaussian_pos hp m
  refine ⟨hP_int, ?_⟩
  change ∫ ω, f (ellipticalObs S (ξ ω) (u ω)) ∂P =
    ellipticalRatio P p ξ m * ∫ z : E, g z ∂stdGaussian E
  rw [hP_factor, hgauss_factor, ellipticalRatio_def]
  change (∫ ω, ξ ω ^ (2 * m) ∂P) * ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph =
    (∫ ω, ξ ω ^ (2 * m) ∂P) / (∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E) *
      ((∫ z : E, ‖z‖ ^ (2 * m) ∂stdGaussian E) * ∫ v : Metric.sphere (0 : E) 1, g (v : E) ∂sph)
  field_simp [hden_pos.ne']

/-- Polar factorization corollary expressed directly against `multivariateGaussian 0 S`. -/
theorem integral_ellipticalObs_homogeneous_multivariateGaussian {p : ℕ} (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Matrix (Fin p) (Fin p) ℝ)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nonneg : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (m : ℕ) (hξ_int : Integrable (fun ω ↦ ξ ω ^ (2 * m)) P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_meas : Measurable f)
    (hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin p)), 0 ≤ c → f (c • v) = c ^ (2 * m) * f v)
    (hf_int : Integrable f (multivariateGaussian 0 S)) :
    Integrable (fun ω ↦ f (ellipticalObs S (ξ ω) (u ω))) P ∧
      ∫ ω, f (ellipticalObs S (ξ ω) (u ω)) ∂P =
        ellipticalRatio P p ξ m *
          ∫ ζ : EuclideanSpace ℝ (Fin p), f ζ ∂multivariateGaussian 0 S := by
  have hmv := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
  have hclm : Measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable
  have hf_gauss : Integrable (fun z ↦ f (Matrix.toEuclideanLin (CFC.sqrt S) z))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    rw [hmv] at hf_int
    have hi := (integrable_map_measure hf_meas.aestronglyMeasurable hclm.aemeasurable).mp hf_int
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hi
  obtain ⟨hi, heq⟩ := integral_ellipticalObs_homogeneous hp S hu hξ_meas hξ_nonneg hind m hξ_int
    hf_meas hf_hom hf_gauss
  refine ⟨hi, heq.trans ?_⟩
  rw [hmv, integral_map hclm.aemeasurable hf_meas.aestronglyMeasurable]
  simp only [Matrix.toEuclideanCLM_apply]

end EllipticalBridgeAndPolar

/-! ### 4. Equal Marginal Kurtosis (`lem:equal_kurt`) and Linear Rosenthal (`lem:Rosenthal`) -/

section BackgroundAppendixLemmas

/-- Equal marginal kurtosis across all coordinates `j, k : Fin p` of an elliptical random vector
`x_1 = ξ_1 Σ^{1/2} u_1` (`lem:equal_kurt`, Appendix D; holds for the Bochner integral without
requiring finite fourth moments). -/
theorem ellipticalObs_coord_kurtosis_eq {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j : Fin p, 0 < S j j)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hind : IndepFun u ξ P)
    (j k : Fin p) :
    (∫ ω, (ellipticalObs S (ξ ω) (u ω) j) ^ 4 ∂P) /
        (∫ ω, (ellipticalObs S (ξ ω) (u ω) j) ^ 2 ∂P) ^ 2 =
      (∫ ω, (ellipticalObs S (ξ ω) (u ω) k) ^ 4 ∂P) /
        (∫ ω, (ellipticalObs S (ξ ω) (u ω) k) ^ 2 ∂P) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin p)
  have : Nonempty (Fin p) := ⟨j⟩
  have : Nontrivial E := inferInstance
  let sph := TauCeti.Probability.uniformSphereMeasure E
  have : IsProbabilityMeasure sph := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let e₀ : E := EuclideanSpace.single j 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 j
  have hsqrt_symm : (CFC.sqrt S).IsSymm :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm
  have hmap_prod : P.map (fun ω ↦ (u ω, ξ ω)) = sph.prod (P.map ξ) := by
    rw [hind.map_prod_eq_prod_map_map hu.aemeasurable hξ_meas, hu.map_eq]
  have hcoord (i : Fin p) : ∃ A B : ℝ,
      ∫ ω, (ellipticalObs S (ξ ω) (u ω) i) ^ 4 ∂P = (S i i) ^ 2 * A ∧
      ∫ ω, (ellipticalObs S (ξ ω) (u ω) i) ^ 2 ∂P = S i i * B ∧
      A = ∫ q : Metric.sphere (0 : E) 1 × ℝ,
        (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ 4 ∂(sph.prod (P.map ξ)) ∧
      B = ∫ q : Metric.sphere (0 : E) 1 × ℝ,
        (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ 2 ∂(sph.prod (P.map ξ)) := by
    let v : E := (CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1)
    have hv_sq : ‖v‖ ^ 2 = S i i := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪(CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1),
        (CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1)⟫_ℝ = S i i
      have h1 : ⟪(CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1),
          (CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1)⟫_ℝ =
          ⟪(CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1),
            (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin (EuclideanSpace.single i 1))⟫_ℝ := by simp
      rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin,
        Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_symm.eq, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self S hS.nonneg]
      simp [Matrix.toEuclideanLin, EuclideanSpace.inner_single_left]
    have hv_pos : 0 < ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]; exact Real.sqrt_pos.mpr (hdiag i)
    let w : E := (‖v‖⁻¹) • v
    have hw_norm : ‖w‖ = ‖e₀‖ := by
      rw [he₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq hw_norm
    let Usph : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
      Subtype.map U fun x hx ↦ by simpa using hx
    have hUsph_meas : Measurable Usph := U.continuous.measurable.subtype_map _
    have hinner_eq :
        ∀ q : Metric.sphere (0 : E) 1, ⟪w, (q : E)⟫_ℝ = ⟪e₀, (Usph q : E)⟫_ℝ := fun q ↦ by
      simp only [Usph, Subtype.map_coe, ← hU]; exact (U.inner_map_map w q).symm
    have hobs_eq (ω : Ω) : ellipticalObs S (ξ ω) (u ω) i =
        ‖v‖ * (ξ ω * ⟪e₀, (Usph (u ω) : E)⟫_ℝ) := by
      rw [ellipticalObs_apply, PiLp.smul_apply, smul_eq_mul, ← hinner_eq (u ω)]
      have hproj : ((CFC.sqrt S).toEuclideanLin (u ω : E)) i = ⟪v, (u ω : E)⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp only [v, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hvi : ∑ x : Fin p, CFC.sqrt S l x * (EuclideanSpace.single i (1 : ℝ)).ofLp x =
            CFC.sqrt S i l := by
          rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [EuclideanSpace.single, hb]) (by simp)]
          simp [EuclideanSpace.single, hsqrt_symm.apply i l]
        rw [hvi, mul_comm]
      rw [hproj, show ⟪v, (u ω : E)⟫_ℝ = ‖v‖ * ⟪w, (u ω : E)⟫_ℝ by
        simp only [w, real_inner_smul_left]; field_simp [hv_pos.ne']]
      ring
    have hprod_map : ((sph.prod (P.map ξ)).map (Prod.map Usph id)) = sph.prod (P.map ξ) := by
      rw [← Measure.map_prod_map sph (P.map ξ) hUsph_meas measurable_id, U.map_uniformSphereMeasure,
        Measure.map_id]
    have hpow_int (m : ℕ) :
        ∫ ω, (ξ ω * ⟪e₀, (Usph (u ω) : E)⟫_ℝ) ^ m ∂P =
          ∫ q : Metric.sphere (0 : E) 1 × ℝ,
            (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ m ∂(sph.prod (P.map ξ)) := by
      let ψ : Metric.sphere (0 : E) 1 × ℝ → ℝ := fun q ↦ (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ m
      have hψ : Measurable ψ :=
        ((measurable_snd.mul ((continuous_const.inner continuous_subtype_val).measurable.comp
          measurable_fst)).pow_const m)
      have hpair : AEMeasurable (fun ω ↦ (Usph (u ω), ξ ω)) P :=
        (hUsph_meas.comp_aemeasurable hu.aemeasurable).prodMk hξ_meas
      have hmap_comp : (P.map (fun ω ↦ (Usph (u ω), ξ ω))) = sph.prod (P.map ξ) := by
        rw [show (fun ω ↦ (Usph (u ω), ξ ω)) = Prod.map Usph id ∘ fun ω ↦ (u ω, ξ ω) from rfl,
          ← (hUsph_meas.prodMap measurable_id).aemeasurable.map_map_of_aemeasurable
            (hu.aemeasurable.prodMk hξ_meas), hmap_prod, hprod_map]
      change ∫ ω, ψ (Usph (u ω), ξ ω) ∂P = ∫ q, ψ q ∂(sph.prod (P.map ξ))
      rw [← hmap_comp, integral_map hpair hψ.aestronglyMeasurable]
    refine ⟨∫ q : Metric.sphere (0 : E) 1 × ℝ, (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ 4 ∂(sph.prod (P.map ξ)),
      ∫ q : Metric.sphere (0 : E) 1 × ℝ, (q.2 * ⟪e₀, (q.1 : E)⟫_ℝ) ^ 2 ∂(sph.prod (P.map ξ)),
      ?_, ?_, rfl, rfl⟩
    · have h4_eq : (fun ω ↦ (ellipticalObs S (ξ ω) (u ω) i) ^ 4) =
          fun ω ↦ ‖v‖ ^ 4 * (ξ ω * ⟪e₀, (Usph (u ω) : E)⟫_ℝ) ^ 4 := funext fun ω ↦ by
        rw [hobs_eq ω, mul_pow]
      rw [h4_eq, integral_const_mul, ← hpow_int 4, show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hv_sq]
    · have h2_eq : (fun ω ↦ (ellipticalObs S (ξ ω) (u ω) i) ^ 2) =
          fun ω ↦ ‖v‖ ^ 2 * (ξ ω * ⟪e₀, (Usph (u ω) : E)⟫_ℝ) ^ 2 := funext fun ω ↦ by
        rw [hobs_eq ω, mul_pow]
      rw [h2_eq, integral_const_mul, ← hpow_int 2, hv_sq]
  obtain ⟨Aj, Bj, hAj, hBj, hAj_eq, hBj_eq⟩ := hcoord j
  obtain ⟨Ak, Bk, hAk, hBk, hAk_eq, hBk_eq⟩ := hcoord k
  rw [hAj, hBj, hAk, hBk, hAj_eq.trans hAk_eq.symm, hBj_eq.trans hBk_eq.symm]
  have hSj : S j j ≠ 0 := (hdiag j).ne'
  have hSk : S k k ≠ 0 := (hdiag k).ne'
  by_cases hB0 : Bk = 0
  · simp [hB0]
  · field_simp [hSj, hSk, hB0]

/-- Explicit linear-in-`r` Rosenthal inequality for centered independent `L^r` random variables
(`r ≥ 2`), obtained from `eLpNorm_sum_le_explicit_rosenthal` via `e * log r > 1`. -/
theorem eLpNorm_sum_le_rosenthal_linear {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ι → Ω → ℝ} {s : Finset ι} {r : ℝ} (hr : 2 ≤ r)
    (hind : iIndepFun v P) (hmean : ∀ i ∈ s, ∫ ω, v i ω ∂P = 0)
    (hLr : ∀ i ∈ s, MemLp (v i) (ENNReal.ofReal r) P) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, v i ω) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (rosenthalExplicitConst * r) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, v i ω) 2 P)
            ((∑ i ∈ s, (eLpNorm (v i) (ENNReal.ofReal r) P) ^ r) ^ (1 / r)) := by
  have hbase := eLpNorm_sum_le_explicit_rosenthal hr hind hmean hLr
  have hscale : rosenthalExplicitConst * rosenthalOrderScale r ≤ rosenthalExplicitConst * r := by
    refine mul_le_mul_of_nonneg_left ?_ rosenthalExplicitConst_pos.le
    rw [rosenthalOrderScale_def]
    have hexp_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog_ge : (69 : ℝ) / 100 ≤ Real.log r := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h69 : (69 : ℝ) / 100 ≤ 0.6931471803 := by norm_num
      exact h69.trans (hlog2.le.trans (Real.log_le_log (by norm_num) hr))
    have hden : 1 ≤ Real.exp 1 * Real.log r := by nlinarith
    exact div_le_self (by linarith) hden
  exact hbase.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hscale) bot_le)

/-- Johnson–Schechtman–Zinn linear Rosenthal inequality (`lem:Rosenthal`, Appendix D): there
exists an absolute constant `c > 0` such that for all `r > 2` and centered independent `L^r`
variables `v₁, ..., v_n`, `‖∑ v_i‖_{L^r} ≤ c * r * max {‖∑ v_i‖_{L^2}, (∑ ‖v_i‖_{L^r}^r)^{1/r}}`.
-/
theorem rosenthal_ineq_linear : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {v : ι → Ω → ℝ} {s : Finset ι} {r : ℝ}, 2 < r → iIndepFun v P →
      (∀ i ∈ s, ∫ ω, v i ω ∂P = 0) → (∀ i ∈ s, MemLp (v i) (ENNReal.ofReal r) P) →
      eLpNorm (fun ω ↦ ∑ i ∈ s, v i ω) (ENNReal.ofReal r) P ≤ ENNReal.ofReal (c * r) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, v i ω) 2 P)
            ((∑ i ∈ s, (eLpNorm (v i) (ENNReal.ofReal r) P) ^ r) ^ (1 / r)) :=
  ⟨rosenthalExplicitConst, rosenthalExplicitConst_pos, fun hr hind hmean hLr ↦
    eLpNorm_sum_le_rosenthal_linear hr.le hind hmean hLr⟩

end BackgroundAppendixLemmas

end Papers.arxiv_2408_05514
