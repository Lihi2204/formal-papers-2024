module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Lotito, Miriam Aquaro, Chiara
   Marullo, "Learning in Associative Networks through Pavlovian Dynamics", arXiv:2405.03823
   (v3), https://arxiv.org/abs/2405.03823. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03823.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Stochastic Pavlovian Dynamics: Steady-State Mean, Variance, and Fluctuation Norm

Formalization of Section `\ref{sec:prob}` (*Characterization of the steady state*) of
Lotito–Aquaro–Marullo, *Learning in Associative Networks through Pavlovian Dynamics*
(`arXiv:2405.03823v3`), covering the stochastic synaptic trajectory, expectation and variance
recurrences, derived independence from `iIndepFun`, steady-state mean and variance limits,
small-`\varepsilon` expansion, normalized Frobenius fluctuation norm, and a canonical
`Measure.infinitePi` non-uniform witness.

## Main declarations
- `stochSynapseSeq`, `measurable_stochSynapseSeq`, `memLp_stochSynapseSeq`,
  `integrable_stochSynapseSeq`, `memLp_forcing`, `integrable_forcing`.
- `integral_comp_eq_sum_of_map_eq_pmf`, `integral_stochSynapseSeq_succ`,
  `tendsto_integral_stochSynapseSeq`, `tendsto_integral_stochSynapseSeq_binary`,
  `tendsto_weightedHebbKernel_tanh_atTop`.
- `indepFun_stochSynapseSeq_forcing`, `variance_forcing_eq_sum`, `variance_forcing_binary_eq`,
  `variance_stochSynapseSeq_succ`, `steadyStateVarCoeff_eq`, `steadyStateVarCoeff_eq_sub_one`,
  `tendsto_variance_stochSynapseSeq`, `tendsto_variance_stochSynapseSeq_binary`.
- `steadyStateVarCoeff_sub_half`, `steadyStateVar_isBigO_sq`, `tendsto_fluctuationVar_atTop`,
  `weightedHebbKernel_diag_sq_eq_one`, `sum_one_sub_weightedHebbKernel_sq_eq_offDiag`,
  `fluctuationMatrix_diag_eq_zero`, `normalizedFrobeniusNorm_fluctuationMatrix`,
  `normalizedFrobeniusNorm_fluctuationMatrix_pmf`.
- `canonicalPatternMeasure`, `iIndepFun_canonicalPatternMeasure`,
  `map_eval_canonicalPatternMeasure`, `exists_nonuniform_steadyState_witness`.

## Source correspondence
In `Arxiv-NEURCOMP-D-24-00105-Source.tex` (`arXiv:2405.03823v3`,
Section `\ref{sec:prob}`, lines 341–447; `eq:gen_Hebb_matrix_element`, `eq:vj`,
`eq:var_esplicit`, `eq:var_implicit`, `eq:variance_taylor`, `eq:matrixelement_variance`,
`eq:frob_distance`).

## Formalization Notes
None in Section `\ref{sec:prob}`.
-/

namespace Papers.arxiv_2405_03823

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

public section

noncomputable section

section StochasticSetup

/-- Stochastic discrete-time synaptic trajectory `J^(n)(ω)` driven by random pattern indices
`μSeq : ℕ → Ω → Fin K` and forcing vector `c : Fin K → ℝ` from initial value `J₀`. -/
def stochSynapseSeq {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  discreteSynapseSeq ε (fun k ↦ c (μSeq k ω)) J₀ n

/-- Definitional unfolding of `stochSynapseSeq`. -/
theorem stochSynapseSeq_def {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (n : ℕ) (ω : Ω) :
    stochSynapseSeq ε c μSeq J₀ n ω = discreteSynapseSeq ε (fun k ↦ c (μSeq k ω)) J₀ n := by
  rfl

/-- Initial value of `stochSynapseSeq` at `n = 0`. -/
@[simp, grind =] theorem stochSynapseSeq_zero {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (ω : Ω) :
    stochSynapseSeq ε c μSeq J₀ 0 ω = J₀ := by
  rw [stochSynapseSeq_def, discreteSynapseSeq_zero]

/-- One-step recurrence of `stochSynapseSeq`. -/
@[simp, grind =] theorem stochSynapseSeq_succ {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (n : ℕ) (ω : Ω) :
    stochSynapseSeq ε c μSeq J₀ (n + 1) ω =
      (1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω + ε * c (μSeq n ω) := by
  rw [stochSynapseSeq_def, discreteSynapseSeq_succ, stochSynapseSeq_def]

/-- Measurability of `stochSynapseSeq` at every step `n` from measurability of `μSeq`. -/
theorem measurable_stochSynapseSeq {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k))
    (J₀ : ℝ) (n : ℕ) : Measurable (stochSynapseSeq ε c μSeq J₀ n) := by
  induction n with
  | zero =>
    rw [show stochSynapseSeq ε c μSeq J₀ 0 = fun _ ↦ J₀ from
      funext fun ω ↦ stochSynapseSeq_zero ε c μSeq J₀ ω]
    exact measurable_const
  | succ n ih =>
    rw [show stochSynapseSeq ε c μSeq J₀ (n + 1) =
        fun ω ↦ (1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω + ε * c (μSeq n ω) from
      funext fun ω ↦ stochSynapseSeq_succ ε c μSeq J₀ n ω]
    exact (measurable_const.mul ih).add
      (measurable_const.mul ((Measurable.of_discrete (f := c)).comp (hμ n)))

private theorem abs_stochSynapseSeq_le_exists {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ ω, |stochSynapseSeq ε c μSeq J₀ n ω| ≤ B := by
  induction n with
  | zero => exact ⟨|J₀|, fun ω ↦ by simp [stochSynapseSeq_zero]⟩
  | succ n ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨|1 - ε| * B + |ε| * ∑ μ : Fin K, |c μ|, fun ω ↦ ?_⟩
    rw [stochSynapseSeq_succ]
    have hc : |c (μSeq n ω)| ≤ ∑ μ : Fin K, |c μ| :=
      Finset.single_le_sum (fun μ _ ↦ abs_nonneg (c μ)) (Finset.mem_univ (μSeq n ω))
    calc |(1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω + ε * c (μSeq n ω)|
        ≤ |(1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω| + |ε * c (μSeq n ω)| := abs_add_le _ _
      _ = |1 - ε| * |stochSynapseSeq ε c μSeq J₀ n ω| + |ε| * |c (μSeq n ω)| := by
        simp only [abs_mul]
      _ ≤ |1 - ε| * B + |ε| * ∑ μ : Fin K, |c μ| := by gcongr; exact hB ω

/-- Every iterate `stochSynapseSeq ... n` belongs to `Lp` for all `p` on a finite measure space.
-/
theorem memLp_stochSynapseSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (J₀ : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (stochSynapseSeq ε c μSeq J₀ n) p P := by
  rcases abs_stochSynapseSeq_le_exists ε c μSeq J₀ n with ⟨B, hB⟩
  refine MemLp.of_bound (measurable_stochSynapseSeq ε c hμ J₀ n).aestronglyMeasurable B ?_
  filter_upwards with ω; simpa [Real.norm_eq_abs] using hB ω

/-- Every iterate `stochSynapseSeq ... n` is integrable on any finite measure space. -/
theorem integrable_stochSynapseSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (J₀ : ℝ) (n : ℕ) :
    Integrable (stochSynapseSeq ε c μSeq J₀ n) P :=
  (memLp_stochSynapseSeq ε c hμ J₀ n 1).integrable le_rfl

/-- Every forcing random variable `ω ↦ c (μ ω)` belongs to `Lp` for all `p` on a finite measure
space. -/
theorem memLp_forcing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : ℕ} (c : Fin K → ℝ) {μ : Ω → Fin K} (hμ : Measurable μ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ c (μ ω)) p P := by
  refine MemLp.of_bound ((Measurable.of_discrete (f := c)).comp hμ).aestronglyMeasurable
    (∑ k : Fin K, |c k|) ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k)) (Finset.mem_univ (μ ω))

/-- Every forcing random variable `ω ↦ c (μ ω)` is integrable on a finite measure space. -/
theorem integrable_forcing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} (c : Fin K → ℝ) {μ : Ω → Fin K} (hμ : Measurable μ) :
    Integrable (fun ω ↦ c (μ ω)) P :=
  (memLp_forcing c hμ 1).integrable le_rfl

end StochasticSetup

section ExpectationDynamics

/-- Expectation of a function of a `Fin K`-valued random variable with law `p : PMF`. -/
theorem integral_comp_eq_sum_of_map_eq_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} {μ : Ω → Fin K} (hμ : Measurable μ) {p : PMF (Fin K)}
    (hmap : P.map μ = p.toMeasure) (f : Fin K → ℝ) :
    ∫ ω, f (μ ω) ∂P = ∑ k : Fin K, (p k).toReal * f k := by
  have hm : AEStronglyMeasurable f (P.map μ) :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← integral_map hμ.aemeasurable hm, hmap, PMF.integral_eq_sum]
  simp [smul_eq_mul]

/-- Time-varying expectation recurrence for `stochSynapseSeq` driven by `μSeq` with marginal
distributions `pSeq`. -/
theorem integral_stochSynapseSeq_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (pSeq : ℕ → PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = (pSeq n).toMeasure) (J₀ : ℝ) (n : ℕ) :
    ∫ ω, stochSynapseSeq ε c μSeq J₀ (n + 1) ω ∂P =
      (1 - ε) * (∫ ω, stochSynapseSeq ε c μSeq J₀ n ω ∂P) +
        ε * ∑ μ : Fin K, (pSeq n μ).toReal * c μ := by
  have h1 : Integrable _ P := (integrable_stochSynapseSeq ε c hμ J₀ n).const_mul (1 - ε)
  have h2 : Integrable _ P := (integrable_forcing c (hμ n)).const_mul ε
  calc ∫ ω, stochSynapseSeq ε c μSeq J₀ (n + 1) ω ∂P
      = ∫ ω, ((1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω + ε * c (μSeq n ω)) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          stochSynapseSeq_succ ε c μSeq J₀ n ω)
    _ = (∫ ω, (1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω ∂P) +
          (∫ ω, ε * c (μSeq n ω) ∂P) := integral_add h1 h2
    _ = (1 - ε) * (∫ ω, stochSynapseSeq ε c μSeq J₀ n ω ∂P) +
          ε * (∫ ω, c (μSeq n ω) ∂P) := by rw [integral_const_mul, integral_const_mul]
    _ = (1 - ε) * (∫ ω, stochSynapseSeq ε c μSeq J₀ n ω ∂P) +
          ε * ∑ μ : Fin K, (pSeq n μ).toReal * c μ := by
        rw [integral_comp_eq_sum_of_map_eq_pmf (hμ n) (hmap n) c]

private theorem affine_contraction_sub {x : ℕ → ℝ} {r L : ℝ}
    (hx : ∀ n, x (n + 1) = r * x n + (1 - r) * L) (n : ℕ) :
    x n - L = r ^ n * (x 0 - L) := by
  induction n with
  | zero => simp
  | succ n ih => calc x (n + 1) - L = r * (x n - L) := by rw [hx n]; ring
      _ = r * (r ^ n * (x 0 - L)) := by rw [ih]
      _ = r ^ (n + 1) * (x 0 - L) := by ring

private theorem tendsto_affine_contraction {x : ℕ → ℝ} {r L : ℝ}
    (hr : |r| < 1) (hx : ∀ n, x (n + 1) = r * x n + (1 - r) * L) :
    Tendsto x atTop (𝓝 L) := by
  have hsub : Tendsto (fun n ↦ x n - L) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (x 0 - L)
    simp only [zero_mul] at hpow
    exact hpow.congr' (Filter.Eventually.of_forall fun n ↦ (affine_contraction_sub hx n).symm)
  simpa using hsub.add_const L

/-- Stationary expectation convergence: when `μSeq` has constant marginal `p` and `|1 - ε| < 1`,
the expected coupling converges to the `p`-weighted forcing average. -/
theorem tendsto_integral_stochSynapseSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K : ℕ} {ε : ℝ} (hε : |1 - ε| < 1) (c : Fin K → ℝ)
    {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k)) (p : PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = p.toMeasure) (J₀ : ℝ) :
    Tendsto (fun n ↦ ∫ ω, stochSynapseSeq ε c μSeq J₀ n ω ∂P) atTop
      (𝓝 (∑ μ : Fin K, (p μ).toReal * c μ)) := by
  refine tendsto_affine_contraction hε fun n ↦ ?_
  rw [integral_stochSynapseSeq_succ ε c hμ (fun _ ↦ p) hmap J₀ n]; ring

/-- Binary-pattern specialization: the stationary expectation limit equals
`weightedHebbKernel (fun μ ↦ (p μ).toReal) ξ' i j * Real.tanh β`. -/
theorem tendsto_integral_stochSynapseSeq_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N K : ℕ} {ε : ℝ} (hε : |1 - ε| < 1) (β : ℝ)
    (ξ : Fin K → Fin N → Bool) (i j : Fin N) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (p : PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = p.toMeasure) (J₀ : ℝ) :
    Tendsto
      (fun n ↦ ∫ ω, stochSynapseSeq ε
        (fun μ ↦ isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) μSeq J₀ n ω ∂P)
      atTop
      (𝓝 (weightedHebbKernel (fun μ ↦ (p μ).toReal)
        (fun μ k ↦ isingSpin (ξ μ k)) i j * Real.tanh β)) := by
  have hlim := tendsto_integral_stochSynapseSeq hε
    (fun μ ↦ isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) hμ p hmap J₀
  have heq :
      (∑ μ : Fin K, (p μ).toReal * (isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β)) =
        weightedHebbKernel (fun μ ↦ (p μ).toReal)
          (fun μ k ↦ isingSpin (ξ μ k)) i j * Real.tanh β := by
    rw [weightedHebbKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rwa [heq] at hlim

/-- Low-temperature limit (`eq:gen_Hebb_matrix_element`): as `β → ∞`, the attenuated weighted
Hebbian kernel converges to the generalized Hebbian prescription. -/
theorem tendsto_weightedHebbKernel_tanh_atTop {N K : ℕ} (p : Fin K → ℝ)
    (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    Tendsto (fun β : ℝ ↦ weightedHebbKernel p ξ i j * Real.tanh β) atTop
      (𝓝 (weightedHebbKernel p ξ i j)) := by
  simpa using (tendsto_const_nhds (x := weightedHebbKernel p ξ i j)).mul Real.tendsto_tanh_atTop

end ExpectationDynamics

section IndependenceAndVariance

private def synapseHistoryMap {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) (J₀ : ℝ) (n : ℕ)
    (v : ↥(Finset.range n) → Fin K) : ℝ :=
  discreteSynapseSeq ε (fun k ↦ if hk : k ∈ Finset.range n then c (v ⟨k, hk⟩) else 0) J₀ n

private theorem measurable_synapseHistoryMap_aux {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) (J₀ : ℝ)
    (n m : ℕ) :
    Measurable (fun v : ↥(Finset.range n) → Fin K ↦
      discreteSynapseSeq ε
        (fun k ↦ if hk : k ∈ Finset.range n then c (v ⟨k, hk⟩) else 0) J₀ m) := by
  induction m with
  | zero => simp [discreteSynapseSeq_zero]
  | succ m ih =>
    simp only [discreteSynapseSeq_succ]
    refine (measurable_const.mul ih).add (measurable_const.mul ?_)
    by_cases hm : m ∈ Finset.range n
    · let idx : ↥(Finset.range n) := ⟨m, hm⟩
      rw [show (fun v : ↥(Finset.range n) → Fin K ↦
          if hk : m ∈ Finset.range n then c (v ⟨m, hk⟩) else 0) = fun v ↦ c (v idx) from
        funext fun v ↦ by simp [hm, idx]]
      exact (Measurable.of_discrete (f := c)).comp (measurable_pi_apply idx)
    · rw [show (fun v : ↥(Finset.range n) → Fin K ↦
          if hk : m ∈ Finset.range n then c (v ⟨m, hk⟩) else 0) = fun _ ↦ 0 from
        funext fun v ↦ by simp [hm]]
      exact measurable_const

private theorem stochSynapseSeq_eq_comp_history_aux {Ω : Type*} {K : ℕ} (ε : ℝ) (c : Fin K → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : ℝ) (n m : ℕ) (hmn : m ≤ n) (ω : Ω) :
    discreteSynapseSeq ε
        (fun k ↦ if _ : k ∈ Finset.range n then c (μSeq k ω) else 0) J₀ m =
      discreteSynapseSeq ε (fun k ↦ c (μSeq k ω)) J₀ m := by
  induction m with
  | zero => simp only [discreteSynapseSeq_zero]
  | succ m ih =>
    have hm_lt : m < n := hmn
    have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr hm_lt
    simp only [discreteSynapseSeq_succ, hm_mem, ↓reduceDIte, ih (Nat.le_of_lt hm_lt)]

/-- Derived independence: when `μSeq` is jointly independent under `P`, the step-`n` coupling
`stochSynapseSeq ... n` is independent of the step-`n` forcing `ω ↦ c (μSeq n ω)`. -/
theorem indepFun_stochSynapseSeq_forcing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (hIndep : iIndepFun μSeq P) (J₀ : ℝ) (n : ℕ) :
    IndepFun (stochSynapseSeq ε c μSeq J₀ n) (fun ω ↦ c (μSeq n ω)) P := by
  have hDisj : Disjoint (Finset.range n) {n} :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hFin := hIndep.indepFun_finset (Finset.range n) {n} hDisj hμ
  have hφ : Measurable (synapseHistoryMap ε c J₀ n) :=
    measurable_synapseHistoryMap_aux ε c J₀ n n
  let idx : ↥({n} : Finset ℕ) := ⟨n, Finset.mem_singleton_self n⟩
  have hψ : Measurable (fun v : ↥({n} : Finset ℕ) → Fin K ↦ c (v idx)) :=
    (Measurable.of_discrete (f := c)).comp (measurable_pi_apply idx)
  refine (hFin.comp hφ hψ).congr ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact Filter.Eventually.of_forall fun ω ↦
    stochSynapseSeq_eq_comp_history_aux ε c μSeq J₀ n n le_rfl ω

private theorem pmf_sum_toReal_eq_one {K : ℕ} (p : PMF (Fin K)) :
    ∑ μ : Fin K, (p μ).toReal = 1 := by
  have h := PMF.integral_eq_sum p (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const] at h
  have hmeas : p.toMeasure Set.univ = 1 := measure_univ
  simpa [hmeas] using h.symm

/-- Variance of the pattern forcing at step `n` (`eq:vj`). -/
theorem variance_forcing_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (c : Fin K → ℝ) {μ : Ω → Fin K}
    (hμ : Measurable μ) {p : PMF (Fin K)} (hmap : P.map μ = p.toMeasure) :
    Var[fun ω ↦ c (μ ω); P] =
      (∑ k : Fin K, (p k).toReal * c k ^ 2) - (∑ k : Fin K, (p k).toReal * c k) ^ 2 := by
  rw [variance_eq_sub (memLp_forcing c hμ 2)]
  change (∫ ω, c (μ ω) ^ 2 ∂P) - (∫ ω, c (μ ω) ∂P) ^ 2 = _
  rw [integral_comp_eq_sum_of_map_eq_pmf hμ hmap (fun k ↦ c k ^ 2),
    integral_comp_eq_sum_of_map_eq_pmf hμ hmap c]

/-- Variance of binary-pattern forcing `c μ = isingSpin (ξ μ i) * isingSpin (ξ μ j) * tanh β`.
-/
theorem variance_forcing_binary_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} (β : ℝ) (ξ : Fin K → Fin N → Bool) (i j : Fin N)
    {μ : Ω → Fin K} (hμ : Measurable μ) {p : PMF (Fin K)}
    (hmap : P.map μ = p.toMeasure) :
    Var[fun ω ↦ isingSpin (ξ (μ ω) i) * isingSpin (ξ (μ ω) j) * Real.tanh β; P] =
      Real.tanh β ^ 2 *
        (1 - (∑ k : Fin K, (p k).toReal * isingSpin (ξ k i) * isingSpin (ξ k j)) ^ 2) := by
  rw [variance_forcing_eq_sum
    (fun k ↦ isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β) hμ hmap]
  have hsq :
      (∑ k : Fin K, (p k).toReal *
        (isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β) ^ 2) = Real.tanh β ^ 2 := by
    have hterm : ∀ k : Fin K,
        (p k).toReal * (isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β) ^ 2 =
          (p k).toReal * Real.tanh β ^ 2 := fun k ↦ by
      calc (p k).toReal * (isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β) ^ 2
          = (p k).toReal * (isingSpin (ξ k i) ^ 2 * isingSpin (ξ k j) ^ 2 *
              Real.tanh β ^ 2) := by ring
        _ = (p k).toReal * Real.tanh β ^ 2 := by rw [isingSpin_sq, isingSpin_sq]; ring
    simp_rw [hterm, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  have hmean :
      (∑ k : Fin K, (p k).toReal * (isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β)) =
        Real.tanh β * ∑ k : Fin K, (p k).toReal * isingSpin (ξ k i) * isingSpin (ξ k j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, hmean]; ring

/-- One-step variance recurrence for `stochSynapseSeq` under independent pattern sampling. -/
theorem variance_stochSynapseSeq_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (ε : ℝ) (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (hIndep : iIndepFun μSeq P) (J₀ : ℝ) (n : ℕ) :
    Var[stochSynapseSeq ε c μSeq J₀ (n + 1); P] =
      (1 - ε) ^ 2 * Var[stochSynapseSeq ε c μSeq J₀ n; P] +
        ε ^ 2 * Var[fun ω ↦ c (μSeq n ω); P] := by
  have hcongr :
      stochSynapseSeq ε c μSeq J₀ (n + 1) =
        fun ω ↦ (1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω + ε * c (μSeq n ω) :=
    funext fun ω ↦ stochSynapseSeq_succ ε c μSeq J₀ n ω
  have hX : MemLp _ 2 P := (memLp_stochSynapseSeq ε c hμ J₀ n 2).const_mul (1 - ε)
  have hY : MemLp _ 2 P := (memLp_forcing c (hμ n) 2).const_mul ε
  have hind : IndepFun (fun ω ↦ (1 - ε) * stochSynapseSeq ε c μSeq J₀ n ω)
      (fun ω ↦ ε * c (μSeq n ω)) P :=
    (indepFun_stochSynapseSeq_forcing ε c hμ hIndep J₀ n).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [hcongr, hind.variance_fun_add hX hY, variance_const_mul, variance_const_mul]

/-- Algebraic simplification of the steady-state variance coefficient (`eq:var_implicit`). -/
theorem steadyStateVarCoeff_eq (ε : ℝ) (hε0 : ε ≠ 0) (hε2 : ε ≠ 2) :
    ε ^ 2 / (1 - (1 - ε) ^ 2) = ε / (2 - ε) := by
  have h2 : 2 - ε ≠ 0 := sub_ne_zero.mpr hε2.symm
  rw [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]; field_simp

/-- Alternative form `ε / (2 - ε) = 2 / (2 - ε) - 1` (`eq:var_implicit`). -/
theorem steadyStateVarCoeff_eq_sub_one (ε : ℝ) (hε2 : ε ≠ 2) :
    ε / (2 - ε) = 2 / (2 - ε) - 1 := by
  have h2 : 2 - ε ≠ 0 := sub_ne_zero.mpr hε2.symm
  field_simp; ring

/-- Steady-state variance limit (`eq:var_esplicit`, `eq:var_implicit`): for `0 < ε < 2` and
i.i.d. pattern sampling from `p`, `Var[J^(n)] → (ε / (2 - ε)) * Var[c(μ)]`. -/
theorem tendsto_variance_stochSynapseSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (c : Fin K → ℝ) {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k))
    (hIndep : iIndepFun μSeq P) (p : PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = p.toMeasure) (J₀ : ℝ) :
    Tendsto (fun n ↦ Var[stochSynapseSeq ε c μSeq J₀ n; P]) atTop
      (𝓝 ((ε / (2 - ε)) *
        ((∑ μ : Fin K, (p μ).toReal * c μ ^ 2) -
          (∑ μ : Fin K, (p μ).toReal * c μ) ^ 2))) := by
  have hr_abs : |(1 - ε) ^ 2| < 1 := by
    have hlt : |1 - ε| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_lt.mp hlt]
  have h2ne : 2 - ε ≠ 0 := sub_ne_zero.mpr hε2.ne'
  have hcoef : (1 - (1 - ε) ^ 2) * (ε / (2 - ε)) = ε ^ 2 := by
    rw [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]; field_simp
  refine tendsto_affine_contraction hr_abs fun n ↦ ?_
  rw [variance_stochSynapseSeq_succ ε c hμ hIndep J₀ n,
    variance_forcing_eq_sum c (hμ n) (hmap n)]
  have hm : ε ^ 2 * ((∑ μ : Fin K, (p μ).toReal * c μ ^ 2) -
      (∑ μ : Fin K, (p μ).toReal * c μ) ^ 2) =
      (1 - (1 - ε) ^ 2) * ((ε / (2 - ε)) * ((∑ μ : Fin K, (p μ).toReal * c μ ^ 2) -
        (∑ μ : Fin K, (p μ).toReal * c μ) ^ 2)) := by
    rw [← mul_assoc, hcoef]
  rw [hm]

/-- Binary-pattern steady-state variance limit expressed with `weightedHebbKernel`. -/
theorem tendsto_variance_stochSynapseSeq_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (β : ℝ)
    (ξ : Fin K → Fin N → Bool) (i j : Fin N) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (hIndep : iIndepFun μSeq P) (p : PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = p.toMeasure) (J₀ : ℝ) :
    Tendsto
      (fun n ↦ Var[stochSynapseSeq ε
        (fun μ ↦ isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) μSeq J₀ n; P])
      atTop
      (𝓝 ((ε / (2 - ε)) * Real.tanh β ^ 2 *
        (1 - (weightedHebbKernel (fun μ ↦ (p μ).toReal)
          (fun μ k ↦ isingSpin (ξ μ k)) i j) ^ 2))) := by
  have hlim := tendsto_variance_stochSynapseSeq hε0 hε2
    (fun μ ↦ isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) hμ hIndep p hmap J₀
  have hvar :
      (∑ μ : Fin K, (p μ).toReal *
        (isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) ^ 2) -
        (∑ μ : Fin K, (p μ).toReal *
          (isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β)) ^ 2 =
        Real.tanh β ^ 2 *
          (1 - (weightedHebbKernel (fun μ ↦ (p μ).toReal)
            (fun μ k ↦ isingSpin (ξ μ k)) i j) ^ 2) := by
    have hv := variance_forcing_binary_eq β ξ i j (hμ 0) (hmap 0)
    rw [variance_forcing_eq_sum
      (fun k ↦ isingSpin (ξ k i) * isingSpin (ξ k j) * Real.tanh β) (hμ 0) (hmap 0)] at hv
    rw [hv, weightedHebbKernel_apply]
  rw [hvar] at hlim; simpa [mul_assoc] using hlim

end IndependenceAndVariance

section AsymptoticAndFrobenius

/-- Exact remainder in the small-`ε` Taylor expansion of `ε / (2 - ε)`. -/
theorem steadyStateVarCoeff_sub_half (ε : ℝ) (hε2 : ε ≠ 2) :
    ε / (2 - ε) - ε / 2 = ε ^ 2 / (2 * (2 - ε)) := by
  have h2 : 2 - ε ≠ 0 := sub_ne_zero.mpr hε2.symm
  field_simp; ring

/-- Small-`ε` asymptotic expansion (`eq:variance_taylor`):
`(ε / (2 - ε)) * V - (ε / 2) * V = O(ε ^ 2)` as `ε → 0`. -/
theorem steadyStateVar_isBigO_sq (V : ℝ) :
    (fun ε : ℝ ↦ (ε / (2 - ε)) * V - (ε / 2) * V) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|V| / 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have hlt1 : ε < 1 := (abs_lt.mp hε).2
  have hid : (ε / (2 - ε)) * V - (ε / 2) * V = (ε ^ 2 / (2 * (2 - ε))) * V := by
    calc (ε / (2 - ε)) * V - (ε / 2) * V = (ε / (2 - ε) - ε / 2) * V := by ring
      _ = (ε ^ 2 / (2 * (2 - ε))) * V := by rw [steadyStateVarCoeff_sub_half ε (by linarith)]
  have hden_pos : 0 < 2 * (2 - ε) := by linarith
  have hinv_le : (2 * (2 - ε))⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ hden_pos zero_lt_two]; linarith
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden_pos]
  calc |ε ^ 2| / (2 * (2 - ε)) * |V| = |V| * (2 * (2 - ε))⁻¹ * |ε ^ 2| := by ring
    _ ≤ |V| * (2 : ℝ)⁻¹ * |ε ^ 2| := by gcongr
    _ = |V| / 2 * |ε ^ 2| := by ring

/-- Low-temperature limit of the first-order variance approximation (`eq:matrixelement_variance`).
-/
theorem tendsto_fluctuationVar_atTop (ε w : ℝ) :
    Tendsto (fun β : ℝ ↦ (Real.tanh β ^ 2 / 2) * ε * (1 - w ^ 2)) atTop
      (𝓝 ((1 / 2 : ℝ) * ε * (1 - w ^ 2))) := by
  simpa using (((Real.tendsto_tanh_atTop.pow 2).div_const 2).mul_const ε).mul_const (1 - w ^ 2)

/-- Diagonal entries of `weightedHebbKernel` satisfy `1 - w_{ii}^2 = 0` for unit-entry patterns
and probability weights. -/
theorem weightedHebbKernel_diag_sq_eq_one {N K : ℕ} {p : Fin K → ℝ}
    (hp_sum : ∑ μ : Fin K, p μ = 1) {ξ : Fin K → Fin N → ℝ}
    (hξ : ∀ μ i, ξ μ i ^ 2 = 1) (i : Fin N) :
    1 - (weightedHebbKernel p ξ i i) ^ 2 = 0 := by
  have hw : weightedHebbKernel p ξ i i = 1 := by
    rw [weightedHebbKernel_apply]
    have hterm : ∀ μ : Fin K, p μ * ξ μ i * ξ μ i = p μ := fun μ ↦ by
      calc p μ * ξ μ i * ξ μ i = p μ * ξ μ i ^ 2 := by ring
        _ = p μ := by rw [hξ μ i, mul_one]
    simp_rw [hterm, hp_sum]
  rw [hw]; ring

/-- Diagonal entries contribute `0` to the double sum in `eq:frob_distance`. -/
theorem sum_one_sub_weightedHebbKernel_sq_eq_offDiag {N K : ℕ} {p : Fin K → ℝ}
    (hp_sum : ∑ μ : Fin K, p μ = 1) {ξ : Fin K → Fin N → ℝ}
    (hξ : ∀ μ i, ξ μ i ^ 2 = 1) :
    ∑ i : Fin N, ∑ j : Fin N, (1 - (weightedHebbKernel p ξ i j) ^ 2) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (1 - (weightedHebbKernel p ξ i j) ^ 2) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    weightedHebbKernel_diag_sq_eq_one hp_sum hξ i, zero_add]

/-- Every diagonal entry of `fluctuationMatrix` vanishes for unit-entry patterns and probability
weights. -/
theorem fluctuationMatrix_diag_eq_zero {N K : ℕ} (β ε : ℝ) {p : Fin K → ℝ}
    (hp_sum : ∑ μ : Fin K, p μ = 1) {ξ : Fin K → Fin N → ℝ}
    (hξ : ∀ μ i, ξ μ i ^ 2 = 1) (i : Fin N) :
    fluctuationMatrix β ε p ξ i i = 0 := by
  rw [fluctuationMatrix_apply, weightedHebbKernel_diag_sq_eq_one hp_sum hξ i]; simp

private theorem abs_weightedHebbKernel_le_one {N K : ℕ} {p : Fin K → ℝ}
    (hp_nn : ∀ μ, 0 ≤ p μ) (hp_sum : ∑ μ : Fin K, p μ = 1)
    {ξ : Fin K → Fin N → ℝ} (hξ : ∀ μ i, |ξ μ i| ≤ 1) (i j : Fin N) :
    |weightedHebbKernel p ξ i j| ≤ 1 := by
  rw [weightedHebbKernel_apply]
  calc |∑ μ : Fin K, p μ * ξ μ i * ξ μ j|
      ≤ ∑ μ : Fin K, |p μ * ξ μ i * ξ μ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ μ : Fin K, p μ := by
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hp_nn μ)]
        have hprod : |ξ μ i| * |ξ μ j| ≤ 1 :=
          (mul_le_mul (hξ μ i) (hξ μ j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        calc p μ * |ξ μ i| * |ξ μ j| = p μ * (|ξ μ i| * |ξ μ j|) := mul_assoc _ _ _
          _ ≤ p μ * 1 := mul_le_mul_of_nonneg_left hprod (hp_nn μ)
          _ = p μ := mul_one _
    _ = 1 := hp_sum

/-- Normalized Frobenius norm of the fluctuation matrix (`eq:frob_distance`). -/
theorem normalizedFrobeniusNorm_fluctuationMatrix {N K : ℕ} (hN : 0 < N)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) {p : Fin K → ℝ}
    (hp_nn : ∀ μ, 0 ≤ p μ) (hp_sum : ∑ μ : Fin K, p μ = 1)
    {ξ : Fin K → Fin N → ℝ} (hξ : ∀ μ i, |ξ μ i| ≤ 1) :
    normalizedFrobeniusNorm (fluctuationMatrix β ε p ξ) =
      (Real.tanh β / (N : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * ε *
        ∑ i : Fin N, ∑ j : Fin N, (1 - (weightedHebbKernel p ξ i j) ^ 2)) := by
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [normalizedFrobeniusNorm_def]
  let _ : NormedAddCommGroup (Matrix (Fin N) (Fin N) ℝ) := Matrix.frobeniusNormedAddCommGroup
  have hnorm : ‖fluctuationMatrix β ε p ξ‖ =
      (∑ i : Fin N, ∑ j : Fin N, ‖fluctuationMatrix β ε p ξ i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Matrix.frobenius_norm_def (fluctuationMatrix β ε p ξ)
  have hterm : ∀ i j : Fin N, ‖fluctuationMatrix β ε p ξ i j‖ ^ (2 : ℝ) =
      Real.tanh β ^ 2 * ((1 / 2 : ℝ) * ε * (1 - (weightedHebbKernel p ξ i j) ^ 2)) := by
    intro i j
    have hsq : 0 ≤ 1 - (weightedHebbKernel p ξ i j) ^ 2 := by
      nlinarith [abs_le.mp (abs_weightedHebbKernel_le_one hp_nn hp_sum hξ i j)]
    have harg : 0 ≤ (Real.tanh β ^ 2 / 2) * ε * (1 - (weightedHebbKernel p ξ i j) ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hε) hsq
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      fluctuationMatrix_apply, Real.sq_sqrt harg]
    ring
  have hsum : (∑ i : Fin N, ∑ j : Fin N, ‖fluctuationMatrix β ε p ξ i j‖ ^ (2 : ℝ)) =
      Real.tanh β ^ 2 * ((1 / 2 : ℝ) * ε *
        ∑ i : Fin N, ∑ j : Fin N, (1 - (weightedHebbKernel p ξ i j) ^ 2)) := by
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hnorm, hsum, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.tanh_nonneg hβ)]
  ring

/-- Normalized Frobenius norm formula specialized to a pattern distribution `p : PMF (Fin K)` and
binary patterns `ξ : Fin K → Fin N → Bool`. -/
theorem normalizedFrobeniusNorm_fluctuationMatrix_pmf {N K : ℕ} (hN : 0 < N)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (p : PMF (Fin K)) (ξ : Fin K → Fin N → Bool) :
    normalizedFrobeniusNorm
        (fluctuationMatrix β ε (fun μ ↦ (p μ).toReal) (fun μ i ↦ isingSpin (ξ μ i))) =
      (Real.tanh β / (N : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * ε *
        ∑ i : Fin N, ∑ j : Fin N,
          (1 - (weightedHebbKernel (fun μ ↦ (p μ).toReal)
            (fun μ i ↦ isingSpin (ξ μ i)) i j) ^ 2)) :=
  normalizedFrobeniusNorm_fluctuationMatrix hN hβ hε
    (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one p)
    (fun μ i ↦ (abs_isingSpin (ξ μ i)).le)

end AsymptoticAndFrobenius

section CanonicalRealization

/-- Canonical infinite product probability measure realizing i.i.d. pattern sampling from
`p : PMF (Fin K)` on sequence space `ℕ → Fin K`. -/
def canonicalPatternMeasure {K : ℕ} (p : PMF (Fin K)) : Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)

/-- Definitional unfolding of `canonicalPatternMeasure`. -/
theorem canonicalPatternMeasure_def {K : ℕ} (p : PMF (Fin K)) :
    canonicalPatternMeasure p = Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
  rfl

/-- `canonicalPatternMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalPatternMeasure {K : ℕ} (p : PMF (Fin K)) :
    IsProbabilityMeasure (canonicalPatternMeasure p) := by
  rw [canonicalPatternMeasure_def]; infer_instance

/-- The coordinate projections `n ↦ (ω ↦ ω n)` are jointly independent under
`canonicalPatternMeasure p`. -/
theorem iIndepFun_canonicalPatternMeasure {K : ℕ} (p : PMF (Fin K)) :
    iIndepFun (fun (n : ℕ) (ω : ℕ → Fin K) ↦ ω n) (canonicalPatternMeasure p) := by
  rw [canonicalPatternMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

/-- Each coordinate projection `ω ↦ ω n` has pushforward law `p.toMeasure` under
`canonicalPatternMeasure p`. -/
theorem map_eval_canonicalPatternMeasure {K : ℕ} (p : PMF (Fin K)) (n : ℕ) :
    (canonicalPatternMeasure p).map (fun ω ↦ ω n) = p.toMeasure := by
  rw [canonicalPatternMeasure_def]
  exact MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ p.toMeasure) n

private noncomputable def nonUniformTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun μ : Fin 2 ↦ if μ = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)])

private theorem nonUniformTwoPMF_zero : nonUniformTwoPMF 0 = 1 / 3 := by simp [nonUniformTwoPMF]
private theorem nonUniformTwoPMF_one : nonUniformTwoPMF 1 = 2 / 3 := by simp [nonUniformTwoPMF]

private def witnessPatterns : Fin 2 → Fin 2 → Bool
  | 0, _ => true
  | 1, 0 => true
  | 1, 1 => false

private theorem witness_hw01 :
    weightedHebbKernel (fun μ ↦ (nonUniformTwoPMF μ).toReal)
      (fun μ k ↦ isingSpin (witnessPatterns μ k)) 0 1 = -1 / 3 := by
  rw [weightedHebbKernel_apply, Fin.sum_univ_two]
  simp [nonUniformTwoPMF_zero, nonUniformTwoPMF_one, witnessPatterns]; norm_num

/-- Joint non-vacuity witness on `N = 2, K = 2` with non-uniform `p = (1/3, 2/3)`, `ε = 1/10`,
and `β = 1`, simultaneously realizing i.i.d. `canonicalPatternMeasure`, strictly positive
steady-state variance, and strictly positive normalized Frobenius fluctuation norm. -/
theorem exists_nonuniform_steadyState_witness :
    ∃ (p : PMF (Fin 2)) (ξ : Fin 2 → Fin 2 → Bool) (β ε : ℝ)
      (μSeq : ℕ → (ℕ → Fin 2) → Fin 2) (P : Measure (ℕ → Fin 2)),
      IsProbabilityMeasure P ∧ p 0 ≠ p 1 ∧ 0 < ε ∧ ε < 2 ∧ 0 < β ∧
      iIndepFun μSeq P ∧ (∀ n, P.map (μSeq n) = p.toMeasure) ∧
      (∃ L : ℝ, 0 < L ∧
        Tendsto
          (fun n ↦ Var[stochSynapseSeq ε
            (fun μ ↦ isingSpin (ξ μ 0) * isingSpin (ξ μ 1) * Real.tanh β) μSeq 0 n; P])
          atTop (𝓝 L)) ∧
      0 < normalizedFrobeniusNorm
        (fluctuationMatrix β ε (fun μ ↦ (p μ).toReal) (fun μ k ↦ isingSpin (ξ μ k))) := by
  have htanh_pos : 0 < Real.tanh (1 : ℝ) := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨nonUniformTwoPMF, witnessPatterns, 1, 1 / 10, (fun n ω ↦ ω n),
    canonicalPatternMeasure nonUniformTwoPMF, inferInstance, ?_, by norm_num, by norm_num,
    by norm_num, iIndepFun_canonicalPatternMeasure _, map_eval_canonicalPatternMeasure _, ?_, ?_⟩
  · rw [nonUniformTwoPMF_zero, nonUniformTwoPMF_one]
    intro h; have hr := congrArg ENNReal.toReal h; norm_num at hr
  · refine ⟨((1 / 10 : ℝ) / (2 - 1 / 10)) * Real.tanh 1 ^ 2 *
        (1 - (weightedHebbKernel (fun μ ↦ (nonUniformTwoPMF μ).toReal)
          (fun μ k ↦ isingSpin (witnessPatterns μ k)) 0 1) ^ 2), ?_, ?_⟩
    · rw [witness_hw01]
      exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos htanh_pos)) (by norm_num)
    · exact tendsto_variance_stochSynapseSeq_binary (by norm_num) (by norm_num) 1
        witnessPatterns 0 1 (fun n ↦ measurable_pi_apply n)
        (iIndepFun_canonicalPatternMeasure _) nonUniformTwoPMF
        (map_eval_canonicalPatternMeasure _) 0
  · rw [normalizedFrobeniusNorm_fluctuationMatrix_pmf (by decide) zero_le_one (by norm_num)]
    have hdiag0 := weightedHebbKernel_diag_sq_eq_one
      (ξ := fun μ k ↦ isingSpin (witnessPatterns μ k))
      (pmf_sum_toReal_eq_one nonUniformTwoPMF) (fun _ _ ↦ isingSpin_sq _) 0
    have hdiag1 := weightedHebbKernel_diag_sq_eq_one
      (ξ := fun μ k ↦ isingSpin (witnessPatterns μ k))
      (pmf_sum_toReal_eq_one nonUniformTwoPMF) (fun _ _ ↦ isingSpin_sq _) 1
    have hw10_ge : 0 ≤ 1 - (weightedHebbKernel (fun μ ↦ (nonUniformTwoPMF μ).toReal)
        (fun μ k ↦ isingSpin (witnessPatterns μ k)) 1 0) ^ 2 := by
      have hle := abs_weightedHebbKernel_le_one (p := fun μ ↦ (nonUniformTwoPMF μ).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one _)
        (fun μ k ↦ (abs_isingSpin (witnessPatterns μ k)).le) 1 0
      nlinarith [abs_le.mp hle]
    have hsum_pos :
        0 < ∑ i : Fin 2, ∑ j : Fin 2,
          (1 - (weightedHebbKernel (fun μ ↦ (nonUniformTwoPMF μ).toReal)
            (fun μ k ↦ isingSpin (witnessPatterns μ k)) i j) ^ 2) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hdiag0, hdiag1, witness_hw01]
      linarith
    exact mul_pos (div_pos htanh_pos zero_lt_two)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) hsum_pos))

end CanonicalRealization

end

end

end Papers.arxiv_2405_03823
