module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16727.SecondMoment
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section VII: Numerical Benchmark ($n_0 = 50$) and Joint Non-Vacuity

Formalizes Section VII of Vizuete, Frasca, and Panteley (`arXiv:2403.16727v1`, `SIS.tex:519–554`)
using standard Lean axioms and establishes joint intended-domain non-vacuity of Theorem 1
(`thm_limits_expectation_SIS_fixed`), Proposition 4 (`prop_second_moment`), the asymptotic
variance bound (`limsup_variance_aggregateV_le`), and the open-network jump-drift dynamics
(`ae_openSisTrajectory_invariant`, `ae_openSisTrajectory_pathwise_decomp`) on the paper's
50-agent Erdős–Rényi benchmark network with uniformly distributed arriving-agent infection
probabilities on $[0, 1]$:
* Network and epidemic parameters (`SIS.tex:523–525`): $n_0 = 50$, $p = 0.5$, $\bar{\beta} = 0.1$,
  $\beta_{50} = \bar{\beta} / 50 = 0.002$, $\delta_{50} = \bar{\delta} = 1.5 p \bar{\beta} = 0.075$,
  and Poisson rate $\mu_a = \mu_d = \mu = 7$.
* Continuous atomless uniform distribution on $[0, 1]$ (`uniformIccMeasure`) with random variable
  $\Theta(\omega) = \omega$, proving `IsProbabilityMeasure`, `NullSingletonClass`, a.e. support in
  $[0, 1]$, mean $m = 1/2$, second moment $\mathbb{E}[\Theta^2] = 1/3$, variance
  $\sigma^2 = 1/12$, and fourth moment $\mathbb{E}[\Theta^4] = 1/5$ (`SIS.tex:291, 524`).
* Exact evaluation of the largest eigenvalue $\bar{\lambda}_1 = 49/2$, reproduction number
  $\bar{\lambda}_1 \frac{\beta_{50}}{\delta_{50}} = \frac{49}{75} < 1$, Theorem 1 asymptotic
  first-moment upper bound $\frac{35}{144}$, and Proposition 4 asymptotic second-moment and
  variance upper bound $\frac{126749}{2073600}$.
* Genuine 50-agent stochastic PDMP instantiations:
  - `benchmark_sisReplacement_expectation_pos` and `benchmark_joint_thm1_and_prop4` on the coupled
    replacement-approximated 50-agent SIS PDMP `sisReplacementTrajectory` under
    `pureReplacementMeasure`, showing strictly positive expected aggregate infection
    $\mathbb{E}[V(x(t))] > 0$ for all $t \ge 0$ alongside the concrete rational Theorem 1,
    Proposition 4, and variance asymptotic bounds.
  - `benchmark_openSis_nonvacuity` on the 50-agent open-network arrival/departure SIS PDMP
    `openSisTrajectory` under `openSisMeasure` with $\mu_a = \mu_d = 7$ and $p = 1/2$.
-/

@[expose] public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section VII: Benchmark Parameters ($n_0 = 50$) and Asymptotic Moment Bounds -/

section BenchmarkParameters

/-- Initial number of agents $n_0 = 50$ in Section VII (`SIS.tex:524`). -/
abbrev benchmarkN₀ : ℕ := 50

/-- Erdős–Rényi edge probability $p = 0.5 = 1/2$ in Section VII (`SIS.tex:524`). -/
noncomputable def benchmarkP : ℝ := 1 / 2

/-- Unscaled infection rate parameter $\bar{\beta} = 0.1 = 1/10$ in Section VII (`SIS.tex:524`). -/
noncomputable def benchmarkBetaBar : ℝ := 1 / 10

/-- Recovery rate $\bar{\delta} = 1.5 p \bar{\beta} = 3/40 = 0.075$ in Section VII
(`SIS.tex:524`). -/
noncomputable def benchmarkDeltaBar : ℝ := (3 / 2) * benchmarkP * benchmarkBetaBar

/-- Poisson replacement rate $\mu = 7$ in Section VII (`SIS.tex:524`). -/
noncomputable def benchmarkMu : ℝ := 7

theorem benchmarkDeltaBar_eq : benchmarkDeltaBar = 3 / 40 := by
  unfold benchmarkDeltaBar benchmarkP benchmarkBetaBar; norm_num

theorem benchmark_scaledInfectionRate_eq :
    scaledInfectionRate benchmarkBetaBar benchmarkN₀ = 1 / 500 := by
  rw [scaledInfectionRate_def]
  unfold benchmarkBetaBar benchmarkN₀; norm_num

/-- For the 50-agent benchmark network with $p = 1/2$, the expected Erdős–Rényi matrix $\bar{A}$
has largest eigenvalue $\bar{\lambda}_1 = p(n_0 - 1) = 49/2 = 24.5$. -/
theorem maxEigenvalue_benchmark :
    (expectedAdjacency_isHermitian benchmarkN₀ benchmarkP).maxEigenvalue = 49 / 2 := by
  rw [maxEigenvalue_expectedAdjacency (by unfold benchmarkP; norm_num)]
  unfold benchmarkP benchmarkN₀; norm_num

/-- The 50-agent benchmark network satisfies the strict stability threshold
$\bar{\lambda}_1 \frac{\beta_{50}}{\delta_{50}} = \frac{49}{75} < 1$
(`\label{eq:stability_condition_graph}`, `SIS.tex:142, 524`). -/
theorem benchmark_reproduction_number_eq :
    (expectedAdjacency_isHermitian benchmarkN₀ benchmarkP).maxEigenvalue *
        (scaledInfectionRate benchmarkBetaBar benchmarkN₀ /
          scaledRecoveryRate benchmarkDeltaBar benchmarkN₀) =
      49 / 75 := by
  rw [maxEigenvalue_benchmark, benchmark_scaledInfectionRate_eq, scaledRecoveryRate_apply,
    benchmarkDeltaBar_eq]
  norm_num

theorem benchmark_stability_condition :
    (expectedAdjacency_isHermitian benchmarkN₀ benchmarkP).maxEigenvalue *
        (scaledInfectionRate benchmarkBetaBar benchmarkN₀ /
          scaledRecoveryRate benchmarkDeltaBar benchmarkN₀) < 1 := by
  rw [benchmark_reproduction_number_eq]; norm_num

/-- Exact evaluation of the Theorem 1 asymptotic first-moment upper bound (`\label{eq:SIS_limit}`,
`SIS.tex:372, 539`) on the Section VII benchmark ($m = 1/2$, $\sigma^2 = 1/12$):
$$\frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)} =
  \frac{35}{144} \approx 0.243056.$$ -/
theorem benchmark_firstMomentAsymptoticBound_eq :
    firstMomentAsymptoticBound benchmarkN₀ benchmarkBetaBar benchmarkDeltaBar
        benchmarkP benchmarkMu (1 / 12) (1 / 2) =
      35 / 144 := by
  rw [firstMomentAsymptoticBound_def]
  unfold benchmarkDeltaBar benchmarkN₀ benchmarkBetaBar benchmarkP benchmarkMu
  norm_num

/-- Exact evaluation of the Proposition 4 asymptotic second-moment and variance upper bound
(`\label{eq:second_moment}`, `SIS.tex:467, 549`) on the Section VII benchmark
($\mathbb{E}[\Theta^2] = 1/3$, $\mathbb{E}[\Theta^4] = 1/5$):
$$\frac{\mu \mathbb{E}[\Theta^4] (\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)) +
  \mu^2 \mathbb{E}[\Theta^2] (2 \mathbb{E}[\Theta^2] (n_0 - 1) + 1)}{2 n_0
  (\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1))^2} =
  \frac{126749}{2073600} \approx 0.061125.$$ -/
theorem benchmark_secondMomentAsymptoticBound_eq :
    secondMomentAsymptoticBound benchmarkN₀ benchmarkBetaBar benchmarkDeltaBar
        benchmarkP benchmarkMu (1 / 3) (1 / 5) =
      126749 / 2073600 := by
  rw [secondMomentAsymptoticBound_def]
  unfold benchmarkDeltaBar benchmarkN₀ benchmarkBetaBar benchmarkP benchmarkMu
  norm_num

end BenchmarkParameters

/-! ### Uniform Distribution on $[0, 1]$ and Moment Evaluations (`SIS.tex:524`) -/

section UniformDistribution

/-- The continuous uniform probability measure on $[0, 1] \subseteq \mathbb{R}$, given by
restricting Lebesgue measure `volume` to `Icc 0 1` (`SIS.tex:524`). -/
noncomputable def uniformIccMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUniformIccMeasure :
    IsProbabilityMeasure uniformIccMeasure := by
  refine ⟨?_⟩
  unfold uniformIccMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The arriving-agent infection probability random variable $\Theta(\omega) = \omega$ under the
uniform distribution on $[0, 1]$. -/
def uniformTheta (ω : ℝ) : ℝ := ω

/-- Integration against `uniformIccMeasure` coincides with the interval integral $\int_0^1$. -/
theorem integral_uniformIccMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ ω, f ω ∂uniformIccMeasure) = ∫ ω in (0 : ℝ)..1, f ω := by
  unfold uniformIccMeasure
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Exact $k$-th moment of the uniform distribution on $[0, 1]$:
$\mathbb{E}[\Theta^k] = \int_0^1 \omega^k\, d\omega = \frac{1}{k + 1}$. -/
theorem integral_uniformTheta_pow (k : ℕ) :
    (∫ ω, (uniformTheta ω) ^ k ∂uniformIccMeasure) = 1 / ((k : ℝ) + 1) := by
  rw [integral_uniformIccMeasure_eq_intervalIntegral]
  unfold uniformTheta
  rw [integral_pow]
  simp

/-- The uniform distribution on $[0, 1]$ has mean $m = \mathbb{E}[\Theta] = 1/2$ (`SIS.tex:524`). -/
theorem integral_uniformTheta :
    (∫ ω, uniformTheta ω ∂uniformIccMeasure) = 1 / 2 := by
  have h := integral_uniformTheta_pow 1
  norm_num at h ⊢
  exact h

/-- The uniform distribution on $[0, 1]$ has second moment $\mathbb{E}[\Theta^2] = 1/3$. -/
theorem integral_uniformTheta_sq :
    (∫ ω, (uniformTheta ω) ^ 2 ∂uniformIccMeasure) = 1 / 3 := by
  have h := integral_uniformTheta_pow 2
  norm_num at h ⊢
  exact h

/-- The uniform distribution on $[0, 1]$ has fourth moment $\mathbb{E}[\Theta^4] = 1/5$. -/
theorem integral_uniformTheta_pow_four :
    (∫ ω, (uniformTheta ω) ^ 4 ∂uniformIccMeasure) = 1 / 5 := by
  have h := integral_uniformTheta_pow 4
  norm_num at h ⊢
  exact h

theorem memLp_uniformTheta_two : MemLp uniformTheta 2 uniformIccMeasure := by
  refine memLp_of_bounded (a := 0) (b := 1) ?_ measurable_id.aestronglyMeasurable 2
  unfold uniformIccMeasure
  exact ae_restrict_mem measurableSet_Icc

theorem integrable_uniformTheta_sq :
    Integrable (fun ω ↦ (uniformTheta ω) ^ 2) uniformIccMeasure :=
  memLp_uniformTheta_two.integrable_sq

theorem integrable_uniformTheta_pow_four :
    Integrable (fun ω ↦ (uniformTheta ω) ^ 4) uniformIccMeasure := by
  have hcont : Continuous (fun ω : ℝ ↦ (uniformTheta ω) ^ 4) :=
    continuous_id.pow 4
  exact hcont.integrableOn_Icc.integrable

/-- The uniform distribution on $[0, 1]$ has variance $\sigma^2 = \mathrm{Var}(\Theta) = 1/12$
(`SIS.tex:524`). -/
theorem variance_uniformTheta :
    variance uniformTheta uniformIccMeasure = 1 / 12 := by
  have hsub := variance_eq_sub memLp_uniformTheta_two
  simp only [Pi.pow_apply] at hsub
  rw [hsub, integral_uniformTheta_sq, integral_uniformTheta]
  norm_num

/-- Under `uniformIccMeasure`, almost every sample lies in $[0, 1]$. -/
theorem ae_uniformIccMeasure_mem_Icc :
    ∀ᵐ ω ∂uniformIccMeasure, ω ∈ Icc (0 : ℝ) 1 := by
  unfold uniformIccMeasure
  exact ae_restrict_mem measurableSet_Icc

/-- The uniform distribution on $[0, 1]$ is atomless (continuous), satisfying Assumption 4
(`SIS.tex:291`). -/
instance instNoAtomsUniformIccMeasure : NullSingletonClass uniformIccMeasure := by
  unfold uniformIccMeasure
  infer_instance

end UniformDistribution

/-! ### Joint Intended-Domain Non-Vacuity of Theorem 1 and Proposition 4 on $n_0 = 50$ -/

section JointNonVacuity

/-- For a spatially homogeneous state $x = u \mathds{1}_{n_0}$, the aggregate function equals
$V(x) = u^2$ for $n_0 > 0$. -/
theorem aggregateV_const {n₀ : ℕ} (hn₀ : 0 < n₀) (u : ℝ) :
    aggregateV (fun _ : Fin n₀ ↦ u) = u ^ 2 := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  simp [aggregateV_def, hn']

/-- For a spatially homogeneous state $x = u \mathds{1}_{n_0}$ on the expected Erdős–Rényi network
$\bar{A}$, the SIS Lyapunov drift simplifies to
$\omega(x) = 2(\beta p (n_0 - 1) - \delta) u^2 - 2 \beta p (n_0 - 1) u^3$. -/
theorem sisDriftV_expectedAdjacency_const {n₀ : ℕ} (hn₀ : 0 < n₀) (p β δ u : ℝ) :
    sisDriftV (expectedAdjacency n₀ p) β δ (fun _ : Fin n₀ ↦ u) =
      2 * (β * (p * ((n₀ : ℝ) - 1)) - δ) * u ^ 2 -
        2 * β * (p * ((n₀ : ℝ) - 1)) * u ^ 3 := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hvec : (fun _ : Fin n₀ ↦ u) = u • onesVec n₀ := by ext i; simp [onesVec_apply]
  have hdiag :
      Matrix.diagonal (fun _ : Fin n₀ ↦ u) * expectedAdjacency n₀ p =
        u • expectedAdjacency n₀ p := by
    ext i j; simp
  rw [sisDriftV_def, hdiag, hvec]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_smul, expectedAdjacency_mulVec_onesVec,
    dotProduct_sub, dotProduct_smul, smul_dotProduct, dotProduct_onesVec_self, smul_eq_mul]
  field_simp [hn']

/-- Existence of a positive stationary homogeneous state $u_* \in (0, 1]$ on the 50-agent benchmark
network where the expected first-moment generator vanishes and the expected second-moment generator
is non-negative. -/
theorem exists_benchmark_stationary_level :
    ∃ u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧ 0 < u ∧
      sisDriftV (expectedAdjacency benchmarkN₀ benchmarkP)
          (scaledInfectionRate benchmarkBetaBar benchmarkN₀)
          (scaledRecoveryRate benchmarkDeltaBar benchmarkN₀)
          (fun _ : Fin benchmarkN₀ ↦ u) +
        (benchmarkMu / (benchmarkN₀ : ℝ)) * ((1 / 3 : ℝ) - u ^ 2) = 0 := by
  let F : ℝ → ℝ := fun u ↦
    2 * (scaledInfectionRate benchmarkBetaBar benchmarkN₀ *
        (benchmarkP * ((benchmarkN₀ : ℝ) - 1)) -
        scaledRecoveryRate benchmarkDeltaBar benchmarkN₀) * u ^ 2 -
      2 * scaledInfectionRate benchmarkBetaBar benchmarkN₀ *
        (benchmarkP * ((benchmarkN₀ : ℝ) - 1)) * u ^ 3 +
      (benchmarkMu / (benchmarkN₀ : ℝ)) * ((1 / 3 : ℝ) - u ^ 2)
  have hF_eq : ∀ u : ℝ,
      sisDriftV (expectedAdjacency benchmarkN₀ benchmarkP)
          (scaledInfectionRate benchmarkBetaBar benchmarkN₀)
          (scaledRecoveryRate benchmarkDeltaBar benchmarkN₀)
          (fun _ : Fin benchmarkN₀ ↦ u) +
        (benchmarkMu / (benchmarkN₀ : ℝ)) * ((1 / 3 : ℝ) - u ^ 2) = F u := by
    intro u
    rw [sisDriftV_expectedAdjacency_const (by decide : 0 < benchmarkN₀)]
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    dsimp only [F]
    fun_prop
  have hF0 : 0 < F 0 := by
    dsimp only [F]
    unfold benchmarkMu benchmarkN₀
    norm_num
  have hF1 : F 1 < 0 := by
    dsimp only [F]
    rw [benchmark_scaledInfectionRate_eq, scaledRecoveryRate_apply, benchmarkDeltaBar_eq]
    unfold benchmarkP benchmarkMu benchmarkN₀
    norm_num
  have h0_mem : (0 : ℝ) ∈ Icc (F 1) (F 0) := ⟨hF1.le, hF0.le⟩
  obtain ⟨u, hu_mem, hFu⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hF_cont h0_mem
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne hu_mem.1 ?_
    intro hu0
    subst hu0
    linarith
  exact ⟨u, hu_mem, hu_pos, by rw [hF_eq, hFu]⟩

/-- Explicit positive initial infection state $x_0 = \frac{1}{2}\mathds{1}_{50} \in [0, 1]^{50}$
with $V(x_0) = 1/4 > 0$ for the 50-agent benchmark PDMP. -/
noncomputable def benchmarkInitState : Fin benchmarkN₀ → ℝ :=
  fun _ ↦ 1 / 2

theorem benchmarkInitState_mem_unitCube : benchmarkInitState ∈ unitCube benchmarkN₀ := by
  rw [mem_unitCube]
  intro _
  unfold benchmarkInitState
  constructor <;> norm_num

theorem aggregateV_benchmarkInitState : aggregateV benchmarkInitState = 1 / 4 := by
  unfold benchmarkInitState
  rw [aggregateV_const (by decide : 0 < benchmarkN₀)]
  norm_num

/-- Exponential lower bound on $V(\Phi(t, x_0))$ along the closed-network SIS flow:
$V(x_0) e^{-2\delta t} \le V(\Phi(t, x_0))$ for all $t \ge 0$ and $x_0 \in [0, 1]^n$. -/
private lemma aggregateV_mul_exp_le_aggregateV_sisFlow {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ unitCube n)
    {t : ℝ} (ht : 0 ≤ t) :
    aggregateV x₀ * Real.exp (-2 * δ * t) ≤ aggregateV (sisFlow A β δ t x₀) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * δ * s) * aggregateV (sisFlow A β δ s x₀)
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt g
        (Real.exp (2 * δ * s) *
          (2 * δ * aggregateV (sisFlow A β δ s x₀) +
            sisDriftV A β δ (sisFlow A β δ s x₀))) (Ici 0) s := by
    intro s hs
    have hV : HasDerivWithinAt (fun u ↦ aggregateV (sisFlow A β δ u x₀))
        (sisDriftV A β δ (sisFlow A β δ s x₀)) (Ici 0) s :=
      hasDerivWithinAt_aggregateV_along_sis fun i ↦
        (hasDerivWithinAt_pi.mp (hasDerivWithinAt_sisFlow hA hβ hδ hx₀ hs)) i
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * δ * u))
        (Real.exp (2 * δ * s) * (2 * δ)) (Ici 0) s := by
      have hlin : HasDerivAt (fun u ↦ 2 * δ * u) (2 * δ) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * δ)
      exact ((Real.hasDerivAt_exp (2 * δ * s)).comp s hlin).hasDerivWithinAt
    have hprod := hexp.mul hV
    convert hprod using 1
    ring
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (f' := fun s ↦ Real.exp (2 * δ * s) *
        (2 * δ * aggregateV (sisFlow A β δ s x₀) + sisDriftV A β δ (sisFlow A β δ s x₀))) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hg_deriv s hs.le).mono interior_subset
    · intro s hs
      rw [interior_Ici] at hs
      have hmem := mem_unitCube.mp (sisFlow_mem_unitCube hA hβ hδ hx₀ s)
      have hdrift := neg_two_mul_delta_mul_aggregateV_le_sisDriftV hA hβ δ hmem
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h0_le : g 0 ≤ g t := hg_mono Set.self_mem_Ici ht ht
  dsimp only [g] at h0_le
  rw [mul_zero, Real.exp_zero, one_mul, sisFlow_zero hA hβ hδ hx₀] at h0_le
  have hle : aggregateV x₀ * Real.exp (-(2 * δ * t)) ≤ aggregateV (sisFlow A β δ t x₀) := by
    rw [Real.exp_neg]
    calc aggregateV x₀ * (Real.exp (2 * δ * t))⁻¹
        ≤ (Real.exp (2 * δ * t) * aggregateV (sisFlow A β δ t x₀)) *
            (Real.exp (2 * δ * t))⁻¹ :=
          mul_le_mul_of_nonneg_right h0_le (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = aggregateV (sisFlow A β δ t x₀) := by
          field_simp [Real.exp_ne_zero]
  simpa [neg_mul] using hle

/-- Under `poissonPDMPMeasure ρ₀ μ ν` with $\mu > 0$, the probability that the first interarrival
time strictly exceeds $t \ge 0$ equals $e^{-\mu t}$. -/
private lemma measureReal_first_interarrival_gt {E M : Type*}
    [MeasurableSpace E] [MeasurableSpace M]
    (ρ₀ : Measure E) {μ : ℝ} (hμ : 0 < μ) (ν : Measure M)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    (poissonPDMPMeasure ρ₀ μ ν).real
        {ω : PoissonPDMPSample E M | t < ((ω.2 0).1 : ℝ)} =
      Real.exp (-(μ * t)) := by
  let P := poissonPDMPMeasure ρ₀ μ ν
  have hstep := map_poissonPDMPPrefix_step ρ₀ μ ν 0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hμ h)] at hstep
  have hwait_prob : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure μ) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hμ
  have hpref_meas : Measurable (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix 0 ω, ω.2 0)) :=
    (measurable_poissonPDMPPrefix 0).prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hpref_prob : IsProbabilityMeasure (P.map (poissonPDMPPrefix 0)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_poissonPDMPPrefix 0).aemeasurable).mpr inferInstance
  have hmap_step : P.map (fun ω : PoissonPDMPSample E M ↦ ω.2 0) =
      (TauCeti.Probability.nnrealExpMeasure μ).prod ν := by
    have hcomp : (fun ω : PoissonPDMPSample E M ↦ ω.2 0) =
        Prod.snd ∘ (fun ω : PoissonPDMPSample E M ↦ (poissonPDMPPrefix 0 ω, ω.2 0)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hpref_meas, hstep, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hmap_tau : P.map (fun ω : PoissonPDMPSample E M ↦ (ω.2 0).1) =
      TauCeti.Probability.nnrealExpMeasure μ := by
    have hcomp : (fun ω : PoissonPDMPSample E M ↦ (ω.2 0).1) =
        Prod.fst ∘ (fun ω : PoissonPDMPSample E M ↦ ω.2 0) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst ((measurable_pi_apply 0).comp measurable_snd),
      hmap_step, Measure.map_fst_prod, measure_univ, one_smul]
  have htau_meas : Measurable (fun ω : PoissonPDMPSample E M ↦ (ω.2 0).1) :=
    measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
  have hmap_real : P.map (fun ω : PoissonPDMPSample E M ↦ ((ω.2 0).1 : ℝ)) = expMeasure μ := by
    have hcomp : (fun ω : PoissonPDMPSample E M ↦ ((ω.2 0).1 : ℝ)) =
        NNReal.toReal ∘ (fun ω : PoissonPDMPSample E M ↦ (ω.2 0).1) := rfl
    rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable htau_meas, hmap_tau,
      map_nnrealExpMeasure_coe hμ]
  have hcoe_meas : Measurable (fun ω : PoissonPDMPSample E M ↦ ((ω.2 0).1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp htau_meas
  have hset : {ω : PoissonPDMPSample E M | t < ((ω.2 0).1 : ℝ)} =
      (fun ω : PoissonPDMPSample E M ↦ ((ω.2 0).1 : ℝ)) ⁻¹' Ioi t := rfl
  rw [hset, measureReal_def, ← Measure.map_apply hcoe_meas measurableSet_Ioi, hmap_real,
    ← measureReal_def]
  have hIoi : Ioi t = (Iic t)ᶜ := by ext x; simp
  have hexp_prob : IsProbabilityMeasure (expMeasure μ) := by
    rw [← map_nnrealExpMeasure_coe hμ]
    exact (Measure.isProbabilityMeasure_map_iff
      NNReal.continuous_coe.measurable.aemeasurable).mpr hwait_prob
  rw [hIoi, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hμ t, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  ring

/-- **Strict positivity of expected aggregate infection on the 50-agent replacement PDMP**:
for every $t \ge 0$, starting from $x_0 = \frac{1}{2}\mathds{1}_{50}$ under the coupled
replacement-approximated 50-agent SIS PDMP driven by rate $\mu = 7$ and uniform $\Theta \sim
\mathrm{Unif}([0, 1])$, the expected aggregate infection satisfies $\mathbb{E}[V(x(t))] > 0$. -/
theorem benchmark_sisReplacement_expectation_pos (t : ℝ) (ht : 0 ≤ t) :
    0 < ∫ ω, aggregateV
      (sisReplacementTrajectory benchmarkN₀ benchmarkP benchmarkBetaBar benchmarkDeltaBar t ω)
      ∂pureReplacementMeasure (Measure.dirac benchmarkInitState) benchmarkMu
        uniformIccMeasure := by
  let P := pureReplacementMeasure (Measure.dirac benchmarkInitState) benchmarkMu
    uniformIccMeasure
  let X := sisReplacementTrajectory benchmarkN₀ benchmarkP benchmarkBetaBar benchmarkDeltaBar
  let A := expectedAdjacency benchmarkN₀ benchmarkP
  let β := scaledInfectionRate benchmarkBetaBar benchmarkN₀
  let δ := scaledRecoveryRate benchmarkDeltaBar benchmarkN₀
  have hp : 0 ≤ benchmarkP := by unfold benchmarkP; norm_num
  have hβBar : 0 ≤ benchmarkBetaBar := by unfold benchmarkBetaBar; norm_num
  have hδBar : 0 ≤ benchmarkDeltaBar := by rw [benchmarkDeltaBar_eq]; norm_num
  have hA : ∀ i j : Fin benchmarkN₀, 0 ≤ A i j := expectedAdjacency_nonneg benchmarkN₀ hp
  have hβ : 0 ≤ β := by
    dsimp only [β]; rw [scaledInfectionRate_def]; unfold benchmarkBetaBar benchmarkN₀; norm_num
  have hδ : 0 ≤ δ := by
    dsimp only [δ]; rw [scaledRecoveryRate_apply, benchmarkDeltaBar_eq]; norm_num
  have hμ : 0 < benchmarkMu := by unfold benchmarkMu; norm_num
  have hρ₀ : ∀ᵐ x₀ ∂(Measure.dirac benchmarkInitState), x₀ ∈ unitCube benchmarkN₀ :=
    (ae_dirac_iff (p := fun x₀ ↦ x₀ ∈ unitCube benchmarkN₀)
      (measurableSet_unitCube benchmarkN₀)).mpr benchmarkInitState_mem_unitCube
  have hX_meas : Measurable (fun ω ↦ aggregateV (X t ω)) :=
    (continuous_aggregateV benchmarkN₀).measurable.comp
      (measurable_sisReplacementTrajectory benchmarkN₀ benchmarkP benchmarkBetaBar
        benchmarkDeltaBar t)
  have hX_ae_cube : ∀ᵐ ω ∂P, X t ω ∈ unitCube benchmarkN₀ := by
    filter_upwards [ae_sisReplacementTrajectory_mem_unitCube (Measure.dirac benchmarkInitState)
      benchmarkMu uniformIccMeasure hp hβBar hδBar hρ₀ ae_uniformIccMeasure_mem_Icc] with ω hω
    exact hω t ht
  have hX_int : Integrable (fun ω ↦ aggregateV (X t ω)) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hX_meas.aestronglyMeasurable ?_
    filter_upwards [hX_ae_cube] with ω hω
    have hmem := aggregateV_mem_Icc (by decide : 0 < benchmarkN₀) (mem_unitCube.mp hω)
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  let E := {ω : PoissonPDMPSample (Fin benchmarkN₀ → ℝ) (Fin benchmarkN₀ × ℝ) |
    t < ((ω.2 0).1 : ℝ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      (NNReal.continuous_coe.measurable.comp (measurable_fst.comp
        ((measurable_pi_apply 0).comp measurable_snd)))
  have hmp : MeasurePreserving
      (Prod.fst : PoissonPDMPSample (Fin benchmarkN₀ → ℝ) (Fin benchmarkN₀ × ℝ) →
        Fin benchmarkN₀ → ℝ) P (Measure.dirac benchmarkInitState) := by
    dsimp only [P]
    rw [pureReplacementMeasure_def]
    exact measurePreserving_fst_poissonPDMPMeasure _ _ _
  have hfst_eq : ∀ᵐ ω ∂P, ω.1 = benchmarkInitState := by
    have hdirac : ∀ᵐ x ∂Measure.dirac benchmarkInitState, x = benchmarkInitState :=
      (ae_dirac_iff (p := fun x ↦ x = benchmarkInitState)
        (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
    exact hmp.quasiMeasurePreserving.ae hdirac
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (poissonPDMPJumpTime ω) atTop atTop := by
    dsimp only [P]
    rw [pureReplacementMeasure_def]
    filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime
      (Measure.dirac benchmarkInitState) benchmarkMu
      (replacementMarkMeasure benchmarkN₀ uniformIccMeasure)] with ω hω
    exact hω.2
  let c : ℝ := aggregateV benchmarkInitState * Real.exp (-2 * δ * t)
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [aggregateV_benchmarkInitState]
    positivity
  have hbound_ae : ∀ᵐ ω ∂P.restrict E, c ≤ aggregateV (X t ω) := by
    have h1 : ∀ᵐ ω ∂P.restrict E, ω ∈ E := ae_restrict_mem hE_meas
    have h2 : ∀ᵐ ω ∂P.restrict E, ω.1 = benchmarkInitState :=
      ae_restrict_of_ae hfst_eq
    have h3 : ∀ᵐ ω ∂P.restrict E, Tendsto (poissonPDMPJumpTime ω) atTop atTop :=
      ae_restrict_of_ae htend_ae
    filter_upwards [h1, h2, h3] with ω hωE hω1 hωtend
    have ht1 : poissonPDMPJumpTime ω 0 ≤ t := by
      rw [poissonPDMPJumpTime_zero]; exact ht
    have ht2 : t < poissonPDMPJumpTime ω 1 := by
      rw [poissonPDMPJumpTime_succ, poissonPDMPJumpTime_zero, zero_add]
      exact hωE
    have hX_eq : X t ω = sisFlow A β δ t benchmarkInitState := by
      dsimp only [X, A, β, δ]
      rw [sisReplacementTrajectory_def,
        poissonPDMPTrajectory_of_mem_Ico _ _ hωtend ht1 ht2,
        poissonPDMPJumpTime_zero, sub_zero, poissonPDMPPostJump_zero, hω1]
    rw [hX_eq]
    exact aggregateV_mul_exp_le_aggregateV_sisFlow hA hβ hδ benchmarkInitState_mem_unitCube ht
  have hprobE : P.real E = Real.exp (-(benchmarkMu * t)) := by
    dsimp only [P, E]
    rw [pureReplacementMeasure_def]
    exact measureReal_first_interarrival_gt (Measure.dirac benchmarkInitState) hμ
      (replacementMarkMeasure benchmarkN₀ uniformIccMeasure) ht
  have hle_set : P.real E * c ≤ ∫ ω in E, aggregateV (X t ω) ∂P := by
    have hconst := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top P E))
      hX_int.integrableOn hbound_ae
    rw [setIntegral_const, smul_eq_mul] at hconst
    exact hconst
  have hset_le : ∫ ω in E, aggregateV (X t ω) ∂P ≤ ∫ ω, aggregateV (X t ω) ∂P :=
    setIntegral_le_integral hX_int (Filter.Eventually.of_forall fun ω ↦ aggregateV_nonneg (X t ω))
  have hpos_lhs : 0 < P.real E * c := by
    rw [hprobE]
    exact mul_pos (Real.exp_pos _) hc_pos
  exact lt_of_lt_of_le hpos_lhs (hle_set.trans hset_le)

/-- **Joint Non-Vacuity of Theorem 1, Proposition 4, and the Variance Bound on the 50-Agent
Replacement-Approximated SIS PDMP** (`SIS.tex:369–374, 461–470, 510–515, 523–554`):
directly instantiates `ae_sisReplacementTrajectory_mem_unitCube`,
`thm_limits_expectation_SIS_fixed` (Theorem 1), `prop_second_moment` (Proposition 4), and
`limsup_variance_aggregateV_le` on the genuine coupled 50-agent stochastic PDMP
`sisReplacementTrajectory` under `pureReplacementMeasure` driven by rate $\mu = 7$,
initial state $x_0 = \frac{1}{2}\mathds{1}_{50}$, and arriving-agent distribution
$\Theta \sim \mathrm{Unif}([0, 1])$, establishing:
1. Almost-sure forward invariance in $[0, 1]^{50}$ for all $t \ge 0$;
2. Strictly positive expected aggregate infection $\mathbb{E}[V(x(t))] > 0$ for all $t \ge 0$;
3. $\limsup_{t \to \infty} \mathbb{E}[V(x(t))] \le \frac{35}{144}$;
4. $\limsup_{t \to \infty} \mathbb{E}[V^2(x(t))] \le \frac{126749}{2073600}$;
5. $\limsup_{t \to \infty} \mathrm{Var}(V(x(t))) \le \frac{126749}{2073600}$. -/
theorem benchmark_joint_thm1_and_prop4 :
    let P := pureReplacementMeasure (Measure.dirac benchmarkInitState) benchmarkMu
      uniformIccMeasure
    let X := sisReplacementTrajectory benchmarkN₀ benchmarkP benchmarkBetaBar benchmarkDeltaBar
    (∀ᵐ ω ∂P, ∀ t ≥ 0, ∀ i : Fin benchmarkN₀, X t ω i ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≥ 0, 0 < ∫ ω, aggregateV (X t ω) ∂P) ∧
    limsup (fun t ↦ ∫ ω, aggregateV (X t ω) ∂P) atTop ≤ 35 / 144 ∧
    limsup (fun t ↦ ∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) atTop ≤ 126749 / 2073600 ∧
    limsup (fun t ↦ variance (fun ω ↦ aggregateV (X t ω)) P) atTop ≤ 126749 / 2073600 := by
  have hβBar : 0 ≤ benchmarkBetaBar := by unfold benchmarkBetaBar; norm_num
  have hδBar : 0 < benchmarkDeltaBar := by rw [benchmarkDeltaBar_eq]; norm_num
  have hp : 0 ≤ benchmarkP := by unfold benchmarkP; norm_num
  have hμ : 0 < benchmarkMu := by unfold benchmarkMu; norm_num
  have hρ₀ : ∀ᵐ x₀ ∂(Measure.dirac benchmarkInitState), x₀ ∈ unitCube benchmarkN₀ :=
    (ae_dirac_iff (p := fun x₀ ↦ x₀ ∈ unitCube benchmarkN₀)
      (measurableSet_unitCube benchmarkN₀)).mpr benchmarkInitState_mem_unitCube
  have hae_cube : ∀ᵐ ω ∂pureReplacementMeasure (Measure.dirac benchmarkInitState) benchmarkMu
      uniformIccMeasure, ∀ t ≥ 0, ∀ i : Fin benchmarkN₀,
        sisReplacementTrajectory benchmarkN₀ benchmarkP benchmarkBetaBar benchmarkDeltaBar t ω i ∈
          Icc (0 : ℝ) 1 := by
    filter_upwards [ae_sisReplacementTrajectory_mem_unitCube (Measure.dirac benchmarkInitState)
      benchmarkMu uniformIccMeasure hp hβBar hδBar.le hρ₀ ae_uniformIccMeasure_mem_Icc] with ω hω
    exact fun t ht ↦ mem_unitCube.mp (hω t ht)
  have hthm1 := thm_limits_expectation_SIS_fixed
    (ρ₀ := Measure.dirac benchmarkInitState) (ρ_Θ := uniformIccMeasure)
    hβBar hδBar hp hμ hρ₀ ae_uniformIccMeasure_mem_Icc benchmark_stability_condition
  dsimp only at hthm1
  have hm_eq : (∫ θ : ℝ, θ ∂uniformIccMeasure) = 1 / 2 := integral_uniformTheta
  have hvar_eq : variance (id : ℝ → ℝ) uniformIccMeasure = 1 / 12 := variance_uniformTheta
  rw [hm_eq, hvar_eq, benchmark_firstMomentAsymptoticBound_eq] at hthm1
  have hprop4 := prop_second_moment
    (ρ₀ := Measure.dirac benchmarkInitState) (ρ_Θ := uniformIccMeasure)
    hβBar hδBar hp hμ hρ₀ ae_uniformIccMeasure_mem_Icc benchmark_stability_condition
  dsimp only at hprop4
  have hE2_eq : (∫ θ : ℝ, θ ^ 2 ∂uniformIccMeasure) = 1 / 3 := integral_uniformTheta_sq
  have hE4_eq : (∫ θ : ℝ, θ ^ 4 ∂uniformIccMeasure) = 1 / 5 := integral_uniformTheta_pow_four
  rw [hE2_eq, hE4_eq, benchmark_secondMomentAsymptoticBound_eq] at hprop4
  have hvar := limsup_variance_aggregateV_le
    (ρ₀ := Measure.dirac benchmarkInitState) (ρ_Θ := uniformIccMeasure)
    hβBar hδBar hp hμ hρ₀ ae_uniformIccMeasure_mem_Icc benchmark_stability_condition
  dsimp only at hvar
  rw [hE2_eq, hE4_eq, benchmark_secondMomentAsymptoticBound_eq] at hvar
  exact ⟨hae_cube, benchmark_sisReplacement_expectation_pos, hthm1.2.2, hprop4.2.2, hvar.2.2.2⟩

/-- Explicit initial 50-agent open-network SIS state with active agent set $\{0, \dots, 49\}$,
next fresh identifier $50$, active edge $\{0, 1\}$, and uniform initial infection probability
$1/2$ across all nodes. -/
noncomputable def benchmarkOpenInitState : OpenSisState :=
  ((Finset.range benchmarkN₀, benchmarkN₀, {s(0, 1)}), fun _ ↦ 1 / 2)

theorem benchmarkOpenInitState_mem_invariant :
    benchmarkOpenInitState ∈ openSisInvariant := by
  rw [mem_openSisInvariant]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [benchmarkOpenInitState, benchmarkN₀]⟩
  · intro j hj
    simpa [benchmarkOpenInitState] using hj
  · intro e he
    have he' : e = s(0, 1) := by simpa [benchmarkOpenInitState] using he
    subst he'
    refine ⟨by simp, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
      simp [benchmarkOpenInitState, benchmarkN₀]
  · intro _
    simp only [benchmarkOpenInitState, openSisProb_apply]
    constructor <;> norm_num

/-- **Non-Vacuity of the 50-Agent Open-Network Arrival/Departure SIS PDMP**
(`SIS.tex:169–238, 523–554`): instantiates `ae_openSisTrajectory_invariant` and
`ae_openSisTrajectory_pathwise_decomp` on the genuine 50-agent open-network SIS PDMP
`openSisTrajectory` under `openSisMeasure` with benchmark parameters $\mu_a = \mu_d = 7$,
$p = 1/2$, $\bar{\beta} = 0.1$, $\bar{\delta} = 0.075$, and $\Theta \sim \mathrm{Unif}([0, 1])$. -/
theorem benchmark_openSis_nonvacuity :
    let p₀ : unitInterval := ⟨benchmarkP, by unfold benchmarkP; norm_num,
      by unfold benchmarkP; norm_num⟩
    let P := openSisMeasure (Measure.dirac benchmarkOpenInitState) benchmarkMu benchmarkMu p₀
      uniformIccMeasure
    let Y := openSisTrajectory benchmarkBetaBar benchmarkDeltaBar benchmarkMu benchmarkMu
    (openSisAgents benchmarkOpenInitState).card = benchmarkN₀ ∧
    benchmarkOpenInitState ∈ openSisInvariant ∧
    (∀ᵐ ω ∂P, ∀ t ≥ 0, Y t ω ∈ openSisInvariant) ∧
    (∀ᵐ ω ∂P, ∀ t ≥ 0,
      openAggregateV (openSisAgents (Y t ω)) (openSisProb (Y t ω)) =
        openSisAggregateTrajectory
          (openAggregateV (openSisAgents (Y 0 ω)) (openSisProb (Y 0 ω)))
          (fun s ↦ openSisDriftV benchmarkBetaBar benchmarkDeltaBar (Y s ω))
          (fun s ↦ poissonPDMPCount ω s)
          (fun s ↦ poissonPDMPCount ω s)
          (openSisArrivalJumpV benchmarkBetaBar benchmarkDeltaBar benchmarkMu benchmarkMu ω)
          (openSisDepartureJumpV benchmarkBetaBar benchmarkDeltaBar benchmarkMu benchmarkMu ω)
          t) := by
  have hβ : 0 ≤ benchmarkBetaBar := by unfold benchmarkBetaBar; norm_num
  have hδ : 0 ≤ benchmarkDeltaBar := by rw [benchmarkDeltaBar_eq]; norm_num
  have hρ₀ : ∀ᵐ st ∂(Measure.dirac benchmarkOpenInitState), st ∈ openSisInvariant :=
    (ae_dirac_iff (p := fun st ↦ st ∈ openSisInvariant)
      measurableSet_openSisInvariant).mpr benchmarkOpenInitState_mem_invariant
  let p₀ : unitInterval := ⟨benchmarkP, by unfold benchmarkP; norm_num,
    by unfold benchmarkP; norm_num⟩
  refine ⟨?_, benchmarkOpenInitState_mem_invariant, ?_, ?_⟩
  · simp [benchmarkOpenInitState]
  · exact ae_openSisTrajectory_invariant (Measure.dirac benchmarkOpenInitState) benchmarkMu
      benchmarkMu p₀ uniformIccMeasure hβ hδ hρ₀ ae_uniformIccMeasure_mem_Icc
  · exact ae_openSisTrajectory_pathwise_decomp (Measure.dirac benchmarkOpenInitState) benchmarkMu
      benchmarkMu p₀ uniformIccMeasure hβ hδ hρ₀ ae_uniformIccMeasure_mem_Icc

end JointNonVacuity

end Papers.arxiv_2403_16727
