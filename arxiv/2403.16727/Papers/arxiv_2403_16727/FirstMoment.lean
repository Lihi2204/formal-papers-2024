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

public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2403_16727.ClosedNetworkFlow
public import Papers.arxiv_2403_16727.Replacements
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Moment Analysis of Replacement-Approximated Open SIS Epidemics

Formalizes Section V of Vizuete, Frasca, and Panteley (`arXiv:2403.16727v1`) using standard Lean
axioms, constructing the coupled jump-drift replacement-approximated SIS piecewise-deterministic
Markov process (PDMP) on the fixed expected Erdős–Rényi network
$\bar{A} = p(\mathds{1}_{n_0}\mathds{1}_{n_0}^T - I_{n_0})$ subject to homogeneous Poisson agent
replacements of rate $\mu > 0$, and analyzing the evolution of $\mathbb{E}[V(x(t))]$:
* Coupled replacement-approximated SIS PDMP `sisReplacementTrajectory` under
  `pureReplacementMeasure ρ₀ μ ρ_Θ`, with measurability, almost-sure $[0, 1]^{n_0}$-invariance,
  initial expectation identity, and almost-sure pathwise integral-jump decomposition
  (`\label{eq:integral_SDE_V}`, `\label{eq:SDE_V}`, `SIS.tex:355–366`).
* Exact first-moment Dynkin differential equation and expected differential inequality
  (`\label{eq:expected_SDE}`, `\label{eq:SIS_ODE}`, `SIS.tex:378–390`):
  $$\frac{d}{dt} \mathbb{E}[V(x(t))] \le
    \left( \frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0} \right)
      \mathbb{E}[V(x(t))]
    + \frac{\mu(\sigma^2 + m^2)}{n_0}.$$
* Transient comparison bound directly on `sisReplacementTrajectory`
  (`\label{eq:solution_ODE_SIS}`, `SIS.tex:394–398`).
* **Theorem 1 (Expectation)** (`\label{thm:limits_expectation_SIS_fixed}`, `\label{eq:SIS_limit}`,
  `SIS.tex:369–400`):
  $$\limsup_{t \to \infty} \mathbb{E}[V(x(t))] \le
    \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)}.$$
* High-replacement-rate limit $\mu \to \infty$ recovering the pure-replacement limit
  $\sigma^2 + m^2$ of Proposition 3 (`SIS.tex:402–403`).

## Main declarations

* `Papers.«arxiv-2403.16727».sisReplacementTrajectory`: genuine jump-drift SIS PDMP trajectory on
  `PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)`.
* `Papers.«arxiv-2403.16727».ae_sisReplacementTrajectory_mem_unitCube`,
  `Papers.«arxiv-2403.16727».integral_sisReplacementTrajectory_zero`,
  `Papers.«arxiv-2403.16727».ae_sisReplacement_aggregateV_decomp`: invariance, initial law, and
  sample-path decomposition (`\label{eq:integral_SDE_V}`, `\label{eq:SDE_V}`).
* `Papers.«arxiv-2403.16727».hasDerivWithinAt_integral_aggregateV_sisReplacement`,
  `Papers.«arxiv-2403.16727».hasDerivAt_integral_aggregateV_sisReplacement`,
  `Papers.«arxiv-2403.16727».continuousOn_integral_sisDriftV_sisReplacement`: exact first-moment
  Dynkin differential equation and drift continuity on `sisReplacementTrajectory`.
* `Papers.«arxiv-2403.16727».expected_sisReplacement_deriv_le`,
  `Papers.«arxiv-2403.16727».expected_sis_deriv_le`: expected differential inequality
  (`\label{eq:expected_SDE}`, `\label{eq:SIS_ODE}`, `SIS.tex:386–390`).
* `Papers.«arxiv-2403.16727».expectation_aggregateV_le_transient`: transient comparison bound
  directly on `sisReplacementTrajectory` (`\label{eq:solution_ODE_SIS}`, `SIS.tex:394–398`).
* `Papers.«arxiv-2403.16727».firstMomentAsymptoticBound`: asymptotic upper bound
  $\frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)}$
  (`\label{eq:SIS_limit}`, `SIS.tex:372`).
* `Papers.«arxiv-2403.16727».thm_limits_expectation_SIS_fixed`: **Theorem 1** directly on
  `sisReplacementTrajectory` and `pureReplacementMeasure`
  (`\label{thm:limits_expectation_SIS_fixed}`, `\label{eq:SIS_limit}`, `SIS.tex:369–400`).
* `Papers.«arxiv-2403.16727».tendsto_firstMomentAsymptoticBound_atTop_mu`: high-replacement-rate
  limit as $\mu \to \infty$ (`SIS.tex:402–403`).

## Source correspondence

* `SIS.tex`, Section V (`lines 351–410`):
  `\label{eq:integral_SDE_V}`, `\label{eq:SDE_V}`, `\label{thm:limits_expectation_SIS_fixed}`,
  `\label{eq:SIS_limit}`, `\label{eq:expected_SDE}`, `\label{eq:SIS_ODE}`,
  `\label{eq:solution_ODE_SIS}`, `\label{eq:PCDSDE}`.

## Formalization Notes

* None in Section V.
-/

public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section V: Piecewise Jump-Drift Sample-Path Decomposition -/

section PiecewiseDecomposition

variable {n₀ : ℕ}

/-- Sample-path decomposition of the aggregate Lyapunov function $V(x(t))$ across $N$ replacement
intervals $[T_k, T_{k+1}]$ (`\label{eq:integral_SDE_V}`, `\label{eq:SDE_V}`, `SIS.tex:355–366`):
if on each inter-jump interval $[T_k, T_{k+1}]$ the state $x_k(\tau)$ evolves according to the
SIS network ODE (`\label{eq:epidemics_network}`) so that $\frac{d}{d\tau} V(x_k(\tau)) =
\omega(x_k(\tau))$, and at each jump time $T_{k+1}$ the aggregate function jumps by
$\Delta V_{k+1} = V(x_{k+1}(T_{k+1})) - V(x_k(T_{k+1}))$, then
$$V(x_N(T_N)) = V(x_0(T_0)) + \sum_{k=0}^{N-1} \int_{T_k}^{T_{k+1}} \omega(x_k(\tau))\, d\tau +
  \sum_{k=0}^{N-1} \Delta V_{k+1}.$$ -/
theorem piecewise_sis_aggregateV_decomposition {A : Matrix (Fin n₀) (Fin n₀) ℝ} {β δ : ℝ}
    {T : ℕ → ℝ} {x : ℕ → ℝ → Fin n₀ → ℝ} (N : ℕ)
    (hT : ∀ k < N, T k ≤ T (k + 1))
    (hx_deriv : ∀ k < N, ∀ τ ∈ Icc (T k) (T (k + 1)), ∀ i : Fin n₀,
      HasDerivAt (fun s ↦ x k s i) (sisVectorField A β δ (x k τ) i) τ)
    (hint : ∀ k < N,
      IntervalIntegrable (fun τ ↦ sisDriftV A β δ (x k τ)) volume (T k) (T (k + 1))) :
    aggregateV (x N (T N)) =
      aggregateV (x 0 (T 0)) +
        (∑ k ∈ Finset.range N, ∫ τ in T k..T (k + 1), sisDriftV A β δ (x k τ)) +
        (∑ k ∈ Finset.range N,
          (aggregateV (x (k + 1) (T (k + 1))) - aggregateV (x k (T (k + 1))))) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hT_prev : ∀ k < N, T k ≤ T (k + 1) := fun k hk ↦ hT k (Nat.lt_succ_of_lt hk)
    have hx_prev : ∀ k < N, ∀ τ ∈ Icc (T k) (T (k + 1)), ∀ i : Fin n₀,
        HasDerivAt (fun s ↦ x k s i) (sisVectorField A β δ (x k τ) i) τ :=
      fun k hk ↦ hx_deriv k (Nat.lt_succ_of_lt hk)
    have hint_prev : ∀ k < N,
        IntervalIntegrable (fun τ ↦ sisDriftV A β δ (x k τ)) volume (T k) (T (k + 1)) :=
      fun k hk ↦ hint k (Nat.lt_succ_of_lt hk)
    have hrec := ih hT_prev hx_prev hint_prev
    have hV_deriv : ∀ τ ∈ uIcc (T N) (T (N + 1)),
        HasDerivAt (fun s ↦ aggregateV (x N s)) (sisDriftV A β δ (x N τ)) τ := by
      rw [uIcc_of_le (hT N (Nat.lt_succ_self N))]
      intro τ hτ
      exact hasDerivAt_aggregateV_along_sis (hx_deriv N (Nat.lt_succ_self N) τ hτ)
    have hftc : ∫ τ in T N..T (N + 1), sisDriftV A β δ (x N τ) =
        aggregateV (x N (T (N + 1))) - aggregateV (x N (T N)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hV_deriv (hint N (Nat.lt_succ_self N))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hftc]
    linarith

end PiecewiseDecomposition

/-! ### Section V: Algebraic Rates, Bounds, and Scalar Comparison Lemmas -/

section FirstMomentRates

variable {n₀ : ℕ}

/-- Linear decay rate $r = \frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}$ appearing
in the first-moment differential inequality (`\label{eq:SIS_ODE}`, `SIS.tex:389`). -/
noncomputable def firstMomentRate (n₀ : ℕ) (β δ lam₁ μ : ℝ) : ℝ :=
  (2 * (n₀ : ℝ) * β * lam₁ - 2 * (n₀ : ℝ) * δ - μ) / (n₀ : ℝ)

theorem firstMomentRate_def (n₀ : ℕ) (β δ lam₁ μ : ℝ) :
    firstMomentRate n₀ β δ lam₁ μ =
      (2 * (n₀ : ℝ) * β * lam₁ - 2 * (n₀ : ℝ) * δ - μ) / (n₀ : ℝ) := by
  unfold firstMomentRate
  rfl

/-- Under the stability condition $\beta \bar{\lambda}_1 - \delta < 0$, $\mu > 0$, and $n_0 > 0$,
the denominator $\mu + 2 n_0 \delta - 2 n_0 \beta \bar{\lambda}_1$ is strictly positive. -/
theorem firstMomentDenom_pos (hn₀ : 0 < n₀) {β δ lam₁ μ : ℝ}
    (hstab : β * lam₁ - δ < 0) (hμ : 0 < μ) :
    0 < μ + 2 * (n₀ : ℝ) * δ - 2 * (n₀ : ℝ) * β * lam₁ := by
  have hn' : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  nlinarith

/-- Under the stability condition $\beta \bar{\lambda}_1 - \delta < 0$, $\mu > 0$, and $n_0 > 0$,
`firstMomentRate` is strictly negative. -/
theorem firstMomentRate_neg (hn₀ : 0 < n₀) {β δ lam₁ μ : ℝ}
    (hstab : β * lam₁ - δ < 0) (hμ : 0 < μ) :
    firstMomentRate n₀ β δ lam₁ μ < 0 := by
  rw [firstMomentRate_def]
  have hn' : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hnum : 2 * (n₀ : ℝ) * β * lam₁ - 2 * (n₀ : ℝ) * δ - μ < 0 := by
    linarith [firstMomentDenom_pos hn₀ hstab hμ]
  exact div_neg_of_neg_of_pos hnum hn'

/-- Stationary equilibrium level
$m_V = \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \delta - 2 n_0 \beta \bar{\lambda}_1}$
of the first-moment linear comparison ODE (`\label{eq:solution_ODE_SIS}`,
`SIS.tex:397, 497`). -/
noncomputable def firstMomentEquilibrium (n₀ : ℕ) (β δ lam₁ μ σSq m : ℝ) : ℝ :=
  (μ * (σSq + m ^ 2)) / (μ + 2 * (n₀ : ℝ) * δ - 2 * (n₀ : ℝ) * β * lam₁)

theorem firstMomentEquilibrium_def (n₀ : ℕ) (β δ lam₁ μ σSq m : ℝ) :
    firstMomentEquilibrium n₀ β δ lam₁ μ σSq m =
      (μ * (σSq + m ^ 2)) / (μ + 2 * (n₀ : ℝ) * δ - 2 * (n₀ : ℝ) * β * lam₁) := by
  unfold firstMomentEquilibrium
  rfl

/-- Upper envelope function for $\mathbb{E}[V(x(t))]$ given by the right-hand side of
`\label{eq:solution_ODE_SIS}` (`SIS.tex:396–397`):
$$\left( \mathbb{E}[V_0] - \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \delta - 2 n_0 \beta
  \bar{\lambda}_1} \right) e^{\left(\frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}
  \right) t} + \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \delta - 2 n_0 \beta \bar{\lambda}_1}.$$ -/
noncomputable def firstMomentTransientBound (n₀ : ℕ) (EV₀ β δ lam₁ μ σSq m t : ℝ) : ℝ :=
  (EV₀ - firstMomentEquilibrium n₀ β δ lam₁ μ σSq m) *
      Real.exp (firstMomentRate n₀ β δ lam₁ μ * t) +
    firstMomentEquilibrium n₀ β δ lam₁ μ σSq m

theorem firstMomentTransientBound_def (n₀ : ℕ) (EV₀ β δ lam₁ μ σSq m t : ℝ) :
    firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m t =
      (EV₀ - firstMomentEquilibrium n₀ β δ lam₁ μ σSq m) *
          Real.exp (firstMomentRate n₀ β δ lam₁ μ * t) +
        firstMomentEquilibrium n₀ β δ lam₁ μ σSq m := by
  unfold firstMomentTransientBound
  rfl

@[simp]
theorem firstMomentTransientBound_zero (n₀ : ℕ) (EV₀ β δ lam₁ μ σSq m : ℝ) :
    firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m 0 = EV₀ := by
  rw [firstMomentTransientBound_def]
  simp

/-- Asymptotic upper bound on $\limsup_{t \to \infty} \mathbb{E}[V(x(t))]$ on the expected
Erdős–Rényi network $\bar{A} = p(\mathds{1}_{n_0}\mathds{1}_{n_0}^T - I_{n_0})$ with scaled
epidemic parameters $\delta = \bar{\delta}$ and $\beta = n_0^{-1} \bar{\beta}$
(`\label{eq:SIS_limit}`, `SIS.tex:372`):
$$\frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)}.$$ -/
noncomputable def firstMomentAsymptoticBound (n₀ : ℕ) (βBar δBar p μ σSq m : ℝ) : ℝ :=
  (μ * (σSq + m ^ 2)) / (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1))

theorem firstMomentAsymptoticBound_def (n₀ : ℕ) (βBar δBar p μ σSq m : ℝ) :
    firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m =
      (μ * (σSq + m ^ 2)) / (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) := by
  unfold firstMomentAsymptoticBound
  rfl

/-- Substitution identity (`SIS.tex:399`): when $\bar{\lambda}_1 = p(n_0 - 1)$,
$\delta = \bar{\delta}$, and $\beta = n_0^{-1} \bar{\beta}$, the equilibrium constant
`firstMomentEquilibrium` simplifies to `firstMomentAsymptoticBound`. -/
theorem firstMomentEquilibrium_eq_asymptoticBound [NeZero n₀] {p : ℝ} (hp : 0 ≤ p)
    (βBar δBar μ σSq m : ℝ) :
    firstMomentEquilibrium n₀ (scaledInfectionRate βBar n₀) (scaledRecoveryRate δBar n₀)
        (expectedAdjacency_isHermitian n₀ p).maxEigenvalue μ σSq m =
      firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m := by
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  rw [firstMomentEquilibrium_def, firstMomentAsymptoticBound_def,
    maxEigenvalue_expectedAdjacency hp, scaledRecoveryRate_apply]
  have hmul : 2 * (n₀ : ℝ) * scaledInfectionRate βBar n₀ * (p * ((n₀ : ℝ) - 1)) =
      2 * βBar * p * ((n₀ : ℝ) - 1) := by
    calc 2 * (n₀ : ℝ) * scaledInfectionRate βBar n₀ * (p * ((n₀ : ℝ) - 1))
        = 2 * ((n₀ : ℝ) * scaledInfectionRate βBar n₀) * (p * ((n₀ : ℝ) - 1)) := by ring
      _ = 2 * βBar * p * ((n₀ : ℝ) - 1) := by
        rw [mul_scaledInfectionRate hn₀_pos]
        ring
  rw [hmul]

/-- **Expected differential inequality for replacement-approximated SIS dynamics**
(`\label{eq:expected_SDE}`, `\label{eq:SIS_ODE}`, `SIS.tex:386–390`):
for a uniformly distributed replaced agent $J \in \mathrm{Fin}\, n_0$ independent of $x^-$ and an
arriving infection probability $\Theta \in L^2(P)$ with mean $m$ and variance $\sigma^2$,
combining Section II's Rayleigh dissipation bound (`sisDriftV_le`) with Section IV's
Proposition 2 (`prop_E_V_jumps`) yields:
$$\mathbb{E}[\omega(x(t))] + \mu \left(\mathbb{E}[V(x(t^+))] - \mathbb{E}[V(x(t^-))]\right)
  \le \left(\frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}\right)\mathbb{E}[V(x(t))]
  + \frac{\mu(\sigma^2 + m^2)}{n_0}.$$ -/
theorem expected_sis_deriv_le [NeZero n₀] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n₀) (Fin n₀) ℝ} (hA : A.IsHermitian)
    (hA_nonneg : ∀ i j : Fin n₀, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ μ : ℝ)
    {xMinus : Ω → Fin n₀ → ℝ} (hx_meas : AEMeasurable xMinus P)
    (hx_Icc : ∀ ω : Ω, ∀ i : Fin n₀, xMinus ω i ∈ Icc (0 : ℝ) 1)
    (hx_int : Integrable (fun ω ↦ aggregateV (xMinus ω)) P)
    (hdrift_int : Integrable (fun ω ↦ sisDriftV A β δ (xMinus ω)) P)
    {J : Ω → Fin n₀} (hJ_law : HasLaw J (uniformOn (Set.univ : Set (Fin n₀))) P)
    (hxJ_indep : IndepFun xMinus J P)
    {Θ : Ω → ℝ} (hΘ : MemLp Θ 2 P) :
    let m : ℝ := ∫ ω, Θ ω ∂P
    let σSq : ℝ := variance Θ P
    let lam₁ : ℝ := hA.maxEigenvalue
    (∫ ω, sisDriftV A β δ (xMinus ω) ∂P) +
        μ * ((∫ ω, aggregateV (replaceAgent (xMinus ω) (J ω) (Θ ω)) ∂P) -
          (∫ ω, aggregateV (xMinus ω) ∂P)) ≤
      firstMomentRate n₀ β δ lam₁ μ * (∫ ω, aggregateV (xMinus ω) ∂P) +
        (μ * (σSq + m ^ 2)) / (n₀ : ℝ) := by
  intro m σSq lam₁
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_pos.ne'
  have hjump := prop_E_V_jumps hn₀_pos hx_meas hx_int hJ_law hxJ_indep hΘ
  dsimp only at hjump
  have hdrift_le :
      (∫ ω, sisDriftV A β δ (xMinus ω) ∂P) ≤
        2 * (β * lam₁ - δ) * (∫ ω, aggregateV (xMinus ω) ∂P) := by
    rw [← integral_const_mul]
    refine integral_mono hdrift_int (hx_int.const_mul (2 * (β * lam₁ - δ))) fun ω ↦ ?_
    exact sisDriftV_le hA hA_nonneg hβ δ (hx_Icc ω)
  have hrew :
      2 * (β * lam₁ - δ) * (∫ ω, aggregateV (xMinus ω) ∂P) +
          μ * ((1 / (n₀ : ℝ)) * (σSq + m ^ 2 - ∫ ω, aggregateV (xMinus ω) ∂P)) =
        firstMomentRate n₀ β δ lam₁ μ * (∫ ω, aggregateV (xMinus ω) ∂P) +
          (μ * (σSq + m ^ 2)) / (n₀ : ℝ) := by
    rw [firstMomentRate_def]
    field_simp [hn']
    ring
  rw [hjump, ← hrew]
  linarith

/-- General scalar comparison bound on an open interval for the first-order linear differential
inequality $u'(\tau) \le r u(\tau) + c$ with $r < 0$: if $u$ and $u'$ are continuous on $[0, t]$
and $u'(\tau) \le r u(\tau) + c$ for all $\tau \in (0, t)$, then
$u(t) \le (u(0) + \frac{c}{r}) e^{r t} - \frac{c}{r}$. -/
theorem scalar_linear_comparison_neg_of_Ioo {u u' : ℝ → ℝ} {r c t : ℝ} (ht : 0 ≤ t) (hr : r < 0)
    (hu_cont : ContinuousOn u (Icc 0 t)) (hu'_cont : ContinuousOn u' (Icc 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Ioo 0 t, u' τ ≤ r * u τ + c) :
    u t ≤ (u 0 + c / r) * Real.exp (r * t) - c / r := by
  have hint :
      IntervalIntegrable (fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    refine (hu'_cont.sub (continuousOn_const.mul hu_cont)).mul ?_
    exact (Real.continuous_exp.comp (continuous_id.const_mul (-r))).continuousOn
  have hcomp := linear_ode_comparison_exp_of_Ioo ht hu_cont hderiv hbound hint
  have hftc_rhs :
      ∫ τ in (0 : ℝ)..t, c * Real.exp (-r * τ) =
        (-(c / r)) * Real.exp (-r * t) - (-(c / r)) := by
    have hd : ∀ τ ∈ uIcc 0 t,
        HasDerivAt (fun s ↦ (-(c / r)) * Real.exp (-r * s)) (c * Real.exp (-r * τ)) τ := by
      intro τ _
      have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * τ) * (-r)) τ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul (-r)).exp
      convert hexp.const_mul (-(c / r)) using 1
      have hr_ne : r ≠ 0 := hr.ne
      field_simp [hr_ne]
    have hint_c : IntervalIntegrable (fun τ ↦ c * Real.exp (-r * τ)) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_id.const_mul (-r))).const_mul c).intervalIntegrable
        0 t
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c
  rw [hftc_rhs] at hcomp
  have hle : u t * Real.exp (-r * t) ≤ (u 0 + c / r) - (c / r) * Real.exp (-r * t) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (r * t)).le
  have hexp_cancel : ∀ z : ℝ, z * Real.exp (-r * t) * Real.exp (r * t) = z := by
    intro z
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hexp_cancel (u t), sub_mul, hexp_cancel (c / r)] at hmul
  exact hmul

/-- General scalar comparison bound on a closed interval for $u'(\tau) \le r u(\tau) + c$ with
$r < 0$: for all $t \ge 0$, $u(t) \le (u(0) + \frac{c}{r}) e^{r t} - \frac{c}{r}$. -/
theorem scalar_linear_comparison_neg {u u' : ℝ → ℝ} {r c t : ℝ} (ht : 0 ≤ t) (hr : r < 0)
    (hu_cont : ContinuousOn u (Icc 0 t)) (hu'_cont : ContinuousOn u' (Icc 0 t))
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Icc 0 t, u' τ ≤ r * u τ + c) :
    u t ≤ (u 0 + c / r) * Real.exp (r * t) - c / r :=
  scalar_linear_comparison_neg_of_Ioo ht hr hu_cont hu'_cont
    (fun τ hτ ↦ hderiv τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ ↦ hbound τ (Ioo_subset_Icc_self hτ))

/-- Guarded `limsup` comparison lemma: if $0 \le u(t) \le v(t)$ for all $t \ge 0$ and
$\lim_{t \to \infty} v(t) = L$, then $u$ is both bounded above and cobounded under `atTop`, and
$\limsup_{t \to \infty} u(t) \le L$. -/
theorem limsup_le_of_nonneg_of_le_tendsto {u v : ℝ → ℝ} {L : ℝ}
    (h_nonneg : ∀ t ≥ 0, 0 ≤ u t) (h_le : ∀ t ≥ 0, u t ≤ v t)
    (hv : Tendsto v atTop (𝓝 L)) :
    atTop.IsBoundedUnder (· ≤ ·) u ∧
      atTop.IsCoboundedUnder (· ≤ ·) u ∧
      limsup u atTop ≤ L := by
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h_nonneg t ht
  have hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u := hu_ge.isCoboundedUnder_le
  obtain ⟨B, hB⟩ := hv.isBoundedUnder_le
  have hu_bdd : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨B, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_map.mp hB] with t ht hvt
    exact (h_le t ht).trans hvt
  have h_ev_le : ∀ᶠ t in atTop, u t ≤ v t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h_le t ht
  have hlimsup : limsup u atTop ≤ L := by
    rw [← hv.limsup_eq]
    exact limsup_le_limsup h_ev_le hu_cobdd hv.isBoundedUnder_le
  exact ⟨hu_bdd, hu_cobdd, hlimsup⟩

/-- High-replacement-rate asymptotic limit (`SIS.tex:402–403`):
as $\mu \to \infty$, the first-moment upper bound `firstMomentAsymptoticBound` converges to
$\sigma^2 + m^2$, coinciding with the pure-replacement limit of Proposition 3. -/
theorem tendsto_firstMomentAsymptoticBound_atTop_mu (n₀ : ℕ) (βBar δBar p σSq m : ℝ) :
    Tendsto (fun μ ↦ firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m)
      atTop (𝓝 (σSq + m ^ 2)) := by
  let C : ℝ := 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)
  have hrew : ∀ᶠ μ in atTop,
      firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m =
        (σSq + m ^ 2) / (1 + C / μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hμ_ne : μ ≠ 0 := hμ.ne'
    rw [firstMomentAsymptoticBound_def]
    dsimp only [C]
    have hden : μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1) =
        μ * (1 + (2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) / μ) := by
      field_simp [hμ_ne]
      ring
    rw [hden, mul_div_mul_left (σSq + m ^ 2) _ hμ_ne]
  rw [tendsto_congr' hrew]
  have hdiv : Tendsto (fun μ : ℝ ↦ C / μ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden_lim : Tendsto (fun μ : ℝ ↦ 1 + C / μ) atTop (𝓝 1) := by
    simpa using hdiv.const_add 1
  convert tendsto_const_nhds.div hden_lim one_ne_zero using 2
  ring

end FirstMomentRates

/-! ### Section V: Replacement-Approximated Open SIS PDMP and Dynkin Equation -/

section SisReplacementPDMP

variable {n₀ : ℕ}

private lemma continuous_sum_fin {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : Fin n → X → ℝ} (hf : ∀ i : Fin n, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  classical
  have h : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- The aggregate quadratic Lyapunov function `aggregateV` is continuous on $\mathbb{R}^n$. -/
theorem continuous_aggregateV (n : ℕ) : Continuous (aggregateV (n := n)) := by
  rw [show (aggregateV (n := n)) = fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2 from
    funext aggregateV_def]
  exact continuous_const.mul
    (continuous_sum_fin fun i ↦ (continuous_apply i).pow 2)

/-- The SIS aggregate Lyapunov drift `sisDriftV A β δ` is continuous on $\mathbb{R}^n$. -/
theorem continuous_sisDriftV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    Continuous (sisDriftV A β δ) := by
  rw [show sisDriftV A β δ = fun x ↦ (2 / (n : ℝ)) * (x ⬝ᵥ sisVectorField A β δ x) from
    funext (sisDriftV_eq_two_div_n_dotProduct A β δ)]
  have hvf : Continuous (sisVectorField A β δ) := (contDiff_sisVectorField A β δ).continuous
  refine continuous_const.mul ?_
  simp only [dotProduct]
  exact continuous_sum_fin fun i ↦
    (continuous_apply i).mul ((continuous_apply i).comp hvf)

private lemma continuous_replacementJump_left (m : Fin n₀ × ℝ) :
    Continuous (fun x : Fin n₀ → ℝ ↦ replacementJump x m) := by
  rw [show (fun x : Fin n₀ → ℝ ↦ replacementJump x m) = fun x ↦ replaceAgent x m.1 m.2 from
    funext fun x ↦ replacementJump_def x m]
  refine continuous_pi fun i ↦ ?_
  by_cases h : i = m.1
  · subst h
    simp only [replaceAgent_self]
    exact continuous_const
  · simp only [replaceAgent_of_ne _ _ h]
    exact continuous_apply i

private lemma ae_replacementJump_mem_unitCube {ρ_Θ : Measure ℝ}
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ unitCube n₀,
      ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ, replacementJump x m ∈ unitCube n₀ := by
  intro x hx
  rw [replacementMarkMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρΘ] with m hm
  rw [replacementJump_def, mem_unitCube]
  exact replaceAgent_mem_Icc (mem_unitCube.mp hx) m.1 hm

private lemma memLp_id_two_of_ae_Icc (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) : MemLp (id : ℝ → ℝ) 2 ρ_Θ := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [hρΘ] with θ hθ
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact hθ.2

/-- Exact jump-generator integral of `aggregateV` under `replacementMarkMeasure n₀ ρ_Θ`. -/
private lemma integral_replacementMarkMeasure_aggregateV_sub [NeZero n₀]
    (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) (x : Fin n₀ → ℝ) :
    (∫ m, (aggregateV (replacementJump x m) - aggregateV x) ∂replacementMarkMeasure n₀ ρ_Θ) =
      (1 / (n₀ : ℝ)) * (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 - aggregateV x) := by
  have hn₀ : 0 < n₀ := NeZero.pos n₀
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hΘ_lp : MemLp (id : ℝ → ℝ) 2 ρ_Θ := memLp_id_two_of_ae_Icc ρ_Θ hρΘ
  have hΘ_sq : Integrable (fun θ : ℝ ↦ θ ^ 2) ρ_Θ := hΘ_lp.integrable_sq
  rw [replacementMarkMeasure_def]
  have hdiff : ∀ m : Fin n₀ × ℝ,
      aggregateV (replacementJump x m) - aggregateV x =
        m.2 ^ 2 / (n₀ : ℝ) - (x m.1) ^ 2 / (n₀ : ℝ) := fun m ↦ by
    rw [replacementJump_def, aggregateV_replaceAgent]
    ring
  simp_rw [hdiff]
  have hint1 : Integrable (fun m : Fin n₀ × ℝ ↦ m.2 ^ 2 / (n₀ : ℝ))
      ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) :=
    (hΘ_sq.div_const (n₀ : ℝ)).comp_snd (uniformOn (Set.univ : Set (Fin n₀)))
  have hint2 : Integrable (fun m : Fin n₀ × ℝ ↦ (x m.1) ^ 2 / (n₀ : ℝ))
      ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) := by
    simpa [Finset.coe_univ] using
      (Finset.integrable_uniformOn_finset Finset.univ
        (fun j : Fin n₀ ↦ (x j) ^ 2 / (n₀ : ℝ))).comp_fst ρ_Θ
  have hint_sub : Integrable (fun m : Fin n₀ × ℝ ↦ m.2 ^ 2 / (n₀ : ℝ) - (x m.1) ^ 2 / (n₀ : ℝ))
      ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) := hint1.sub hint2
  rw [integral_prod _ hint_sub]
  have hslice : ∀ j : Fin n₀,
      (∫ θ, (θ ^ 2 / (n₀ : ℝ) - (x j) ^ 2 / (n₀ : ℝ)) ∂ρ_Θ) =
        (∫ θ, θ ^ 2 ∂ρ_Θ) / (n₀ : ℝ) - (x j) ^ 2 / (n₀ : ℝ) := fun j ↦ by
    rw [integral_sub (hΘ_sq.div_const _) (integrable_const _), integral_div,
      integral_const, probReal_univ, one_smul]
  simp_rw [hslice]
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hsum : (∑ j : Fin n₀, (x j) ^ 2) / (n₀ : ℝ) = aggregateV x := by
    rw [aggregateV_def, one_div_mul_eq_div]
  have hvar : variance (id : ℝ → ℝ) ρ_Θ = (∫ θ, θ ^ 2 ∂ρ_Θ) - (∫ θ, θ ∂ρ_Θ) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hΘ_lp
  have hsq : (∫ θ, θ ^ 2 ∂ρ_Θ) = variance (id : ℝ → ℝ) ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 := by linarith
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  rw [hsum, hsq]
  field_simp [hn']

/-- Continuous-time sample path $x(t, \omega)$ of the coupled replacement-approximated open SIS
PDMP (`SIS.tex:351–400`): between Poisson replacement times it evolves along the closed-network
SIS semiflow on the fixed expected Erdős–Rényi network
$\bar{A} = p(\mathds{1}_{n_0}\mathds{1}_{n_0}^T - I_{n_0})$ with scaled rates
$\beta = n_0^{-1}\bar{\beta}$ and $\delta = \bar{\delta}$, and at each jump time a uniformly
chosen agent's infection state is replaced by an independent draw $\Theta \sim \rho_\Theta$. -/
noncomputable def sisReplacementTrajectory (n₀ : ℕ) (p βBar δBar : ℝ) (t : ℝ)
    (ω : PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)) : Fin n₀ → ℝ :=
  poissonPDMPTrajectory
    (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
      (scaledRecoveryRate δBar n₀))
    replacementJump t ω

theorem sisReplacementTrajectory_def (n₀ : ℕ) (p βBar δBar : ℝ) (t : ℝ)
    (ω : PoissonPDMPSample (Fin n₀ → ℝ) (Fin n₀ × ℝ)) :
    sisReplacementTrajectory n₀ p βBar δBar t ω =
      poissonPDMPTrajectory
        (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀))
        replacementJump t ω := by
  unfold sisReplacementTrajectory
  rfl

/-- For each time $t \in \mathbb{R}$, the replacement-approximated SIS PDMP state
$\omega \mapsto x(t, \omega)$ is measurable. -/
theorem measurable_sisReplacementTrajectory (n₀ : ℕ) (p βBar δBar t : ℝ) :
    Measurable (sisReplacementTrajectory n₀ p βBar δBar t) := by
  have h : sisReplacementTrajectory n₀ p βBar δBar t =
      poissonPDMPTrajectory
        (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀))
        replacementJump t :=
    funext (sisReplacementTrajectory_def n₀ p βBar δBar t)
  rw [h]
  exact measurable_poissonPDMPTrajectory (measurable_sisFlow _ _ _) measurable_replacementJump t

/-- Almost-sure forward invariance of the unit hypercube $[0, 1]^{n_0}$ under the coupled
replacement-approximated SIS PDMP trajectory. -/
theorem ae_sisReplacementTrajectory_mem_unitCube [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂pureReplacementMeasure ρ₀ μ ρ_Θ,
      ∀ t : ℝ, 0 ≤ t → sisReplacementTrajectory n₀ p βBar δBar t ω ∈ unitCube n₀ := by
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  rw [pureReplacementMeasure_def]
  filter_upwards [ae_poissonPDMPTrajectory_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
    (measurableSet_unitCube n₀) (measurable_sisFlow _ _ _) measurable_replacementJump hρ₀
    (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s)
    (ae_replacementJump_mem_unitCube hρΘ)] with ω hω t ht
  rw [sisReplacementTrajectory_def]
  exact hω t ht

/-- Initial expectation identity for `sisReplacementTrajectory`: for any measurable observable
$g : \mathbb{R}^{n_0} \to \mathbb{R}$,
$\mathbb{E}[g(X_0)] = \int g(x_0)\, d\rho_0(x_0)$. -/
theorem integral_sisReplacementTrajectory_zero [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀)
    {g : (Fin n₀ → ℝ) → ℝ} (hg : Measurable g) :
    (∫ ω, g (sisReplacementTrajectory n₀ p βBar δBar 0 ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
      ∫ x₀, g x₀ ∂ρ₀ := by
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  rw [pureReplacementMeasure_def]
  have hmp := measurePreserving_fst_poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
  have hx₀ :
      ∀ᵐ ω ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ), ω.1 ∈ unitCube n₀ :=
    hmp.quasiMeasurePreserving.ae hρ₀
  have hcongr :
      (∫ ω, g (sisReplacementTrajectory n₀ p βBar δBar 0 ω)
          ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)) =
        ∫ ω, g ω.1 ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ
      (replacementMarkMeasure n₀ ρ_Θ), hx₀] with ω ⟨hmono, htend⟩ h1
    rw [sisReplacementTrajectory_def,
      poissonPDMPTrajectory_zero hmono htend (sisFlow_zero hA hβ hδ h1)]
  rw [hcongr, ← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, hmp.map_eq]

private lemma continuousOn_sisFlow_time {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ContinuousOn (fun s ↦ sisFlow A β δ s x) (Ici 0) :=
  fun _ hx ↦
    (continuousOn_sisFlow hA hβ hδ).comp (continuous_id.prodMk continuous_const).continuousOn
      fun s _ ↦ ⟨Set.mem_univ s, hx⟩

private lemma norm_aggregateV_le_one_of_mem_unitCube [NeZero n₀] :
    ∀ x ∈ unitCube n₀, ‖aggregateV x‖ ≤ (1 : ℝ) := fun _ hx ↦ by
  have hmem := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp hx)
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

private lemma norm_sisDriftV_le_of_mem_unitCube [NeZero n₀] {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀,
      ‖sisDriftV A β δ x‖ ≤ 2 * (δ + β * ∑ i : Fin n₀, ∑ j : Fin n₀, A i j) := fun _ hx ↦ by
  rw [Real.norm_eq_abs]
  exact abs_sisDriftV_le_on_Icc hA hβ hδ (mem_unitCube.mp hx)

private lemma hasDerivWithinAt_aggregateV_sisFlow {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ aggregateV (sisFlow A β δ u x))
        (sisDriftV A β δ (sisFlow A β δ s x)) (Ici 0) s :=
  fun _ hx _ hs ↦
    hasDerivWithinAt_aggregateV_along_sis fun i ↦
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_sisFlow hA hβ hδ hx hs)) i

/-- **Almost-sure pathwise jump-drift decomposition on `sisReplacementTrajectory`**
(`\label{eq:integral_SDE_V}`, `\label{eq:SDE_V}`, `SIS.tex:355–366`):
for almost every sample path $\omega$ and every $t \ge 0$,
$$V(x(t)) - V(x(0)) = \int_0^t \omega_{\mathrm{SIS}}(x(s))\, ds +
  \sum_{k=0}^{N_t(\omega)-1}
    \bigl(V(Y_{k+1}(\omega)) - V(\Phi(\tau_k(\omega), Y_k(\omega)))\bigr).$$ -/
theorem ae_sisReplacement_aggregateV_decomp [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    let A := expectedAdjacency n₀ p
    let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀
    let Φ := sisFlow A β δ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    ∀ᵐ ω ∂pureReplacementMeasure ρ₀ μ ρ_Θ, ∀ t : ℝ, 0 ≤ t →
      aggregateV (X t ω) - aggregateV (X 0 ω) =
        (∫ s in (0 : ℝ)..t, sisDriftV A β δ (X s ω)) +
          ∑ k ∈ Finset.range (poissonPDMPCount ω t),
            (aggregateV (poissonPDMPPostJump Φ replacementJump ω (k + 1)) -
              aggregateV (Φ ((ω.2 k).1 : ℝ)
                (poissonPDMPPostJump Φ replacementJump ω k))) := by
  intro A β δ Φ X
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ β := by dsimp only [β]; rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hint : ∀ x ∈ unitCube n₀, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ sisDriftV A β δ (Φ u x)) volume 0 τ := fun x hx τ hτ ↦
    ((continuous_sisDriftV A β δ).comp_continuousOn
      ((continuousOn_sisFlow_time hA hβ hδ x hx).mono
        Icc_subset_Ici_self)).intervalIntegrable_of_Icc hτ
  rw [pureReplacementMeasure_def]
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ
      (replacementMarkMeasure n₀ ρ_Θ),
    ae_poissonPDMPPostJump_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀)
      (measurable_sisFlow A β δ) measurable_replacementJump hρ₀
      (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s)
      (ae_replacementJump_mem_unitCube hρΘ)] with ω ⟨hmono, htend⟩ hY t ht
  dsimp only [X]
  simp_rw [sisReplacementTrajectory_def]
  exact poissonPDMPTrajectory_pathwise_decomp hmono htend (fun x hx ↦ sisFlow_zero hA hβ hδ hx)
    hY (hasDerivWithinAt_aggregateV_sisFlow hA hβ hδ) hint ht

/-- Continuity on $[0, \infty)$ of the expected SIS drift
$t \mapsto \mathbb{E}[\omega(x(t))]$ along `sisReplacementTrajectory`. -/
theorem continuousOn_integral_sisDriftV_sisReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn
      (fun t ↦ ∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
        (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ)
      (Ici 0) := by
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  have hfn :
      (fun t ↦ ∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
          ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
        fun t ↦ ∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀)
          (poissonPDMPTrajectory
            (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
              (scaledRecoveryRate δBar n₀))
            replacementJump t ω)
          ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) :=
    funext fun t ↦ by simp only [sisReplacementTrajectory_def, pureReplacementMeasure_def]
  rw [hfn]
  exact continuousOn_integral_poissonPDMPTrajectory_of_continuousOn ρ₀ hμ
    (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀) (measurable_sisFlow _ _ _)
    measurable_replacementJump hρ₀ (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s)
    (ae_replacementJump_mem_unitCube hρΘ) (continuousOn_sisFlow_time hA hβ hδ)
    (continuous_sisDriftV _ _ _).measurable (norm_sisDriftV_le_of_mem_unitCube hA hβ hδ)
    (continuous_sisDriftV _ _ _).continuousOn

/-- **Exact first-moment Dynkin differential equation** on $[0, \infty)$ for the coupled
replacement-approximated SIS PDMP (`\label{eq:expected_SDE}`, `SIS.tex:378–386`):
for every $t \ge 0$,
$$\frac{d}{dt}\mathbb{E}[V(x(t))] = \mathbb{E}[\omega(x(t))] +
  \frac{\mu}{n_0}\bigl(\sigma^2 + m^2 - \mathbb{E}[V(x(t))]\bigr).$$ -/
theorem hasDerivWithinAt_integral_aggregateV_sisReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar s ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ)
      ((∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
          ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
        (μ / (n₀ : ℝ)) *
          (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 -
            ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
              ∂pureReplacementMeasure ρ₀ μ ρ_Θ))
      (Ici 0) t := by
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  have hψ := ae_replacementJump_mem_unitCube (n₀ := n₀) hρΘ
  have hψ_cont : ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ,
      ContinuousOn (fun x ↦ replacementJump x m) (unitCube n₀) :=
    ae_of_all _ fun m ↦ (continuous_replacementJump_left m).continuousOn
  have hdynkin := hasDerivWithinAt_integral_poissonPDMPTrajectory ρ₀ hμ
    (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀)
    (measurable_sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
      (scaledRecoveryRate δBar n₀))
    measurable_replacementJump hρ₀ (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s) hψ
    (fun x hx ↦ sisFlow_zero hA hβ hδ hx) (continuousOn_sisFlow_time hA hβ hδ) hψ_cont
    (continuous_aggregateV n₀).measurable (continuous_sisDriftV _ _ _).measurable
    norm_aggregateV_le_one_of_mem_unitCube (norm_sisDriftV_le_of_mem_unitCube hA hβ hδ)
    (continuous_aggregateV n₀).continuousOn (continuous_sisDriftV _ _ _).continuousOn
    (hasDerivWithinAt_aggregateV_sisFlow hA hβ hδ) ht
  simp_rw [integral_replacementMarkMeasure_aggregateV_sub ρ_Θ hρΘ] at hdynkin
  have hX_int : Integrable
      (fun ω ↦ aggregateV (poissonPDMPTrajectory
        (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀))
        replacementJump t ω))
      (poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)) :=
    Integrable.of_bound
      ((continuous_aggregateV n₀).measurable.comp
        (measurable_poissonPDMPTrajectory (measurable_sisFlow _ _ _)
          measurable_replacementJump t)).aestronglyMeasurable 1
      ((ae_poissonPDMPTrajectory_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ)
        (measurableSet_unitCube n₀) (measurable_sisFlow _ _ _) measurable_replacementJump hρ₀
        (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s) hψ).mono
        fun ω hω ↦ norm_aggregateV_le_one_of_mem_unitCube _ (hω t ht))
  rw [integral_const_mul, integral_sub (integrable_const _) hX_int, integral_const,
    probReal_univ, one_smul] at hdynkin
  have hfn :
      (fun s ↦ ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar s ω)
          ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
        fun s ↦ ∫ ω, aggregateV (poissonPDMPTrajectory
          (sisFlow (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
            (scaledRecoveryRate δBar n₀))
          replacementJump s ω)
          ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) :=
    funext fun s ↦ by simp only [sisReplacementTrajectory_def, pureReplacementMeasure_def]
  rw [hfn]
  convert hdynkin using 1
  simp only [sisReplacementTrajectory_def, pureReplacementMeasure_def]
  ring

/-- **Exact first-moment Dynkin differential equation** on $(0, \infty)$ for the coupled
replacement-approximated SIS PDMP (`\label{eq:expected_SDE}`, `SIS.tex:378–386`). -/
theorem hasDerivAt_integral_aggregateV_sisReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar s ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ)
      ((∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
          ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
        (μ / (n₀ : ℝ)) *
          (variance id ρ_Θ + (∫ θ, θ ∂ρ_Θ) ^ 2 -
            ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
              ∂pureReplacementMeasure ρ₀ μ ρ_Θ)) t :=
  (hasDerivWithinAt_integral_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar hρ₀ hρΘ
    ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Expected differential inequality along `sisReplacementTrajectory`**
(`\label{eq:expected_SDE}`, `\label{eq:SIS_ODE}`, `SIS.tex:386–390`):
for every $t \ge 0$, the exact Dynkin derivative of $\mathbb{E}[V(x(t))]$ satisfies
$$\mathbb{E}[\omega(x(t))] + \frac{\mu}{n_0}\bigl(\sigma^2 + m^2 - \mathbb{E}[V(x(t))]\bigr)
  \le \left(\frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}\right)\mathbb{E}[V(x(t))]
  + \frac{\mu(\sigma^2 + m^2)}{n_0}.$$ -/
theorem expected_sisReplacement_deriv_le [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let lam₁ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
    let m : ℝ := ∫ θ, θ ∂ρ_Θ
    let σSq : ℝ := variance id ρ_Θ
    (∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
        (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
        (μ / (n₀ : ℝ)) *
          (σSq + m ^ 2 -
            ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
              ∂pureReplacementMeasure ρ₀ μ ρ_Θ) ≤
      firstMomentRate n₀ (scaledInfectionRate βBar n₀) (scaledRecoveryRate δBar n₀) lam₁ μ *
          (∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
            ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
        (μ * (σSq + m ^ 2)) / (n₀ : ℝ) := by
  intro lam₁ m σSq
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos n₀).ne'
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  have hae :
      ∀ᵐ ω ∂pureReplacementMeasure ρ₀ μ ρ_Θ,
        sisReplacementTrajectory n₀ p βBar δBar t ω ∈ unitCube n₀ :=
    (ae_sisReplacementTrajectory_mem_unitCube ρ₀ μ ρ_Θ hp hβBar hδBar hρ₀ hρΘ).mono
      fun ω hω ↦ hω t ht
  have hX_meas := measurable_sisReplacementTrajectory n₀ p βBar δBar t
  have hV_int : Integrable (fun ω ↦ aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω))
      (pureReplacementMeasure ρ₀ μ ρ_Θ) :=
    Integrable.of_bound
      ((continuous_aggregateV n₀).measurable.comp hX_meas).aestronglyMeasurable 1
      (hae.mono fun ω hω ↦ norm_aggregateV_le_one_of_mem_unitCube _ hω)
  have hD_int : Integrable
      (fun ω ↦ sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
        (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω))
      (pureReplacementMeasure ρ₀ μ ρ_Θ) :=
    Integrable.of_bound
      ((continuous_sisDriftV _ _ _).measurable.comp hX_meas).aestronglyMeasurable
      (2 * (scaledRecoveryRate δBar n₀ +
        scaledInfectionRate βBar n₀ * ∑ i : Fin n₀, ∑ j : Fin n₀, expectedAdjacency n₀ p i j))
      (hae.mono fun ω hω ↦ norm_sisDriftV_le_of_mem_unitCube hA hβ hδ _ hω)
  have hdrift_le :
      (∫ ω, sisDriftV (expectedAdjacency n₀ p) (scaledInfectionRate βBar n₀)
          (scaledRecoveryRate δBar n₀) (sisReplacementTrajectory n₀ p βBar δBar t ω)
          ∂pureReplacementMeasure ρ₀ μ ρ_Θ) ≤
        2 * (scaledInfectionRate βBar n₀ * lam₁ - scaledRecoveryRate δBar n₀) *
          (∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
            ∂pureReplacementMeasure ρ₀ μ ρ_Θ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hD_int (hV_int.const_mul _) ?_
    exact hae.mono fun ω hω ↦
      sisDriftV_le (expectedAdjacency_isHermitian n₀ p) hA hβ _ (mem_unitCube.mp hω)
  have hrew :
      2 * (scaledInfectionRate βBar n₀ * lam₁ - scaledRecoveryRate δBar n₀) *
          (∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
            ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
          (μ / (n₀ : ℝ)) *
            (σSq + m ^ 2 -
              ∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
                ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
        firstMomentRate n₀ (scaledInfectionRate βBar n₀) (scaledRecoveryRate δBar n₀) lam₁ μ *
            (∫ ω, aggregateV (sisReplacementTrajectory n₀ p βBar δBar t ω)
              ∂pureReplacementMeasure ρ₀ μ ρ_Θ) +
          (μ * (σSq + m ^ 2)) / (n₀ : ℝ) := by
    rw [firstMomentRate_def]
    field_simp [hn']
    ring
  linarith

end SisReplacementPDMP

/-! ### Section V: Transient Bound and Theorem 1 (Asymptotic First-Moment Upper Bound) -/

section Theorem1

variable {n₀ : ℕ}

/-- **Transient First-Moment Upper Bound** (`\label{eq:solution_ODE_SIS}`, `SIS.tex:394–398`):
directly on the replacement-approximated SIS PDMP `sisReplacementTrajectory` under
`pureReplacementMeasure ρ₀ μ ρ_Θ`, under the stability condition
$\bar{\lambda}_1 \frac{\beta}{\delta} < 1$ and $\mu > 0$, for every $t \ge 0$,
$$\mathbb{E}[V(x(t))] \le
  \left(\mathbb{E}[V_0] - \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \delta - 2 n_0 \beta
    \bar{\lambda}_1}\right)
  e^{\left(\frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}\right) t}
  + \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \delta - 2 n_0 \beta \bar{\lambda}_1}.$$ -/
theorem expectation_aggregateV_le_transient [NeZero n₀]
    {ρ₀ : Measure (Fin n₀ → ℝ)} [IsProbabilityMeasure ρ₀]
    {ρ_Θ : Measure ℝ} [IsProbabilityMeasure ρ_Θ]
    {βBar δBar p μ : ℝ} (hβBar : 0 ≤ βBar) (hδBar : 0 < δBar)
    (hp : 0 ≤ p) (hμ : 0 < μ)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀)
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    (hstab :
      (expectedAdjacency_isHermitian n₀ p).maxEigenvalue *
        (scaledInfectionRate βBar n₀ / scaledRecoveryRate δBar n₀) < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀
    let lam₁ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
    let EV₀ : ℝ := ∫ x₀, aggregateV x₀ ∂ρ₀
    let m : ℝ := ∫ θ, θ ∂ρ_Θ
    let σSq : ℝ := variance id ρ_Θ
    (∫ ω, aggregateV (X t ω) ∂P) ≤
      firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m t := by
  intro P X β δ lam₁ EV₀ m σSq
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_pos.ne'
  have hA := expectedAdjacency_isHermitian n₀ p
  have hδ : 0 < δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hstab' : β * lam₁ - δ < 0 := (stability_condition_iff hA hδ).mp hstab
  let u : ℝ → ℝ := fun s ↦ ∫ ω, aggregateV (X s ω) ∂P
  let u' : ℝ → ℝ := fun s ↦
    (∫ ω, sisDriftV (expectedAdjacency n₀ p) β δ (X s ω) ∂P) +
      (μ / (n₀ : ℝ)) * (σSq + m ^ 2 - u s)
  let r : ℝ := firstMomentRate n₀ β δ lam₁ μ
  let c : ℝ := (μ * (σSq + m ^ 2)) / (n₀ : ℝ)
  have hr : r < 0 := firstMomentRate_neg hn₀_pos hstab' hμ
  have hu_cont_Ici : ContinuousOn u (Ici 0) := fun τ hτ ↦
    (hasDerivWithinAt_integral_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ
      hτ).continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) := hu_cont_Ici.mono Icc_subset_Ici_self
  have hdrift_cont :
      ContinuousOn (fun s ↦ ∫ ω, sisDriftV (expectedAdjacency n₀ p) β δ (X s ω) ∂P) (Ici 0) :=
    continuousOn_integral_sisDriftV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ
  have hu'_cont : ContinuousOn u' (Icc 0 t) :=
    (hdrift_cont.mono Icc_subset_Ici_self).add
      (continuousOn_const.mul (continuousOn_const.sub hu_cont))
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ := fun τ hτ ↦
    hasDerivAt_integral_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ hτ.1
  have hbound : ∀ τ ∈ Ioo 0 t, u' τ ≤ r * u τ + c := fun τ hτ ↦
    expected_sisReplacement_deriv_le ρ₀ μ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ hτ.1.le
  have hcomp : u t ≤ (u 0 + c / r) * Real.exp (r * t) - c / r :=
    scalar_linear_comparison_neg_of_Ioo ht hr hu_cont hu'_cont hderiv hbound
  have hu0 : u 0 = EV₀ :=
    integral_sisReplacementTrajectory_zero ρ₀ μ ρ_Θ hp hβBar hδBar.le hρ₀
      (continuous_aggregateV n₀).measurable
  have hcr : -(c / r) = firstMomentEquilibrium n₀ β δ lam₁ μ σSq m := by
    dsimp only [c, r]
    rw [firstMomentRate_def, firstMomentEquilibrium_def]
    have hnum : 2 * (n₀ : ℝ) * β * lam₁ - 2 * (n₀ : ℝ) * δ - μ =
        -(μ + 2 * (n₀ : ℝ) * δ - 2 * (n₀ : ℝ) * β * lam₁) := by ring
    rw [hnum, div_div_div_cancel_right₀ hn', div_neg, neg_neg]
  have hcr' : c / r = -firstMomentEquilibrium n₀ β δ lam₁ μ σSq m := by linarith
  rw [hu0, hcr'] at hcomp
  rw [firstMomentTransientBound_def]
  dsimp only [u, r] at hcomp ⊢
  linarith

/-- **Theorem 1 (Expectation)** (`\label{thm:limits_expectation_SIS_fixed}`,
`\label{eq:SIS_limit}`, `SIS.tex:369–400`):
consider the coupled replacement-approximated SIS PDMP `sisReplacementTrajectory` under
`pureReplacementMeasure ρ₀ μ ρ_Θ` on the fixed expected Erdős–Rényi network
$\bar{A} = p(\mathds{1}_{n_0}\mathds{1}_{n_0}^T - I_{n_0})$ (Assumption 3,
`\label{ass:invariant_connections}`) with scaled parameters $\delta = \bar{\delta}$ and
$\beta = n_0^{-1} \bar{\beta}$ satisfying the stability condition
$\bar{\lambda}_1 \frac{\beta}{\delta} < 1$ (`\label{eq:stability_condition_graph}`), subject to
homogeneous Poisson replacements of rate $\mu > 0$ with replacement variable
$\Theta \sim \rho_\Theta$ supported on $[0, 1]$ of mean $m$ and variance $\sigma^2$
(Assumption 4, `\label{ass:replacement_poisson_process}`). Then the aggregate function
$V(x(t))$ satisfies:
$$\limsup_{t \to \infty} \mathbb{E}[V(x(t))] \le
  \frac{\mu(\sigma^2 + m^2)}{\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)}.$$ -/
theorem thm_limits_expectation_SIS_fixed [NeZero n₀]
    {ρ₀ : Measure (Fin n₀ → ℝ)} [IsProbabilityMeasure ρ₀]
    {ρ_Θ : Measure ℝ} [IsProbabilityMeasure ρ_Θ]
    {βBar δBar p μ : ℝ} (hβBar : 0 ≤ βBar) (hδBar : 0 < δBar)
    (hp : 0 ≤ p) (hμ : 0 < μ)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀)
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    (hstab :
      (expectedAdjacency_isHermitian n₀ p).maxEigenvalue *
        (scaledInfectionRate βBar n₀ / scaledRecoveryRate δBar n₀) < 1) :
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    let m : ℝ := ∫ θ, θ ∂ρ_Θ
    let σSq : ℝ := variance id ρ_Θ
    atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ ∫ ω, aggregateV (X t ω) ∂P) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ ∫ ω, aggregateV (X t ω) ∂P) ∧
      limsup (fun t ↦ ∫ ω, aggregateV (X t ω) ∂P) atTop ≤
        firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m := by
  intro P X m σSq
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  let β : ℝ := scaledInfectionRate βBar n₀
  let δ : ℝ := scaledRecoveryRate δBar n₀
  let hA := expectedAdjacency_isHermitian n₀ p
  let lam₁ : ℝ := hA.maxEigenvalue
  let EV₀ : ℝ := ∫ x₀, aggregateV x₀ ∂ρ₀
  have hδ : 0 < δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hstab' : β * lam₁ - δ < 0 := (stability_condition_iff hA hδ).mp hstab
  have hr : firstMomentRate n₀ β δ lam₁ μ < 0 := firstMomentRate_neg hn₀_pos hstab' hμ
  have h_nonneg : ∀ t ≥ 0, 0 ≤ ∫ ω, aggregateV (X t ω) ∂P := fun t _ ↦
    integral_nonneg fun ω ↦ aggregateV_nonneg (X t ω)
  have h_le : ∀ t ≥ 0,
      (∫ ω, aggregateV (X t ω) ∂P) ≤
        firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m t := fun t ht ↦
    expectation_aggregateV_le_transient hβBar hδBar hp hμ hρ₀ hρΘ hstab ht
  have hv_tendsto :
      Tendsto (firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m) atTop
        (𝓝 (firstMomentAsymptoticBound n₀ βBar δBar p μ σSq m)) := by
    rw [← firstMomentEquilibrium_eq_asymptoticBound hp βBar δBar μ σSq m]
    change Tendsto (firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m) atTop
      (𝓝 (firstMomentEquilibrium n₀ β δ lam₁ μ σSq m))
    rw [show firstMomentTransientBound n₀ EV₀ β δ lam₁ μ σSq m = _ from
      funext (firstMomentTransientBound_def n₀ EV₀ β δ lam₁ μ σSq m)]
    have hexp :
        Tendsto (fun t ↦ Real.exp (firstMomentRate n₀ β δ lam₁ μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
    have hmul :
        Tendsto (fun t ↦
          (EV₀ - firstMomentEquilibrium n₀ β δ lam₁ μ σSq m) *
            Real.exp (firstMomentRate n₀ β δ lam₁ μ * t)) atTop (𝓝 0) := by
      simpa using hexp.const_mul (EV₀ - firstMomentEquilibrium n₀ β δ lam₁ μ σSq m)
    convert hmul.add_const (firstMomentEquilibrium n₀ β δ lam₁ μ σSq m) using 2
    ring
  exact limsup_le_of_nonneg_of_le_tendsto h_nonneg h_le hv_tendsto

end Theorem1

end Papers.arxiv_2403_16727
