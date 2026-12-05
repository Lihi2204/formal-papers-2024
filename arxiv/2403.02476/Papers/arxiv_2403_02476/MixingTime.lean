module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v1), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2403_02476.MDP

/-!
# Stationary Distributions, Geometric Mixing Times, and Path-Space Conditioning

This module formalizes Assumption `\ref{ass:aperiodic}`, Definition `\ref{def:mix}`, the
logarithmic mixing-time bound $\tau_\epsilon = O(\log(1/\epsilon))$, Remark 1 (existence of a
constant step-size satisfying $\alpha \tau_\alpha \le c$), and the multi-step Markov conditional
expectation identities on canonical path space `ℕ → S` for Aritra Mitra, *"A Simple Finite-Time
Analysis of TD Learning with Linear Function Approximation"* (`arXiv:2403.02476v1`):

1. **Unique positive stationary distribution (`FiniteMDP.stationaryDist`)**: for any policy
   $\mu$ whose transition matrix $P_\mu$ is irreducible on a nonempty finite state space
   $\mathcal{S}$, $P_\mu$ admits a unique stationary probability distribution $\pi$ with
   $\pi(s) > 0$ for every $s \in \mathcal{S}$.
2. **Geometric total-variation mixing**: for any irreducible and aperiodic (hence primitive)
   row-stochastic matrix $P$ on a nonempty finite state space, total-variation distance satisfies
   `maxTvDist P π (s + t) ≤ 2 * maxTvDist P π s * maxTvDist P π t` and decays geometrically,
   yielding an explicit constant $K_{\mathrm{prim}} > 0$ such that
   `maxTvDist P π n ≤ ε` whenever $K_{\mathrm{prim}} \log(1/\epsilon) \le n$
   ($\epsilon \in (0, 1/2]$).
3. **Mixing times (`mixingTimeTD`, `mixingTimeSA`, `\ref{def:mix}`)**: formalization of
   $\tau_\epsilon$ for both TD(0) under Markovian transition sampling and general Markov-chain
   stochastic approximation, including nonemptiness, `1 ≤ τ_ε`, conditional-expectation error
   bounds, antitonicity in $\epsilon$, the logarithmic growth bound
   $\tau_\epsilon \le K_{\mathrm{mix}} \log(1/\epsilon)$ for $\epsilon \in (0, 1/2]$, and
   existence of $\alpha > 0$ with $\alpha \tau_\alpha \le c$ for any target $c > 0$.
4. **Prefix factorization and path-space conditional expectations**: a lightweight predicate
   `FactorsThroughPrefix N f` for path functionals depending only on coordinates `0, …, N` (giving
   automatic adaptedness to `Filtration.piLE N`, uniform boundedness, and integrability), together
   with multi-step Markov conditional expectation identities for both TD(0) transition pairs
   `(ω (m + k), ω (m + k + 1))` and single-step Markov chain observations `ω (m + k)`.

## Main declarations

- `Papers.«arxiv-2403.02476».FiniteMDP.stationaryDist`,
  `FiniteMDP.isProbDist_stationaryDist`, `FiniteMDP.isStationaryMeasure_stationaryDist`,
  `FiniteMDP.stationaryDist_pos`.
- `Papers.«arxiv-2403.02476».stochasticKernel`,
  `Papers.«arxiv-2403.02476».integral_pow_stochasticKernel`.
- `Papers.«arxiv-2403.02476».maxTvDist_add_le`,
  `Papers.«arxiv-2403.02476».exists_log_rate_maxTvDist`.
- `Papers.«arxiv-2403.02476».mixingTimeSA`, `Papers.«arxiv-2403.02476».mixingTimeTD`,
  `Papers.«arxiv-2403.02476».one_le_mixingTimeTD`,
  `Papers.«arxiv-2403.02476».norm_condExp_tdDirection_sub_le`,
  `Papers.«arxiv-2403.02476».mixingTimeTD_antitone`,
  `Papers.«arxiv-2403.02476».exists_mixingTimeTD_le_mul_log`,
  `Papers.«arxiv-2403.02476».exists_stepSize_mul_mixingTimeTD_le`,
  `Papers.«arxiv-2403.02476».one_le_mixingTimeSA`,
  `Papers.«arxiv-2403.02476».norm_condExp_sa_sub_le`,
  `Papers.«arxiv-2403.02476».mixingTimeSA_antitone`,
  `Papers.«arxiv-2403.02476».exists_mixingTimeSA_le_mul_log`.
- `Papers.«arxiv-2403.02476».FactorsThroughPrefix`,
  `Papers.«arxiv-2403.02476».condExp_piLE_tdDirection`,
  `Papers.«arxiv-2403.02476».condExp_piLE_saDirection`.

## Source correspondence

- `main.tex` (Section 2, Assumption `\ref{ass:aperiodic}`,
  Definition `\ref{def:mix}`, lines 110--129; Section 3, Lemma `\ref{lemma:mixing}`,
  lines 286--300; Remark 1, lines 340--349; Section 4, Theorem `\ref{thm:nonlinearSA}`,
  lines 415--420).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

/-! ### 1. Unique Positive Stationary Distribution and Stochastic Kernels -/

section StationaryDistribution

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
  (M : FiniteMDP S A) (μ : S → A)

/-- Unique stationary probability distribution $\pi$ of the Markov chain induced by policy
$\mu$ under irreducibility (Assumption `\ref{ass:aperiodic}`). -/
noncomputable def FiniteMDP.stationaryDist (hIrr : (M.policyMatrix μ).IsIrreducible) : S → ℝ :=
  (hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)).stationary

/-- Definitional equality for `FiniteMDP.stationaryDist`. -/
lemma FiniteMDP.stationaryDist_def (hIrr : (M.policyMatrix μ).IsIrreducible) :
    M.stationaryDist μ hIrr =
      (hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)).stationary := rfl

/-- `FiniteMDP.stationaryDist` is a probability distribution on `S`. -/
theorem FiniteMDP.isProbDist_stationaryDist (hIrr : (M.policyMatrix μ).IsIrreducible) :
    IsProbDist (M.stationaryDist μ hIrr) :=
  (hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)).isProbDist_stationary

/-- `FiniteMDP.stationaryDist` is stationary for `M.policyMatrix μ` ($\pi^\top P_\mu = \pi^\top$).
-/
theorem FiniteMDP.isStationaryMeasure_stationaryDist (hIrr : (M.policyMatrix μ).IsIrreducible) :
    IsStationaryMeasure (M.policyMatrix μ) (M.stationaryDist μ hIrr) :=
  (hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)).isStationaryMeasure_stationary

/-- Any stationary probability distribution for `M.policyMatrix μ` equals
`M.stationaryDist μ hIrr`. -/
theorem FiniteMDP.eq_stationaryDist_of_isStationaryMeasure
    (hIrr : (M.policyMatrix μ).IsIrreducible) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π) :
    π = M.stationaryDist μ hIrr :=
  (hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)).eq_stationary hπ_prob hπ_stat

/-- Every state has strictly positive stationary probability ($\pi(s) > 0$) when $P_\mu$ is
irreducible. -/
theorem FiniteMDP.stationaryDist_pos (hIrr : (M.policyMatrix μ).IsIrreducible) (s : S) :
    0 < M.stationaryDist μ hIrr s := by
  let hUni := hIrr.isUnichain (M.isStochasticMatrix_policyMatrix μ)
  rw [FiniteMDP.stationaryDist_def, hUni.stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ hUni]
  exact Set.mem_univ s

end StationaryDistribution

section StochasticKernelHelpers

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical Markov transition kernel on `S` associated with any row-stochastic matrix `P`. -/
noncomputable def stochasticKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : Kernel S S :=
  Matrix.rowStochastic.toKernel hP.toRowStochastic

/-- Definitional equality for `stochasticKernel`. -/
lemma stochasticKernel_def [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    stochasticKernel hP = Matrix.rowStochastic.toKernel hP.toRowStochastic := rfl

instance isMarkovKernel_stochasticKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : IsMarkovKernel (stochasticKernel hP) := by
  rw [stochasticKernel_def]
  infer_instance

/-- Integration against the $t$-step kernel `(stochasticKernel hP) ^ t` equals `(P ^ t) *ᵥ f`. -/
theorem integral_pow_stochasticKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) (f : S → ℝ) (s : S) :
    ∫ y : S, f y ∂(((stochasticKernel hP) ^ t) s) = ((P ^ t) *ᵥ f) s := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [Measure.real_def, stochasticKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    hP.coe_toRowStochastic_pow_apply]

end StochasticKernelHelpers

/-! ### 2. Geometric Total-Variation Mixing of Primitive Stochastic Matrices -/

section GeometricMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Submultiplicative semigroup bound for worst-case total-variation distance:
$d_{\mathrm{TV}}(P^{s+t}, \pi) \le 2\,d_{\mathrm{TV}}(P^s, \pi)\,d_{\mathrm{TV}}(P^t, \pi)$. -/
theorem maxTvDist_add_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) (s t : ℕ) :
    P.maxTvDist π (s + t) ≤ 2 * P.maxTvDist π s * P.maxTvDist π t := by
  have hstat_t : π ᵥ* P ^ t = π := by
    induction t with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_stat]
  have hbound : 0 ≤ 2 * P.maxTvDist π s * P.maxTvDist π t :=
    mul_nonneg (mul_nonneg (by norm_num) (Matrix.maxTvDist_nonneg P π s))
      (Matrix.maxTvDist_nonneg P π t)
  refine Matrix.maxTvDist_le_of_forall hbound fun ν hν ↦ ?_
  set μs : S → ℝ := ν ᵥ* P ^ s
  have hPs := hP.pow s
  have hsum_μs : ∑ x : S, μs x = 1 := by
    simp only [μs, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hPs.row_sum, mul_one, hν.sum_eq_one]
  have hsum_zero : ∑ x : S, (μs x - π x) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_μs, hπ_prob.sum_eq_one, sub_self]
  have hdiff (y : S) :
      (ν ᵥ* P ^ (s + t)) y - π y = ∑ x : S, (μs x - π x) * ((P ^ t) x y - π y) := by
    have hmul : (ν ᵥ* P ^ (s + t)) y = ∑ x : S, μs x * (P ^ t) x y := by
      rw [pow_add, ← Matrix.vecMul_vecMul]
      rfl
    have hstat_y : π y = ∑ x : S, π x * (P ^ t) x y := by
      have := congrFun hstat_t.symm y
      simpa [Matrix.vecMul, dotProduct] using this
    calc (ν ᵥ* P ^ (s + t)) y - π y
        = ∑ x : S, μs x * (P ^ t) x y - ∑ x : S, π x * (P ^ t) x y := by rw [hmul, hstat_y]
      _ = ∑ x : S, (μs x - π x) * (P ^ t) x y - (∑ x : S, (μs x - π x)) * π y := by
          rw [hsum_zero, zero_mul, sub_zero, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      _ = ∑ x : S, (μs x - π x) * ((P ^ t) x y - π y) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
  have htv_s : ∑ x : S, |μs x - π x| ≤ 2 * P.maxTvDist π s := by
    have hle := Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π s hν
    rw [tvDistVec_apply] at hle
    linarith
  have htv_t (x : S) : ∑ y : S, |(P ^ t) x y - π y| ≤ 2 * P.maxTvDist π t := by
    have hle : tvDistVec ((P ^ t) x) π ≤ P.maxTvDist π t := by
      change tvDistVec ((P ^ t).row x) π ≤ P.maxTvDist π t
      simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using
        Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single x)
    rw [tvDistVec_apply] at hle
    linarith
  have habs_sum :
      ∑ y : S, |(ν ᵥ* P ^ (s + t)) y - π y| ≤ 4 * P.maxTvDist π s * P.maxTvDist π t := by
    calc ∑ y : S, |(ν ᵥ* P ^ (s + t)) y - π y|
        = ∑ y : S, |∑ x : S, (μs x - π x) * ((P ^ t) x y - π y)| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hdiff y]
      _ ≤ ∑ y : S, ∑ x : S, |(μs x - π x) * ((P ^ t) x y - π y)| :=
          Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
      _ = ∑ x : S, |μs x - π x| * ∑ y : S, |(P ^ t) x y - π y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [abs_mul, Finset.mul_sum]
      _ ≤ ∑ x : S, |μs x - π x| * (2 * P.maxTvDist π t) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (htv_t x) (abs_nonneg _)
      _ = (2 * P.maxTvDist π t) * ∑ x : S, |μs x - π x| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 * P.maxTvDist π t) * (2 * P.maxTvDist π s) :=
          mul_le_mul_of_nonneg_left htv_s (mul_nonneg (by norm_num) (Matrix.maxTvDist_nonneg P π t))
      _ = 4 * P.maxTvDist π s * P.maxTvDist π t := by ring
  rw [tvDistVec_apply]
  linarith

/-- Logarithmic mixing rate for any irreducible and aperiodic row-stochastic matrix:
there exists $K_{\mathrm{prim}} > 0$ such that for all $\epsilon \in (0, 1/2]$ and all
$n \ge K_{\mathrm{prim}} \log(1/\epsilon)$, `P.maxTvDist π n ≤ ε`. -/
theorem exists_log_rate_maxTvDist {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {π : S → ℝ}
    (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) :
    ∃ Kprim > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∀ n : ℕ, Kprim * Real.log (1 / ε) ≤ n → P.maxTvDist π n ≤ ε := by
  have hPrim : P.IsPrimitive := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr
    ⟨hIrr, hAp⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (hPrim.tendsto_maxTvDist hP hπ_stat hπ_prob) (1 / 4) (by norm_num)
  set k₀ : ℕ := max 1 N₀
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀)
  have hk₀_tv : P.maxTvDist π k₀ ≤ 1 / 4 := by
    have h := hN₀ k₀ (le_max_right 1 N₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg P π k₀)] at h
    exact h.le
  have hhalf_pow : ∀ q : ℕ, P.maxTvDist π (q * k₀) ≤ (1 / 2 : ℝ) ^ q := by
    intro q
    induction q with
    | zero =>
      rw [zero_mul, pow_zero]
      exact Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦ by
        simpa [Matrix.vecMul, dotProduct] using tvDistVec_le_one hν hπ_prob
    | succ q ih =>
      have hmul : (q + 1) * k₀ = q * k₀ + k₀ := by ring
      rw [hmul, pow_succ]
      calc P.maxTvDist π (q * k₀ + k₀)
          ≤ 2 * P.maxTvDist π (q * k₀) * P.maxTvDist π k₀ :=
            maxTvDist_add_le hP hπ_stat hπ_prob (q * k₀) k₀
        _ ≤ 2 * (1 / 2 : ℝ) ^ q * (1 / 4 : ℝ) := by
            refine mul_le_mul ?_ hk₀_tv (Matrix.maxTvDist_nonneg P π k₀)
              (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) q))
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ q * (1 / 2 : ℝ) := by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (k₀ : ℝ) / Real.log 2, by positivity, fun {ε} hε hε_half n hn ↦ ?_⟩
  set q : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 2)
  have hinv_ge_two : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlog_ge_log2 : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinv_ge_two
  have hratio_ge_one : 1 ≤ Real.log (1 / ε) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlog_ge_log2
  have hq_lt : (q : ℝ) < Real.log (1 / ε) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hratio_ge_one)
  have hqk_le_n : q * k₀ ≤ n := by
    have hcast : ((q * k₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (q : ℝ) * (k₀ : ℝ)
          ≤ (2 * (Real.log (1 / ε) / Real.log 2)) * (k₀ : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k₀)
            linarith
        _ = (2 * (k₀ : ℝ) / Real.log 2) * Real.log (1 / ε) := by ring
        _ ≤ (n : ℝ) := hn
    exact Nat.cast_le.mp hcast
  have hpow_le_ε : (1 / 2 : ℝ) ^ q ≤ ε := by
    have hq_ge : Real.log (1 / ε) / Real.log 2 ≤ (q : ℝ) := Nat.le_ceil _
    have hlog_half : Real.log ((1 / 2 : ℝ) ^ q) ≤ Real.log ε := by
      rw [Real.log_pow, one_div, Real.log_inv]
      have hmul : Real.log (1 / ε) ≤ (q : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hq_ge
      rw [one_div, Real.log_inv] at hmul
      linarith
    exact (Real.log_le_log_iff (by positivity) hε).mp hlog_half
  exact (Matrix.maxTvDist_antitone hP hπ_stat hqk_le_n).trans ((hhalf_pow q).trans hpow_le_ε)

end GeometricMixing

/-! ### 3. Definition `\ref{def:mix}`: TD(0) and General SA Mixing Times -/

section MixingTimeDefs

section GeneralSA

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- Mixing time $\tau_\epsilon$ (`\label{def:mix}`) for a finite-state Markov chain with
transition matrix $P$, stationary distribution $\pi$, and update field
$g : \mathbb{R}^d \times \mathcal{X} \to \mathbb{R}^d$. -/
noncomputable def mixingTimeSA (P : Matrix X X ℝ) (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
    ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1)}

/-- Definitional equality for `mixingTimeSA`. -/
lemma mixingTimeSA_def (P : Matrix X X ℝ) (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    mixingTimeSA P π g ε =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
        ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1)} := rfl

/-- Auxiliary norm bound for expectations against any vector with zero sum. -/
lemma norm_sum_sub_smul_le {Y : Type*} [Fintype Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : Y → ℝ} {v : Y → E} {M : ℝ} (hM : ∀ y : Y, ‖v y‖ ≤ M) :
    ‖(∑ y : Y, p y • v y) - ∑ y : Y, q y • v y‖ ≤ (∑ y : Y, |p y - q y|) * M := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc ‖∑ y : Y, (p y - q y) • v y‖
      ≤ ∑ y : Y, ‖(p y - q y) • v y‖ := norm_sum_le _ _
    _ = ∑ y : Y, |p y - q y| * ‖v y‖ :=
        Finset.sum_congr rfl fun y _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ y : Y, |p y - q y| * M :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    _ = (∑ y : Y, |p y - q y|) * M := (Finset.sum_mul _ _ _).symm

/-- Logarithmic growth bound and nonemptiness for `mixingTimeSA` under geometric TV mixing and
linear growth of `g`. -/
theorem exists_mixingTimeSA_le_mul_log {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {π : X → ℝ}
    (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL_pos : 0 < L) (hg : ∀ θ x, ‖g θ x‖ ≤ L * (‖θ‖ + 1)) :
    (∀ {ε : ℝ}, 0 < ε →
      {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
        ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤
          ε * (‖θ‖ + 1)}.Nonempty) ∧
    (∃ Kmix > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      (mixingTimeSA P π g ε : ℝ) ≤ Kmix * Real.log (1 / ε)) := by
  obtain ⟨Kprim, hKprim, hrate⟩ := exists_log_rate_maxTvDist hP hIrr hAp hπ_stat hπ_prob
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2L_ge : (1 : ℝ) ≤ max 2 (2 * L) := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 (2 * L))
  have h2L_pos : 0 < max 2 (2 * L) := by positivity
  have hnonempty : ∀ {ε : ℝ}, 0 < ε →
      {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
        ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤
          ε * (‖θ‖ + 1)}.Nonempty := by
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / max 2 (2 * L))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε h2L_pos)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    set t₀ : ℕ := max 1 (Nat.ceil (Kprim * Real.log (1 / δ)))
    refine ⟨t₀, le_max_left 1 _, fun k hk θ x₀ ↦ ?_⟩
    have hkn : Kprim * Real.log (1 / δ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hk))
    have htv_k : P.maxTvDist π k ≤ δ := hrate hδ_pos hδ_half k hkn
    have htv_row : ∑ x : X, |(P ^ k) x₀ x - π x| ≤ 2 * δ := by
      have hle : tvDistVec ((P ^ k) x₀) π ≤ P.maxTvDist π k := by
        change tvDistVec ((P ^ k).row x₀) π ≤ P.maxTvDist π k
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using
          Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π k (isProbDist_pi_single x₀)
      rw [tvDistVec_apply] at hle
      linarith
    have hnorm :
        ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - ∑ x : X, π x • g θ x‖ ≤
          (∑ x : X, |(P ^ k) x₀ x - π x|) * (L * (‖θ‖ + 1)) :=
      norm_sum_sub_smul_le fun x ↦ hg θ x
    calc ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - ∑ x : X, π x • g θ x‖
        ≤ (2 * δ) * (L * (‖θ‖ + 1)) :=
          hnorm.trans (mul_le_mul_of_nonneg_right htv_row
            (mul_nonneg hL_pos.le (by positivity)))
      _ = ((2 * L) * δ) * (‖θ‖ + 1) := by ring
      _ ≤ (max 2 (2 * L) * (ε / max 2 (2 * L))) * (‖θ‖ + 1) := by
          gcongr
          · exact le_max_right 2 (2 * L)
          · exact min_le_right _ _
      _ = ε * (‖θ‖ + 1) := by
          rw [mul_div_cancel₀ _ h2L_pos.ne']
  refine ⟨hnonempty, ?_⟩
  set C_L : ℝ := 1 + Real.log (max 2 (2 * L)) / Real.log 2
  have hC_L_pos : 0 < C_L := by
    have : 0 ≤ Real.log (max 2 (2 * L)) := Real.log_nonneg h2L_ge
    positivity
  refine ⟨(Kprim + 1 / Real.log 2) * C_L, by positivity, fun {ε} hε hε_half ↦ ?_⟩
  set δ : ℝ := min (1 / 2) (ε / max 2 (2 * L))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε h2L_pos)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  set t₀ : ℕ := Nat.ceil (Kprim * Real.log (1 / δ))
  have hinv_δ : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
  have hlog_δ_ge : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) hinv_δ
  have hKlog_pos : 0 < Kprim * Real.log (1 / δ) :=
    mul_pos hKprim (lt_of_lt_of_le hlog2_pos hlog_δ_ge)
  have ht₀_ge_one : 1 ≤ t₀ := Nat.ceil_pos.mpr hKlog_pos
  have ht₀_mem : t₀ ∈ {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1)} := by
    refine ⟨ht₀_ge_one, fun k hk θ x₀ ↦ ?_⟩
    have hkn : Kprim * Real.log (1 / δ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have htv_k : P.maxTvDist π k ≤ δ := hrate hδ_pos hδ_half k hkn
    have htv_row : ∑ x : X, |(P ^ k) x₀ x - π x| ≤ 2 * δ := by
      have hle : tvDistVec ((P ^ k) x₀) π ≤ P.maxTvDist π k := by
        change tvDistVec ((P ^ k).row x₀) π ≤ P.maxTvDist π k
        simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using
          Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π k (isProbDist_pi_single x₀)
      rw [tvDistVec_apply] at hle
      linarith
    have hnorm :
        ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - ∑ x : X, π x • g θ x‖ ≤
          (∑ x : X, |(P ^ k) x₀ x - π x|) * (L * (‖θ‖ + 1)) :=
      norm_sum_sub_smul_le fun x ↦ hg θ x
    calc ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - ∑ x : X, π x • g θ x‖
        ≤ (2 * δ) * (L * (‖θ‖ + 1)) :=
          hnorm.trans (mul_le_mul_of_nonneg_right htv_row
            (mul_nonneg hL_pos.le (by positivity)))
      _ = ((2 * L) * δ) * (‖θ‖ + 1) := by ring
      _ ≤ (max 2 (2 * L) * (ε / max 2 (2 * L))) * (‖θ‖ + 1) := by
          gcongr
          · exact le_max_right 2 (2 * L)
          · exact min_le_right _ _
      _ = ε * (‖θ‖ + 1) := by
          rw [mul_div_cancel₀ _ h2L_pos.ne']
  have hinv_eps : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlog_eps_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) hinv_eps
  have hlog_δ_le : Real.log (1 / δ) ≤ C_L * Real.log (1 / ε) := by
    have hinv_le : 1 / δ ≤ max 2 (2 * L) * (1 / ε) := by
      rcases min_cases (1 / 2 : ℝ) (ε / max 2 (2 * L)) with ⟨hδ_eq, _⟩ | ⟨hδ_eq, _⟩
      · have hδ_eq' : δ = 1 / 2 := hδ_eq
        rw [hδ_eq', one_div_div]
        have h2_le : (2 : ℝ) ≤ max 2 (2 * L) := le_max_left 2 (2 * L)
        nlinarith
      · have hδ_eq' : δ = ε / max 2 (2 * L) := hδ_eq
        rw [hδ_eq', one_div_div, div_eq_mul_inv, one_div]
    calc Real.log (1 / δ)
        ≤ Real.log (max 2 (2 * L) * (1 / ε)) :=
          Real.log_le_log (one_div_pos.mpr hδ_pos) hinv_le
      _ = Real.log (max 2 (2 * L)) + Real.log (1 / ε) :=
          Real.log_mul h2L_pos.ne' (one_div_pos.mpr hε).ne'
      _ ≤ (Real.log (max 2 (2 * L)) / Real.log 2) * Real.log (1 / ε) + Real.log (1 / ε) := by
          have hdiv_le : Real.log (max 2 (2 * L)) ≤
              (Real.log (max 2 (2 * L)) / Real.log 2) * Real.log (1 / ε) := by
            calc Real.log (max 2 (2 * L))
                = (Real.log (max 2 (2 * L)) / Real.log 2) * Real.log 2 :=
                  (div_mul_cancel₀ _ hlog2_pos.ne').symm
              _ ≤ (Real.log (max 2 (2 * L)) / Real.log 2) * Real.log (1 / ε) :=
                  mul_le_mul_of_nonneg_left hlog_eps_ge
                    (div_nonneg (Real.log_nonneg h2L_ge) hlog2_pos.le)
          linarith
      _ = C_L * Real.log (1 / ε) := by ring
  calc (mixingTimeSA P π g ε : ℝ)
      ≤ (t₀ : ℝ) := Nat.cast_le.mpr (Nat.sInf_le ht₀_mem)
    _ ≤ Kprim * Real.log (1 / δ) + 1 := (Nat.ceil_lt_add_one hKlog_pos.le).le
    _ ≤ (Kprim + 1 / Real.log 2) * Real.log (1 / δ) := by
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log (1 / δ) := by
          rw [one_div_mul_eq_div]
          exact (one_le_div hlog2_pos).mpr hlog_δ_ge
        linarith
    _ ≤ (Kprim + 1 / Real.log 2) * (C_L * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hlog_δ_le (by positivity)
    _ = ((Kprim + 1 / Real.log 2) * C_L) * Real.log (1 / ε) := by ring

/-- When the admissible step-size set for `mixingTimeSA` is nonempty, `1 ≤ mixingTimeSA P π g ε`.
-/
theorem one_le_mixingTimeSA {P : Matrix X X ℝ} {π : X → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hne : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1)}.Nonempty) :
    1 ≤ mixingTimeSA P π g ε :=
  (Nat.sInf_mem hne).1

/-- Defining conditional-expectation error bound for `mixingTimeSA`. -/
theorem norm_condExp_sa_sub_le {P : Matrix X X ℝ} {π : X → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hne : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1)}.Nonempty)
    {k : ℕ} (hk : mixingTimeSA P π g ε ≤ k) (θ : EuclideanSpace ℝ (Fin d)) (x₀ : X) :
    ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε * (‖θ‖ + 1) :=
  (Nat.sInf_mem hne).2 k hk θ x₀

/-- Monotonicity: smaller precision $\epsilon_1 \le \epsilon_2$ yields a larger mixing time
$\tau_{\epsilon_2} \le \tau_{\epsilon_1}$ for general SA. -/
theorem mixingTimeSA_antitone {P : Matrix X X ℝ} {π : X → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂)
    (hne₁ : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ ε₁ * (‖θ‖ + 1)}.Nonempty) :
    mixingTimeSA P π g ε₂ ≤ mixingTimeSA P π g ε₁ := by
  refine Nat.sInf_le ⟨(Nat.sInf_mem hne₁).1, fun k hk θ x₀ ↦ ?_⟩
  exact ((Nat.sInf_mem hne₁).2 k hk θ x₀).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

end GeneralSA

section TD0Mixing

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {K : ℕ}
  (M : FiniteMDP S A) (μ : S → A) (F : LinearFeatureMap S K)

/-- Mixing time $\tau_\epsilon$ of the TD(0) Markov chain (`\label{def:mix}`):
smallest $t \ge 1$ such that for all $k \ge t$, all parameter vectors $\theta \in \mathbb{R}^K$,
and all transition states $s_1 \in \mathcal{S}$,
$\|\mathbb{E}[g(\theta; X_k) \mid X_0] - \bar{g}(\theta)\| \le \epsilon(\|\theta\| + 1)$. -/
noncomputable def mixingTimeTD (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
    ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
      steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}

/-- Definitional equality for `mixingTimeTD`. -/
lemma mixingTimeTD_def (π : S → ℝ) (ε : ℝ) :
    mixingTimeTD M μ F π ε =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
        ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
          steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)} := rfl

omit [DecidableEq S] in
/-- Uniform linear growth bound on `stateTdDirection M μ F θ s` without reward assumptions. -/
lemma norm_stateTdDirection_le_raw (θ : EuclideanSpace ℝ (Fin K)) (s : S) :
    ‖stateTdDirection M μ F θ s‖ ≤
      (2 + |M.policyReward μ s|) * (‖θ‖ + 1) := by
  rw [stateTdDirection_eq_bellmanOp_sub, norm_smul, Real.norm_eq_abs, M.bellmanOp_apply]
  have h1 : |M.policyReward μ s + M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s -
      F.approxValue θ s| ≤ 2 * ‖θ‖ + |M.policyReward μ s| := by
    have hP := M.isStochasticMatrix_policyMatrix μ
    have hV : ∀ u : S, |F.approxValue θ u| ≤ ‖θ‖ := fun u ↦ by
      rw [LinearFeatureMap.approxValue_apply]
      exact (abs_real_inner_le_norm (F.phi u) θ).trans
        (mul_le_of_le_one_left (norm_nonneg θ) (F.norm_phi_le_one u))
    have hPV : |(M.policyMatrix μ *ᵥ F.approxValue θ) s| ≤ ‖θ‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ u : S, M.policyMatrix μ s u * F.approxValue θ u|
          ≤ ∑ u : S, |M.policyMatrix μ s u * F.approxValue θ u| := abs_sum_le_sum_abs _ _
        _ = ∑ u : S, M.policyMatrix μ s u * |F.approxValue θ u| :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [abs_mul, abs_of_nonneg (hP.nonneg s u)]
        _ ≤ ∑ u : S, M.policyMatrix μ s u * ‖θ‖ :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hV u) (hP.nonneg s u)
        _ = ‖θ‖ := by rw [← Finset.sum_mul, hP.row_sum s, one_mul]
    have hdisc : |M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s| ≤ ‖θ‖ := by
      rw [abs_mul, abs_of_nonneg M.discount_pos.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) M.discount_lt_one.le).trans hPV
    calc |M.policyReward μ s + M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s -
            F.approxValue θ s|
        = |M.policyReward μ s + (M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s -
            F.approxValue θ s)| := by ring_nf
      _ ≤ |M.policyReward μ s| +
            |M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s - F.approxValue θ s| :=
          abs_add_le _ _
      _ ≤ |M.policyReward μ s| +
            (|M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s| + |F.approxValue θ s|) := by
          linarith [abs_sub (M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s)
            (F.approxValue θ s)]
      _ ≤ |M.policyReward μ s| + (‖θ‖ + ‖θ‖) := by linarith [hdisc, hV s]
      _ = 2 * ‖θ‖ + |M.policyReward μ s| := by ring
  calc |M.policyReward μ s + M.discount * (M.policyMatrix μ *ᵥ F.approxValue θ) s -
          F.approxValue θ s| * ‖F.phi s‖
      ≤ (2 * ‖θ‖ + |M.policyReward μ s|) * 1 :=
        mul_le_mul h1 (F.norm_phi_le_one s) (norm_nonneg _) (by positivity)
    _ ≤ (2 + |M.policyReward μ s|) * (‖θ‖ + 1) := by
        nlinarith [norm_nonneg θ, abs_nonneg (M.policyReward μ s)]

/-- Under irreducibility and aperiodicity (Assumption `\ref{ass:aperiodic}`), the set defining
`mixingTimeTD` is nonempty for every $\epsilon > 0$, and $\tau_\epsilon \le K_{\mathrm{mix}}
\log(1/\epsilon)$ for all $\epsilon \in (0, 1/2]$. -/
theorem exists_mixingTimeTD_le_mul_log [Nonempty S]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (hAp : (M.policyMatrix μ).IsAperiodic)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π)
    (hπ_prob : IsProbDist π) :
    (∀ {ε : ℝ}, 0 < ε →
      {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
        ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
          steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}.Nonempty) ∧
    (∃ Kmix > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      (mixingTimeTD M μ F π ε : ℝ) ≤ Kmix * Real.log (1 / ε)) := by
  set P := M.policyMatrix μ
  have hP := M.isStochasticMatrix_policyMatrix μ
  set L : ℝ := 2 + Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ |M.policyReward μ s|)
  have hL_pos : 0 < L := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hs₀ := Finset.le_sup' (fun s : S ↦ |M.policyReward μ s|) (Finset.mem_univ s₀)
    linarith [abs_nonneg (M.policyReward μ s₀)]
  have hg : ∀ (θ : EuclideanSpace ℝ (Fin K)) (s : S),
      ‖stateTdDirection M μ F θ s‖ ≤ L * (‖θ‖ + 1) := by
    intro θ s
    have hs : |M.policyReward μ s| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : S ↦ |M.policyReward μ u|) :=
      Finset.le_sup' (fun u : S ↦ |M.policyReward μ u|) (Finset.mem_univ s)
    exact (norm_stateTdDirection_le_raw M μ F θ s).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨hneSA, Ksa, hKsa_pos, hKsa⟩ :=
    exists_mixingTimeSA_le_mul_log hP hIrr hAp hπ_stat hπ_prob hL_pos hg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonempty : ∀ {ε : ℝ}, 0 < ε →
      {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
        ‖(∑ s : S, (P ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
          steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}.Nonempty := by
    intro ε hε
    refine ⟨mixingTimeSA P π (stateTdDirection M μ F) ε + 1, le_add_self, fun k hk θ s₁ ↦ ?_⟩
    have hk_sub : mixingTimeSA P π (stateTdDirection M μ F) ε ≤ k - 1 := by omega
    simpa [steadyTdDirection_def] using norm_condExp_sa_sub_le (hneSA hε) hk_sub θ s₁
  refine ⟨hnonempty, Ksa + 1 / Real.log 2, by positivity, fun {ε} hε hε_half ↦ ?_⟩
  have hle_succ : mixingTimeTD M μ F π ε ≤ mixingTimeSA P π (stateTdDirection M μ F) ε + 1 := by
    refine Nat.sInf_le ⟨le_add_self, fun k hk θ s₁ ↦ ?_⟩
    have hk_sub : mixingTimeSA P π (stateTdDirection M μ F) ε ≤ k - 1 := by omega
    simpa [steadyTdDirection_def] using norm_condExp_sa_sub_le (hneSA hε) hk_sub θ s₁
  have hlog_eps : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  have h1 : 1 ≤ (1 / Real.log 2) * Real.log (1 / ε) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2_pos).mpr hlog_eps
  calc (mixingTimeTD M μ F π ε : ℝ)
      ≤ ((mixingTimeSA P π (stateTdDirection M μ F) ε + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_succ
    _ = (mixingTimeSA P π (stateTdDirection M μ F) ε : ℝ) + 1 := by push_cast; ring
    _ ≤ Ksa * Real.log (1 / ε) + (1 / Real.log 2) * Real.log (1 / ε) :=
        add_le_add (hKsa hε hε_half) h1
    _ = (Ksa + 1 / Real.log 2) * Real.log (1 / ε) := by ring

/-- Under Assumption `\ref{ass:aperiodic}`, `mixingTimeTD` is nonempty for all $\epsilon > 0$. -/
theorem mixingTimeTD_nonempty [Nonempty S]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (hAp : (M.policyMatrix μ).IsAperiodic)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}.Nonempty :=
  (exists_mixingTimeTD_le_mul_log M μ F hIrr hAp hπ_stat hπ_prob).1 hε

/-- Every mixing time `mixingTimeTD` satisfies `1 ≤ τ_ε` (when the defining set is nonempty). -/
theorem one_le_mixingTimeTD {π : S → ℝ} {ε : ℝ}
    (hne : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}.Nonempty) :
    1 ≤ mixingTimeTD M μ F π ε :=
  (Nat.sInf_mem hne).1

/-- For all $k \ge \tau_\epsilon$, the conditional-expectation deviation of `tdDirection` is at
most $\epsilon(\|\theta\| + 1)$. -/
theorem norm_condExp_tdDirection_sub_le {π : S → ℝ} {ε : ℝ}
    (hne : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)}.Nonempty)
    {k : ℕ} (hk : mixingTimeTD M μ F π ε ≤ k)
    (θ : EuclideanSpace ℝ (Fin K)) (s₁ : S) :
    ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
      steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1) :=
  (Nat.sInf_mem hne).2 k hk θ s₁

/-- Monotonicity of `mixingTimeTD`: if $0 < \epsilon_1 \le \epsilon_2$ (with nonemptiness at
$\epsilon_1$), then $\tau_{\epsilon_2} \le \tau_{\epsilon_1}$. -/
theorem mixingTimeTD_antitone {π : S → ℝ} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    (hne₁ : {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ ε₁ * (‖θ‖ + 1)}.Nonempty) :
    mixingTimeTD M μ F π ε₂ ≤ mixingTimeTD M μ F π ε₁ := by
  refine Nat.sInf_le ⟨(Nat.sInf_mem hne₁).1, fun k hk θ s₁ ↦ ?_⟩
  exact ((Nat.sInf_mem hne₁).2 k hk θ s₁).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Equivalence between `mixingTimeTD` and the transition-pair version quantifying over all initial
transitions $X_0 = (s_0, s_1)$ with $P_\mu(s_0, s_1) > 0$ under irreducibility. -/
theorem mixingTimeTD_eq_sInf_transition [Nonempty S]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (π : S → ℝ) (ε : ℝ) :
    mixingTimeTD M μ F π ε =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₀ s₁ : S,
        0 < M.policyMatrix μ s₀ s₁ →
        ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
          steadyTdDirection M μ F π θ‖ ≤ ε * (‖θ‖ + 1)} := by
  have hin : ∀ s₁ : S, ∃ s₀ : S, 0 < M.policyMatrix μ s₀ s₁ := by
    intro s₁
    by_cases hcard : Fintype.card S = 1
    · have hrow := (M.isStochasticMatrix_policyMatrix μ).row_sum s₁
      have huniv : (Finset.univ : Finset S) = {s₁} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨Finset.mem_univ s₁, fun x _ ↦ ?_⟩
        exact (Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim x s₁
      rw [huniv, Finset.sum_singleton] at hrow
      exact ⟨s₁, by linarith⟩
    · have hex : ∃ s₀ : S, s₀ ≠ s₁ := by
        by_contra! h
        have hsub : Subsingleton S := ⟨fun a b ↦ (h a).trans (h b).symm⟩
        have hle1 : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        have hge1 : 1 ≤ Fintype.card S := Fintype.card_pos
        omega
      obtain ⟨s₀, hne⟩ := hex
      obtain ⟨n, _, hn⟩ := hIrr.hasAccess s₀ s₁
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [pow_zero, hne] at hn
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [pow_succ, Matrix.mul_apply] at hn
        have hex_u : ∃ u ∈ (Finset.univ : Finset S),
            0 < (M.policyMatrix μ ^ m) s₀ u * M.policyMatrix μ u s₁ := by
          by_contra! hle0
          have hsum0 : ∑ u : S, (M.policyMatrix μ ^ m) s₀ u * M.policyMatrix μ u s₁ ≤ 0 :=
            Finset.sum_nonpos fun u hu ↦ hle0 u hu
          linarith
        obtain ⟨u, _, hu⟩ := hex_u
        have hP := (M.isStochasticMatrix_policyMatrix μ).pow m
        exact ⟨u, pos_of_mul_pos_right hu (hP.nonneg s₀ u)⟩
  apply congr_arg sInf
  ext t
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h k hk θ s₀ s₁ _
    exact h k hk θ s₁
  · intro h k hk θ s₁
    obtain ⟨s₀, hs₀⟩ := hin s₁
    exact h k hk θ s₀ s₁ hs₀

private lemma exists_inv_sq_mul_log_le {Kmix c : ℝ} (hK : 0 < Kmix) (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α * (Kmix * Real.log (1 / α)) ≤ c := by
  set N : ℕ := max 2 (Nat.ceil (2 * Kmix / c))
  have hN_ge2 : 2 ≤ N := le_max_left 2 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge_ratio : 2 * Kmix / c ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  refine ⟨1 / (N : ℝ) ^ 2, by positivity, ?_, ?_⟩
  · have h4 : (2 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  · have hinv : 1 / (1 / (N : ℝ) ^ 2) = (N : ℝ) ^ 2 := one_div_one_div _
    rw [hinv, Real.log_pow]
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    have hmul_le : 2 * Kmix ≤ c * (N : ℝ) := by
      linarith [(div_le_iff₀ hc).mp hN_ge_ratio]
    calc (1 / (N : ℝ) ^ 2) * (Kmix * ((2 : ℕ) * Real.log (N : ℝ)))
        ≤ (1 / (N : ℝ) ^ 2) * (Kmix * (2 * (N : ℝ))) := by
          gcongr
          norm_num
      _ = (2 * Kmix) / (N : ℝ) := by
          field_simp
      _ ≤ c := (div_le_iff₀ hN_pos).mpr hmul_le

/-- **Remark 1 (Existence of a valid constant step-size).** For any positive constant $c > 0$,
there exists a step-size $\alpha \in (0, 1/2]$ such that $\alpha \cdot \tau_\alpha \le c$
(and hence $\alpha \le \frac{\omega(1 - \gamma)}{C \tau_\alpha}$ when
$c = \frac{\omega(1 - \gamma)}{C}$). -/
theorem exists_stepSize_mul_mixingTimeTD_le [Nonempty S]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (hAp : (M.policyMatrix μ).IsAperiodic)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π)
    (hπ_prob : IsProbDist π) {c : ℝ} (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α * (mixingTimeTD M μ F π α : ℝ) ≤ c := by
  obtain ⟨_, Kmix, hKmix_pos, hKmix⟩ :=
    exists_mixingTimeTD_le_mul_log M μ F hIrr hAp hπ_stat hπ_prob
  obtain ⟨α, hα_pos, hα_half, hα_bd⟩ := exists_inv_sq_mul_log_le hKmix_pos hc
  refine ⟨α, hα_pos, hα_half, ?_⟩
  exact (mul_le_mul_of_nonneg_left (hKmix hα_pos hα_half) hα_pos.le).trans hα_bd

/-- **General SA Remark 1 (Existence of a valid constant step-size for nonlinear SA).**
For any $c > 0$, there exists $\alpha \in (0, 1/2]$ such that
$\alpha \cdot \tau_\alpha^{\mathrm{SA}} \le c$. -/
theorem exists_stepSize_mul_mixingTimeSA_le {X : Type*} [Fintype X] [DecidableEq X]
    {d : ℕ} {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {π : X → ℝ} (hπ_stat : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL_pos : 0 < L) (hg : ∀ θ x, ‖g θ x‖ ≤ L * (‖θ‖ + 1)) {c : ℝ} (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α * (mixingTimeSA P π g α : ℝ) ≤ c := by
  obtain ⟨_, Kmix, hKmix_pos, hKmix⟩ :=
    exists_mixingTimeSA_le_mul_log hP hIrr hAp hπ_stat hπ_prob hL_pos hg
  obtain ⟨α, hα_pos, hα_half, hα_bd⟩ := exists_inv_sq_mul_log_le hKmix_pos hc
  refine ⟨α, hα_pos, hα_half, ?_⟩
  exact (mul_le_mul_of_nonneg_left (hKmix hα_pos hα_half) hα_pos.le).trans hα_bd

end TD0Mixing

end MixingTimeDefs

/-! ### 4. Prefix Factorization and Multi-Step Markov Conditional Expectations -/

section PathSpaceConditioning

/-- A path functional `f : (ℕ → S) → E` factors through the prefix `0, …, N` if it depends
only on the coordinates `i : Fin (N + 1)`. -/
def FactorsThroughPrefix {S E : Type*} (N : ℕ) (f : (ℕ → S) → E) : Prop :=
  ∀ ω₁ ω₂ : ℕ → S, (∀ i : Fin (N + 1), ω₁ i.1 = ω₂ i.1) → f ω₁ = f ω₂

/-- Extend a finite prefix `w : Fin (N + 1) → S` to a full infinite path `ℕ → S`. -/
def extendPrefix {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) : ℕ → S :=
  fun k ↦ if hk : k < N + 1 then w ⟨k, hk⟩ else w ⟨0, Nat.zero_lt_succ N⟩

@[simp]
lemma extendPrefix_apply_fin {S : Type*} (N : ℕ) (w : Fin (N + 1) → S) (i : Fin (N + 1)) :
    extendPrefix N w i.1 = w i := by
  simp [extendPrefix, i.2]

lemma factorsThroughPrefix_mono {S E : Type*} {N M : ℕ} (hNM : N ≤ M) {f : (ℕ → S) → E}
    (hf : FactorsThroughPrefix N f) : FactorsThroughPrefix M f :=
  fun ω₁ ω₂ h ↦ hf ω₁ ω₂ fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hNM 1)⟩

lemma factorsThroughPrefix_const {S E : Type*} (N : ℕ) (c : E) :
    FactorsThroughPrefix N (fun _ : ℕ → S ↦ c) :=
  fun _ _ _ ↦ rfl

lemma factorsThroughPrefix_eval {S : Type*} {N k : ℕ} (hk : k ≤ N) :
    FactorsThroughPrefix N (fun ω : ℕ → S ↦ ω k) :=
  fun _ _ h ↦ h ⟨k, Nat.lt_succ_of_le hk⟩

lemma factorsThroughPrefix_comp {S E F : Type*} {N : ℕ} {f : (ℕ → S) → E}
    (hf : FactorsThroughPrefix N f) (φ : E → F) :
    FactorsThroughPrefix N (fun ω ↦ φ (f ω)) :=
  fun ω₁ ω₂ h ↦ congrArg φ (hf ω₁ ω₂ h)

lemma factorsThroughPrefix_comp2 {S E₁ E₂ F : Type*} {N : ℕ} {f₁ : (ℕ → S) → E₁}
    {f₂ : (ℕ → S) → E₂} (hf₁ : FactorsThroughPrefix N f₁) (hf₂ : FactorsThroughPrefix N f₂)
    (φ : E₁ → E₂ → F) :
    FactorsThroughPrefix N (fun ω ↦ φ (f₁ ω) (f₂ ω)) :=
  fun ω₁ ω₂ h ↦ congrArg₂ φ (hf₁ ω₁ ω₂ h) (hf₂ ω₁ ω₂ h)

lemma factorsThroughPrefix_comp3 {S E₁ E₂ E₃ F : Type*} {N : ℕ} {f₁ : (ℕ → S) → E₁}
    {f₂ : (ℕ → S) → E₂} {f₃ : (ℕ → S) → E₃} (hf₁ : FactorsThroughPrefix N f₁)
    (hf₂ : FactorsThroughPrefix N f₂) (hf₃ : FactorsThroughPrefix N f₃)
    (φ : E₁ → E₂ → E₃ → F) :
    FactorsThroughPrefix N (fun ω ↦ φ (f₁ ω) (f₂ ω) (f₃ ω)) :=
  fun ω₁ ω₂ h ↦ by dsimp only; rw [hf₁ ω₁ ω₂ h, hf₂ ω₁ ω₂ h, hf₃ ω₁ ω₂ h]

lemma factorsThroughPrefix_sum {S E ι : Type*} [AddCommMonoid E] {N : ℕ} (s : Finset ι)
    {f : ι → (ℕ → S) → E} (hf : ∀ i ∈ s, FactorsThroughPrefix N (f i)) :
    FactorsThroughPrefix N (fun ω ↦ ∑ i ∈ s, f i ω) :=
  fun ω₁ ω₂ h ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi ω₁ ω₂ h

lemma FactorsThroughPrefix.eq_comp_prefix {S E : Type*} {N : ℕ} {f : (ℕ → S) → E}
    (hf : FactorsThroughPrefix N f) (ω : ℕ → S) :
    f ω = f (extendPrefix N (fun i : Fin (N + 1) ↦ ω i.1)) :=
  hf ω _ fun i ↦ (extendPrefix_apply_fin N (fun j : Fin (N + 1) ↦ ω j.1) i).symm

/-- Every prefix-factoring functional into a normed vector space is `StronglyMeasurable` for
`Filtration.piLE N`. -/
lemma FactorsThroughPrefix.stronglyMeasurable_piLE {S E : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {N : ℕ} {f : (ℕ → S) → E} (hf : FactorsThroughPrefix N f) :
    StronglyMeasurable[Filtration.piLE N] f := by
  classical
  let _ := Fintype.ofFinite (Fin (N + 1) → S)
  have heq : f = (fun w : Fin (N + 1) → S ↦ f (extendPrefix N w)) ∘
      (fun (ω : ℕ → S) (i : Fin (N + 1)) ↦ ω i.1) := by
    ext ω
    exact hf.eq_comp_prefix ω
  have hpre : Measurable[Filtration.piLE N] (fun (ω : ℕ → S) (i : Fin (N + 1)) ↦ ω i.1) := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact comap_measurable _
  have hφ : StronglyMeasurable (fun w : Fin (N + 1) → S ↦ f (extendPrefix N w)) := by
    have hsum : (fun w : Fin (N + 1) → S ↦ f (extendPrefix N w)) =
        ∑ u : Fin (N + 1) → S,
          ({u} : Set (Fin (N + 1) → S)).indicator (fun _ ↦ f (extendPrefix N u)) := by
      ext w
      simp
    rw [hsum]
    exact Finset.stronglyMeasurable_sum Finset.univ fun u _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton u)
  rw [heq]
  exact hφ.comp_measurable hpre

/-- Every prefix-factoring functional into a normed space is uniformly bounded on `ℕ → S`. -/
lemma FactorsThroughPrefix.exists_norm_le {S E : Type*} [Finite S] [SeminormedAddCommGroup E]
    {N : ℕ} {f : (ℕ → S) → E} (hf : FactorsThroughPrefix N f) :
    ∃ C : ℝ, ∀ ω : ℕ → S, ‖f ω‖ ≤ C := by
  refine ⟨⨆ w : Fin (N + 1) → S, ‖f (extendPrefix N w)‖, fun ω ↦ ?_⟩
  rw [hf.eq_comp_prefix ω]
  exact le_csSup
    (Set.Finite.bddAbove (Set.finite_range fun w : Fin (N + 1) → S ↦ ‖f (extendPrefix N w)‖))
    ⟨fun i : Fin (N + 1) ↦ ω i.1, rfl⟩

/-- Every prefix-factoring functional is Bochner integrable with respect to any finite measure on
path space `ℕ → S`. -/
lemma FactorsThroughPrefix.integrable {S E : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [NormedAddCommGroup E]
    {μ : Measure (ℕ → S)} [IsFiniteMeasure μ] {N : ℕ} {f : (ℕ → S) → E}
    (hf : FactorsThroughPrefix N f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  exact Integrable.of_bound
    (hf.stronglyMeasurable_piLE.mono (Filtration.le _ N)).aestronglyMeasurable C
    (Eventually.of_forall hC)

section MarkovConditionalExpectations

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma integrable_finset_sum {α E ι : Type*} [NormedAddCommGroup E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (∑ i ∈ s, f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma condExp_finset_sum {α E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_int : Integrable (∑ j ∈ s, f j) μ :=
      integrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    filter_upwards [condExp_add hi_int hs_int m,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with x h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]

private lemma factorsThroughPrefix_indicator_eq {S : Type*} {N t : ℕ} (ht : t ≤ N) (a : S) :
    FactorsThroughPrefix N (Set.indicator {ω : ℕ → S | ω t = a} fun _ ↦ (1 : ℝ)) := by
  intro ω₁ ω₂ h
  have heq : ω₁ t = ω₂ t := h ⟨t, Nat.lt_succ_of_le ht⟩
  by_cases ha : ω₁ t = a
  · have ha2 : ω₂ t = a := heq ▸ ha
    simp [Set.indicator, ha, ha2]
  · have ha2 : ω₂ t ≠ a := heq ▸ ha
    simp [Set.indicator, ha, ha2]

private lemma factorsThroughPrefix_pairIndicator {S : Type*} {N t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ N) (ht₂ : t₂ ≤ N) (a b : S) :
    FactorsThroughPrefix N
      (Set.indicator {ω : ℕ → S | ω t₁ = a ∧ ω t₂ = b} fun _ ↦ (1 : ℝ)) := by
  intro ω₁ ω₂ h
  have h1 : ω₁ t₁ = ω₂ t₁ := h ⟨t₁, Nat.lt_succ_of_le ht₁⟩
  have h2 : ω₁ t₂ = ω₂ t₂ := h ⟨t₂, Nat.lt_succ_of_le ht₂⟩
  by_cases ha : ω₁ t₁ = a <;> by_cases hb : ω₁ t₂ = b <;>
    simp [Set.indicator, ha, hb, ← h1, ← h2]

/-- Multi-step transition-pair conditional expectation on canonical path space:
for any `m : ℕ` and `k ≥ 1`, given `Filtration.piLE (m + 1)`, the indicator of
`{ω | ω (m + k) = a ∧ ω (m + k + 1) = b}` has conditional expectation
`(P ^ (k - 1)) (ω (m + 1)) a * P a b`. -/
private lemma condExp_piLE_pair_indicator {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (ν : Measure S) [IsFiniteMeasure ν] (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (a b : S) :
    condExp (Filtration.piLE (m + 1)) (markovChainLaw ν (stochasticKernel hP))
      (Set.indicator {ω : ℕ → S | ω (m + k) = a ∧ ω (m + k + 1) = b} fun _ ↦ (1 : ℝ))
      =ᵐ[markovChainLaw ν (stochasticKernel hP)]
      fun ω : ℕ → S ↦ (P ^ (k - 1)) (ω (m + 1)) a * P a b := by
  classical
  set P_path : Measure (ℕ → S) := markovChainLaw ν (stochasticKernel hP)
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  set t : ℕ := m + k
  have hm1_le_t : m + 1 ≤ t := by omega
  have ht_eq : (m + 1) + (k - 1) = t := by omega
  have hmc : IsMarkovChain ℱ (fun n (ω : ℕ → S) ↦ ω n) (stochasticKernel hP) P_path :=
    isMarkovChain_markovChainLaw ν (stochasticKernel hP)
  let indA : (ℕ → S) → ℝ := Set.indicator {ω : ℕ → S | ω t = a} fun _ ↦ (1 : ℝ)
  let indB : (ℕ → S) → ℝ := Set.indicator {ω : ℕ → S | ω (t + 1) = b} fun _ ↦ (1 : ℝ)
  have hind_prod :
      Set.indicator {ω : ℕ → S | ω t = a ∧ ω (t + 1) = b} (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ indA ω * indB ω := by
    ext ω
    by_cases ha : ω t = a <;> by_cases hb : ω (t + 1) = b <;>
      simp [indA, indB, ha, hb]
  have hindA_factor : FactorsThroughPrefix t indA :=
    factorsThroughPrefix_indicator_eq le_rfl a
  have hindA_sm : StronglyMeasurable[ℱ t] indA := hindA_factor.stronglyMeasurable_piLE
  have hindB_factor : FactorsThroughPrefix (t + 1) indB :=
    factorsThroughPrefix_indicator_eq le_rfl b
  have hindAB_factor : FactorsThroughPrefix (t + 1) (fun ω ↦ indA ω * indB ω) :=
    factorsThroughPrefix_comp2 (factorsThroughPrefix_mono (Nat.le_succ t) hindA_factor)
      hindB_factor (· * ·)
  have hindAB_int : Integrable (fun ω ↦ indA ω * indB ω) P_path := hindAB_factor.integrable
  have hindB_int : Integrable indB P_path := hindB_factor.integrable
  have hstep1 : P_path[fun ω ↦ indA ω * indB ω | ℱ t] =ᵐ[P_path] fun ω ↦ indA ω * P a b := by
    have hmul := condExp_mul_of_stronglyMeasurable_left hindA_sm hindAB_int hindB_int
    have hindB_ce := hmc.condExp_indicator_add t 1 (measurableSet_singleton b)
    have hreal : ∀ s : S, (((stochasticKernel hP ^ 1) s).real {b}) = P s b := fun s ↦ by
      rw [pow_one, Measure.real_def, stochasticKernel_def,
        Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
        hP.coe_toRowStochastic_apply]
    filter_upwards [hmul, hindB_ce] with ω hω1 hω2
    have hpre : Set.indicator ((fun n (x : ℕ → S) ↦ x n) (t + 1) ⁻¹' ({b} : Set S))
        (fun _ ↦ (1 : ℝ)) = indB := rfl
    rw [hpre, hreal (ω t)] at hω2
    have hmul_pt : P_path[fun ω ↦ indA ω * indB ω | ℱ t] ω = indA ω * P_path[indB | ℱ t] ω :=
      hω1
    rw [hmul_pt, hω2]
    by_cases ha : ω t = a
    · rw [ha]
    · simp [indA, ha]
  have htower : P_path[fun ω ↦ indA ω * indB ω | ℱ (m + 1)] =ᵐ[P_path]
      P_path[P_path[fun ω ↦ indA ω * indB ω | ℱ t] | ℱ (m + 1)] :=
    (condExp_condExp_of_le (ℱ.mono hm1_le_t) (ℱ.le t)).symm
  have hcongr : P_path[P_path[fun ω ↦ indA ω * indB ω | ℱ t] | ℱ (m + 1)] =ᵐ[P_path]
      P_path[fun ω ↦ indA ω * P a b | ℱ (m + 1)] :=
    condExp_congr_ae hstep1
  have hconst : P_path[fun ω ↦ indA ω * P a b | ℱ (m + 1)] =ᵐ[P_path]
      fun ω ↦ (P_path[indA | ℱ (m + 1)] ω) * P a b := by
    have hsm := condExp_smul (μ := P_path) (P a b) indA (ℱ (m + 1))
    filter_upwards [hsm] with ω hω
    have hsm_pt : P_path[fun ω ↦ P a b * indA ω | ℱ (m + 1)] ω =
        P a b * P_path[indA | ℱ (m + 1)] ω := hω
    have hcomm_fn : (fun ω ↦ indA ω * P a b) = fun ω ↦ P a b * indA ω := by
      ext ω'; ring
    rw [hcomm_fn, hsm_pt, mul_comm]
  have hindA_ce : P_path[indA | ℱ (m + 1)] =ᵐ[P_path]
      fun ω : ℕ → S ↦ (P ^ (k - 1)) (ω (m + 1)) a := by
    have h := hmc.condExp_indicator_add (m + 1) (k - 1) (measurableSet_singleton a)
    have hpre : Set.indicator ((fun n (x : ℕ → S) ↦ x n) ((m + 1) + (k - 1)) ⁻¹' ({a} : Set S))
        (fun _ ↦ (1 : ℝ)) = indA := by
      ext ω
      by_cases ha : ω t = a <;> simp [Set.indicator, ht_eq, indA, ha]
    have hreal : ∀ s : S, (((stochasticKernel hP ^ (k - 1)) s).real {a}) = (P ^ (k - 1)) s a :=
      fun s ↦ by
        rw [Measure.real_def, stochasticKernel_def, ← Matrix.rowStochastic.toKernel_pow,
          Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
          ENNReal.coe_toReal, hP.coe_toRowStochastic_pow_apply]
    filter_upwards [h] with ω hω
    simpa [hpre, hreal (ω (m + 1))] using hω
  rw [hind_prod]
  filter_upwards [htower, hcongr, hconst, hindA_ce] with ω h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans (by rw [h4])))

/-- Multi-step conditional expectation of a prefix-adapted inner product against a Markov
transition pair `(ω (m + k), ω (m + k + 1))` for `k ≥ 1`. -/
theorem condExp_piLE_pair_eval {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (ν : Measure S) [IsFiniteMeasure ν] {d : ℕ} (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {u θ : (ℕ → S) → EuclideanSpace ℝ (Fin d)}
    (hu : FactorsThroughPrefix (m + 1) u) (hθ : FactorsThroughPrefix (m + 1) θ)
    (H : EuclideanSpace ℝ (Fin d) → S → S → EuclideanSpace ℝ (Fin d)) :
    condExp (Filtration.piLE (m + 1)) (markovChainLaw ν (stochasticKernel hP))
      (fun ω ↦ ⟪u ω, H (θ ω) (ω (m + k)) (ω (m + k + 1))⟫)
      =ᵐ[markovChainLaw ν (stochasticKernel hP)]
      fun ω ↦ ⟪u ω, ∑ a : S, (P ^ (k - 1)) (ω (m + 1)) a • ∑ b : S, P a b • H (θ ω) a b⟫ := by
  classical
  set P_path : Measure (ℕ → S) := markovChainLaw ν (stochasticKernel hP)
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  let ind : S → S → (ℕ → S) → ℝ := fun a b ω ↦
    Set.indicator {ω' : ℕ → S | ω' (m + k) = a ∧ ω' (m + k + 1) = b} (fun _ ↦ (1 : ℝ)) ω
  let coeff : S → S → (ℕ → S) → ℝ := fun a b ω ↦ ⟪u ω, H (θ ω) a b⟫
  have hind_factor : ∀ a b : S, FactorsThroughPrefix (m + k + 1) (ind a b) :=
    fun a b ↦ factorsThroughPrefix_pairIndicator (Nat.le_succ (m + k)) le_rfl a b
  have hcoeff_factor : ∀ a b : S, FactorsThroughPrefix (m + 1) (coeff a b) :=
    fun a b ↦ factorsThroughPrefix_comp2 hu hθ fun u₀ θ₀ ↦ ⟪u₀, H θ₀ a b⟫
  have hcoeff_sm : ∀ a b : S, StronglyMeasurable[ℱ (m + 1)] (coeff a b) :=
    fun a b ↦ (hcoeff_factor a b).stronglyMeasurable_piLE
  have hterm_int : ∀ a b : S, Integrable (fun ω ↦ coeff a b ω * ind a b ω) P_path :=
    fun a b ↦ (factorsThroughPrefix_comp2
      (factorsThroughPrefix_mono (by omega : m + 1 ≤ m + k + 1) (hcoeff_factor a b))
      (hind_factor a b) (· * ·)).integrable
  have hind_int : ∀ a b : S, Integrable (ind a b) P_path :=
    fun a b ↦ (hind_factor a b).integrable
  have heq_sum :
      (fun ω : ℕ → S ↦ ⟪u ω, H (θ ω) (ω (m + k)) (ω (m + k + 1))⟫) =
        ∑ p ∈ (Finset.univ : Finset (S × S)), fun ω ↦ coeff p.1 p.2 ω * ind p.1 p.2 ω := by
    ext ω
    rw [Finset.sum_apply, Fintype.sum_prod_type' (fun a b ↦ coeff a b ω * ind a b ω)]
    have hsplit : (∑ a : S, ∑ b : S, coeff a b ω * ind a b ω) =
        coeff (ω (m + k)) (ω (m + k + 1)) ω := by
      have ha_eq : ∀ a : S, (∑ b : S, coeff a b ω * ind a b ω) =
          if a = ω (m + k) then coeff a (ω (m + k + 1)) ω else 0 := by
        intro a
        split_ifs with ha
        · rw [ha]
          have hsingle : ∑ b : S, coeff (ω (m + k)) b ω * ind (ω (m + k)) b ω =
              coeff (ω (m + k)) (ω (m + k + 1)) ω * ind (ω (m + k)) (ω (m + k + 1)) ω := by
            refine Finset.sum_eq_single (ω (m + k + 1)) (fun b _ hb ↦ ?_)
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
            simp [ind, hb.symm]
          simpa [ind] using hsingle
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [ind, Ne.symm ha]
      simp_rw [ha_eq]
      simp [coeff]
    exact hsplit.symm
  have hlin :
      P_path[∑ p ∈ (Finset.univ : Finset (S × S)), fun ω ↦ coeff p.1 p.2 ω * ind p.1 p.2 ω |
        ℱ (m + 1)] =ᵐ[P_path]
      ∑ p ∈ (Finset.univ : Finset (S × S)),
        P_path[fun ω ↦ coeff p.1 p.2 ω * ind p.1 p.2 ω | ℱ (m + 1)] :=
    condExp_finset_sum Finset.univ fun p _ ↦ hterm_int p.1 p.2
  have hterm_ae : ∀ p : S × S,
      P_path[fun ω ↦ coeff p.1 p.2 ω * ind p.1 p.2 ω | ℱ (m + 1)] =ᵐ[P_path]
        fun ω ↦ coeff p.1 p.2 ω * ((P ^ (k - 1)) (ω (m + 1)) p.1 * P p.1 p.2) := by
    rintro ⟨a, b⟩
    have hmul :=
      condExp_mul_of_stronglyMeasurable_left (hcoeff_sm a b) (hterm_int a b) (hind_int a b)
    have hce := condExp_piLE_pair_indicator hP ν m hk a b
    filter_upwards [hmul, hce] with ω h1 h2
    exact h1.trans (congrArg (coeff a b ω * ·) h2)
  have hall : ∀ᶠ ω in ae P_path, ∀ p ∈ (Finset.univ : Finset (S × S)),
      P_path[fun ω ↦ coeff p.1 p.2 ω * ind p.1 p.2 ω | ℱ (m + 1)] ω =
        coeff p.1 p.2 ω * ((P ^ (k - 1)) (ω (m + 1)) p.1 * P p.1 p.2) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun p _ ↦ hterm_ae p
  rw [heq_sum]
  filter_upwards [hlin, hall] with ω hω_lin hω_all
  rw [hω_lin]
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun p hp ↦ hω_all p hp,
    Fintype.sum_prod_type' (fun a b ↦ coeff a b ω * ((P ^ (k - 1)) (ω (m + 1)) a * P a b))]
  simp only [coeff, inner_sum, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Multi-step conditional expectation of the TD(0) disturbance integrand given the filtration
`Filtration.piLE (m + 1)` at time `m + 1` (for `k ≥ 1`). -/
theorem condExp_piLE_tdDirection {A : Type*} [Fintype A] {K : ℕ}
    (M : FiniteMDP S A) (μ : S → A) (F : LinearFeatureMap S K) (π : S → ℝ) (ν : Measure S)
    [IsFiniteMeasure ν] (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {u θ : (ℕ → S) → EuclideanSpace ℝ (Fin K)}
    (hu : FactorsThroughPrefix (m + 1) u) (hθ : FactorsThroughPrefix (m + 1) θ) :
    condExp (Filtration.piLE (m + 1)) (markovChainLaw ν (M.policyKernel μ))
      (fun ω ↦ ⟪u ω, tdDirection M μ F (θ ω) (ω (m + k)) (ω (m + k + 1)) -
        steadyTdDirection M μ F π (θ ω)⟫)
      =ᵐ[markovChainLaw ν (M.policyKernel μ)]
      fun ω ↦ ⟪u ω, (∑ s : S, (M.policyMatrix μ ^ (k - 1)) (ω (m + 1)) s •
        stateTdDirection M μ F (θ ω) s) - steadyTdDirection M μ F π (θ ω)⟫ := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  have hP := M.isStochasticMatrix_policyMatrix μ
  have hk_eq : stochasticKernel hP = M.policyKernel μ := rfl
  let f₁ : (ℕ → S) → ℝ := fun ω ↦ ⟪u ω, tdDirection M μ F (θ ω) (ω (m + k)) (ω (m + k + 1))⟫
  let f₂ : (ℕ → S) → ℝ := fun ω ↦ ⟪u ω, steadyTdDirection M μ F π (θ ω)⟫
  have hf₁_factor : FactorsThroughPrefix (m + k + 1) f₁ :=
    factorsThroughPrefix_comp3
      (factorsThroughPrefix_mono (by omega : m + 1 ≤ m + k + 1) hu)
      (factorsThroughPrefix_mono (by omega : m + 1 ≤ m + k + 1) hθ)
      (factorsThroughPrefix_comp2 (factorsThroughPrefix_eval (by omega : m + k ≤ m + k + 1))
        (factorsThroughPrefix_eval le_rfl) Prod.mk)
      fun u₀ θ₀ ab ↦ ⟪u₀, tdDirection M μ F θ₀ ab.1 ab.2⟫
  have hf₂_factor : FactorsThroughPrefix (m + 1) f₂ :=
    factorsThroughPrefix_comp2 hu hθ fun u₀ θ₀ ↦ ⟪u₀, steadyTdDirection M μ F π θ₀⟫
  have hsub_eq : (fun ω ↦ ⟪u ω, tdDirection M μ F (θ ω) (ω (m + k)) (ω (m + k + 1)) -
      steadyTdDirection M μ F π (θ ω)⟫) = f₁ - f₂ := by
    ext ω
    exact inner_sub_right _ _ _
  have hlin : P_path[f₁ - f₂ | ℱ (m + 1)] =ᵐ[P_path]
      P_path[f₁ | ℱ (m + 1)] - P_path[f₂ | ℱ (m + 1)] :=
    condExp_sub hf₁_factor.integrable
      (factorsThroughPrefix_mono (by omega : m + 1 ≤ m + k + 1) hf₂_factor).integrable (ℱ (m + 1))
  have hf₂_ce : P_path[f₂ | ℱ (m + 1)] =ᵐ[P_path] f₂ :=
    (condExp_of_stronglyMeasurable (ℱ.le (m + 1)) hf₂_factor.stronglyMeasurable_piLE
      hf₂_factor.integrable).eventuallyEq
  have hf₁_ce : P_path[f₁ | ℱ (m + 1)] =ᵐ[P_path]
      fun ω ↦ ⟪u ω, ∑ a : S, (M.policyMatrix μ ^ (k - 1)) (ω (m + 1)) a •
        stateTdDirection M μ F (θ ω) a⟫ := by
    have h := condExp_piLE_pair_eval hP ν m hk hu hθ (tdDirection M μ F)
    simpa [hk_eq, f₁, stateTdDirection_def] using h
  rw [hsub_eq]
  filter_upwards [hlin, hf₁_ce, hf₂_ce] with ω h1 h2 h3
  change P_path[f₁ - f₂ | ℱ (m + 1)] ω = _
  rw [h1]
  simp only [Pi.sub_apply]
  rw [h2, h3]
  exact (inner_sub_right _ _ _).symm

/-- Multi-step conditional expectation of a prefix-adapted inner product against a single Markov
chain observation `g (θ ω) (ω (m + k))` given `Filtration.piLE m` (for Section 4 nonlinear SA).
-/
theorem condExp_piLE_saDirection {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (π : S → ℝ) (ν : Measure S) [IsFiniteMeasure ν] {d : ℕ} (m k : ℕ)
    {u θ : (ℕ → S) → EuclideanSpace ℝ (Fin d)}
    (hu : FactorsThroughPrefix m u) (hθ : FactorsThroughPrefix m θ)
    (g : EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)) :
    condExp (Filtration.piLE m) (markovChainLaw ν (stochasticKernel hP))
      (fun ω ↦ ⟪u ω, g (θ ω) (ω (m + k)) - ∑ x : S, π x • g (θ ω) x⟫)
      =ᵐ[markovChainLaw ν (stochasticKernel hP)]
      fun ω ↦ ⟪u ω, (∑ x : S, (P ^ k) (ω m) x • g (θ ω) x) - ∑ x : S, π x • g (θ ω) x⟫ := by
  classical
  set P_path : Measure (ℕ → S) := markovChainLaw ν (stochasticKernel hP)
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  have hmc : IsMarkovChain ℱ (fun n (ω : ℕ → S) ↦ ω n) (stochasticKernel hP) P_path :=
    isMarkovChain_markovChainLaw ν (stochasticKernel hP)
  let ind : S → (ℕ → S) → ℝ := fun x ω ↦
    Set.indicator {ω' : ℕ → S | ω' (m + k) = x} (fun _ ↦ (1 : ℝ)) ω
  let coeff : S → (ℕ → S) → ℝ := fun x ω ↦ ⟪u ω, g (θ ω) x⟫
  have hind_factor : ∀ x : S, FactorsThroughPrefix (m + k) (ind x) :=
    fun x ↦ factorsThroughPrefix_indicator_eq le_rfl x
  have hcoeff_factor : ∀ x : S, FactorsThroughPrefix m (coeff x) :=
    fun x ↦ factorsThroughPrefix_comp2 hu hθ fun u₀ θ₀ ↦ ⟪u₀, g θ₀ x⟫
  have hterm_int : ∀ x : S, Integrable (fun ω ↦ coeff x ω * ind x ω) P_path :=
    fun x ↦ (factorsThroughPrefix_comp2
      (factorsThroughPrefix_mono (Nat.le_add_right m k) (hcoeff_factor x))
      (hind_factor x) (· * ·)).integrable
  have heq_f₁ : (fun ω ↦ ⟪u ω, g (θ ω) (ω (m + k))⟫) =
      ∑ x ∈ (Finset.univ : Finset S), fun ω ↦ coeff x ω * ind x ω := by
    ext ω
    rw [Finset.sum_apply]
    symm
    have hsplit : ∀ x : S, coeff x ω * ind x ω =
        if x = ω (m + k) then coeff x ω else 0 := fun x ↦ by
      by_cases hx : x = ω (m + k) <;> simp [ind, hx, eq_comm]
    simp_rw [hsplit]
    simp [coeff]
  have hlin1 : P_path[∑ x ∈ (Finset.univ : Finset S), fun ω ↦ coeff x ω * ind x ω | ℱ m] =ᵐ[P_path]
      ∑ x ∈ (Finset.univ : Finset S), P_path[fun ω ↦ coeff x ω * ind x ω | ℱ m] :=
    condExp_finset_sum Finset.univ fun x _ ↦ hterm_int x
  have hterm_ae : ∀ x : S,
      P_path[fun ω ↦ coeff x ω * ind x ω | ℱ m] =ᵐ[P_path]
        fun ω ↦ coeff x ω * (P ^ k) (ω m) x := by
    intro x
    have hmul := condExp_mul_of_stronglyMeasurable_left
      (hcoeff_factor x).stronglyMeasurable_piLE (hterm_int x) (hind_factor x).integrable
    have hce := hmc.condExp_indicator_add m k (measurableSet_singleton x)
    have hreal : ∀ s : S, (((stochasticKernel hP ^ k) s).real {x}) = (P ^ k) s x := fun s ↦ by
      rw [Measure.real_def, stochasticKernel_def, ← Matrix.rowStochastic.toKernel_pow,
        Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
        ENNReal.coe_toReal, hP.coe_toRowStochastic_pow_apply]
    filter_upwards [hmul, hce] with ω h1 h2
    have hpre : Set.indicator ((fun n (y : ℕ → S) ↦ y n) (m + k) ⁻¹' ({x} : Set S))
        (fun _ ↦ (1 : ℝ)) = ind x := rfl
    rw [hpre, hreal (ω m)] at h2
    exact h1.trans (congrArg (coeff x ω * ·) h2)
  have hall : ∀ᶠ ω in ae P_path, ∀ x ∈ (Finset.univ : Finset S),
      P_path[fun ω ↦ coeff x ω * ind x ω | ℱ m] ω = coeff x ω * (P ^ k) (ω m) x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun x _ ↦ hterm_ae x
  let f₁ : (ℕ → S) → ℝ := fun ω ↦ ⟪u ω, g (θ ω) (ω (m + k))⟫
  let f₂ : (ℕ → S) → ℝ := fun ω ↦ ⟪u ω, ∑ x : S, π x • g (θ ω) x⟫
  have hf₁_factor : FactorsThroughPrefix (m + k) f₁ :=
    factorsThroughPrefix_comp3
      (factorsThroughPrefix_mono (Nat.le_add_right m k) hu)
      (factorsThroughPrefix_mono (Nat.le_add_right m k) hθ)
      (factorsThroughPrefix_eval le_rfl)
      fun u₀ θ₀ x₀ ↦ ⟪u₀, g θ₀ x₀⟫
  have hf₂_factor : FactorsThroughPrefix m f₂ :=
    factorsThroughPrefix_comp2 hu hθ fun u₀ θ₀ ↦ ⟪u₀, ∑ x : S, π x • g θ₀ x⟫
  have hf₁_ce : P_path[f₁ | ℱ m] =ᵐ[P_path]
      fun ω ↦ ⟪u ω, ∑ x : S, (P ^ k) (ω m) x • g (θ ω) x⟫ := by
    change P_path[fun ω ↦ ⟪u ω, g (θ ω) (ω (m + k))⟫ | ℱ m] =ᵐ[P_path] _
    rw [heq_f₁]
    filter_upwards [hlin1, hall] with ω hω1 hω2
    rw [hω1]
    simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl fun x hx ↦ hω2 x hx]
    simp only [coeff, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hf₂_ce : P_path[f₂ | ℱ m] =ᵐ[P_path] f₂ :=
    (condExp_of_stronglyMeasurable (ℱ.le m) hf₂_factor.stronglyMeasurable_piLE
      hf₂_factor.integrable).eventuallyEq
  have hsub_eq : (fun ω ↦ ⟪u ω, g (θ ω) (ω (m + k)) - ∑ x : S, π x • g (θ ω) x⟫) = f₁ - f₂ := by
    ext ω
    exact inner_sub_right _ _ _
  have hlin : P_path[f₁ - f₂ | ℱ m] =ᵐ[P_path] P_path[f₁ | ℱ m] - P_path[f₂ | ℱ m] :=
    condExp_sub hf₁_factor.integrable
      (factorsThroughPrefix_mono (Nat.le_add_right m k) hf₂_factor).integrable (ℱ m)
  rw [hsub_eq]
  filter_upwards [hlin, hf₁_ce, hf₂_ce] with ω h1 h2 h3
  change P_path[f₁ - f₂ | ℱ m] ω = _
  rw [h1]
  simp only [Pi.sub_apply]
  rw [h2, h3]
  exact (inner_sub_right _ _ _).symm

end MarkovConditionalExpectations

end PathSpaceConditioning

end Papers.arxiv_2403_02476
