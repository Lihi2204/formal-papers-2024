module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import PaperLib.Probability.StochasticApproximation.LyapunovLimit
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Continuum

/-!
# Borkar's Stochastic Approximation Extension with Asymptotic Rate-of-Change Noise

Formalization of Appendix D (`sec:borkar_ext`) of Blaser–Zhang (`arXiv:2409.19546v1`), extending
Theorem 2.1 (Ch. 2, Theorem 2) and Theorem 1 of Borkar (2009) from vanishing noise `ξ_n → 0` to
Kushner–Clark-type asymptotic rate-of-change perturbations `ξ_n` on finite-dimensional real normed
spaces, together with the finite-dimensional `L²` martingale-difference Kushner–Clark criterion
and contraction specialization `dh/dt = -y` used for the noise-tracking sequence `U_n`.

## Main declarations

* `borkarIterate`, `borkarHorizonIndex`, `HasAsymptoticRateOfChange`: recursion
  `eq:borkar_iter`, horizon index `m(n, T)`, condition `as:borkar_noise`, equivalence with
  `ProbabilityTheory.IsKushnerClarkNoise`, and Cauchy-tail criterion.
* `ae_exists_tendsto_weightedNoiseSum_on_event_finiteDim`,
  `ae_isKushnerClarkNoise_on_event_finiteDim`: finite-dimensional `L²` martingale-difference
  Kushner–Clark theorem via `EuclideanSpace`.
* `borkarFlow`, `existsUnique_borkarFlow_of_lipschitz`,
  `isConnected_aptOmegaLimit_of_isCompact`: global Lipschitz ODE flow `ODE.globalSolution` and
  continuum connectedness of `ω`-limit sets.
* `borkar_extension_thm1`, `borkar_extension_thm2` (and `_of_lipschitzWith` forms): Appendix D
  `thm:borkar_2_thm1` and `thm:borkar_thm2`.
* `borkarFlow_neg_id`, `isInternallyChainTransitive_expContractionFlow_eq_singleton_zero`,
  `tendsto_borkarIterate_neg_id_ae_zero`: linear contraction specialization `h(u) = -u`.

## Source correspondence

* `icml2025.tex`, Appendix D (`sec:borkar_ext`, lines 1842–1980):
  - `eq:borkar_iter`: `borkarIterate`.
  - `as:borkar_noise`: `borkarHorizonIndex`, `HasAsymptoticRateOfChange`.
  - `thm:borkar_2_thm1`: `borkar_extension_thm1`, `borkar_extension_thm1_of_lipschitzWith`.
  - `thm:borkar_thm2`: `borkar_extension_thm2`, `borkar_extension_thm2_of_lipschitzWith`.
  - `lem:xi_noise_convergence` (`icml2025.tex:1631-1635`):
    `tendsto_borkarIterate_neg_id_ae_zero`.

## Formalization Notes

* `as:borkar_noise` (`icml2025.tex:1855`) writes `∑_{i=n}^j α_i ξ_i`, whereas `eq:borkar_iter`
  (`1847`) and `eq:zeta_n_define` (`1924`) pair `α_m` with `M_{m+1} + ξ_{m+1}`; accordingly,
  `as:borkar_noise` is applied to `n ↦ ξ (n + 1) ω` (matching `α_k ξ_k` in `1570` with
  `a n = α_{n+1}`).
* `as:borkar_mds` (`icml2025.tex:1885`) writes `‖x_n‖^2` instead of `‖y_n‖^2`.
* `icml2025.tex:1917` introduces `y_s(t)` with `t ≥ s` before `t ≤ s` (`1919`) and evaluates
  `sup_{t ∈ [s, s + T]} ‖\bar{y}(t) - y_s(t)‖` (`1934`); `borkar_extension_thm1` proves both the
  right-endpoint backward flow `y_{s+T}(t)` on `[s, s + T]` and `y_s(t)` on `[s - T, s]`.
* `icml2025.tex:1966` writes upper summation limit `k` instead of `n + k - 1` for
  `ζ_{n+k} - ζ_n`.
-/

public section

open Filter Finset MeasureTheory Metric PaperLib Set Topology
open scoped BigOperators NNReal ProbabilityTheory

namespace Papers.arxiv_2409_19546

/-! ### Borkar Iteration and Asymptotic Rate-of-Change Condition -/

section IterationAndHorizon

/-- Stochastic approximation recursion `y_{n+1} = y_n + a_n • (h(y_n) + M_{n+1} + ξ_{n+1})`
(`eq:borkar_iter`). -/
def borkarIterate {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (a : ℕ → ℝ) (M ξ : ℕ → Ω → E) (y₀ : Ω → E) : ℕ → Ω → E
  | 0 => y₀
  | n + 1 => fun ω ↦ borkarIterate h a M ξ y₀ n ω +
      a n • (h (borkarIterate h a M ξ y₀ n ω) + M (n + 1) ω + ξ (n + 1) ω)

/-- Definitional expansion of `borkarIterate`. -/
theorem borkarIterate_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (a : ℕ → ℝ) (M ξ : ℕ → Ω → E) (y₀ : Ω → E) (n : ℕ) :
    borkarIterate h a M ξ y₀ n =
      match n with
      | 0 => y₀
      | k + 1 => fun ω ↦ borkarIterate h a M ξ y₀ k ω +
          a k • (h (borkarIterate h a M ξ y₀ k ω) + M (k + 1) ω + ξ (k + 1) ω) := by
  cases n <;> rfl

/-- Initial value of `borkarIterate`. -/
@[simp, grind =]
theorem borkarIterate_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (a : ℕ → ℝ) (M ξ : ℕ → Ω → E) (y₀ : Ω → E) :
    borkarIterate h a M ξ y₀ 0 = y₀ := by rfl

/-- Step recurrence for `borkarIterate`. -/
@[simp, grind =]
theorem borkarIterate_succ {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (a : ℕ → ℝ) (M ξ : ℕ → Ω → E) (y₀ : Ω → E) (n : ℕ) (ω : Ω) :
    borkarIterate h a M ξ y₀ (n + 1) ω = borkarIterate h a M ξ y₀ n ω +
      a n • (h (borkarIterate h a M ξ y₀ n ω) + M (n + 1) ω + ξ (n + 1) ω) := by rfl

/-- Uniqueness for any sequence satisfying the `borkarIterate` recurrence. -/
theorem borkarIterate_eq_of_succ {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → E} {a : ℕ → ℝ} {M ξ : ℕ → Ω → E} {y : ℕ → Ω → E}
    (hrec : ∀ n ω, y (n + 1) ω = y n ω + a n • (h (y n ω) + M (n + 1) ω + ξ (n + 1) ω))
    (n : ℕ) (ω : Ω) : y n ω = borkarIterate h a M ξ (y 0) n ω := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hrec, borkarIterate_succ, ih]

/-- Identification of `noiseTracker α M ξ` (`U_n`) with `borkarIterate` for `h(u) = -u` and
shifted step sizes `k ↦ α (k + 1)`. -/
theorem noiseTracker_eq_borkarIterate {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (M ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseTracker α M ξ n ω = borkarIterate (fun u ↦ -u) (fun k ↦ α (k + 1)) M ξ 0 n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [noiseTracker_succ, borkarIterate_succ, ih, sub_smul, one_smul]
    simp only [smul_add, smul_neg]; abel

/-- Horizon index `m(n, T) = min {k ≥ n | ∑_{i=n}^k a_i ≥ T}`, defaulting to `n` when no such
`k` exists (`as:borkar_noise`). -/
noncomputable def borkarHorizonIndex (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : ℕ := by
  classical
  exact if h : ∃ k ≥ n, T ≤ ∑ i ∈ Finset.Icc n k, a i then Nat.find h else n

/-- Definitional formula for `borkarHorizonIndex`. -/
theorem borkarHorizonIndex_def (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : borkarHorizonIndex a n T =
    (by classical
      exact if h : ∃ k ≥ n, T ≤ ∑ i ∈ Finset.Icc n k, a i then Nat.find h else n) := by
  rfl

/-- `borkarHorizonIndex a n T` is always at least `n`. -/
theorem le_borkarHorizonIndex (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : n ≤ borkarHorizonIndex a n T := by
  classical
  rw [borkarHorizonIndex_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- For nonnegative non-summable step sizes `a`, partial sums `∑_{i=n}^k a_i` reach `T`. -/
theorem exists_le_sum_Icc_of_not_summable {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_div : ¬ Summable a) (n : ℕ) (T : ℝ) : ∃ k ≥ n, T ≤ ∑ i ∈ Finset.Icc n k, a i := by
  have htop := (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (htop.eventually_ge_atTop (ProbabilityTheory.stepClock a n + T))
  refine ⟨max n m, le_max_left n m, ?_⟩
  have hsub : T ≤
      ProbabilityTheory.stepClock a (max n m) - ProbabilityTheory.stepClock a n := by
    linarith [hm (max n m) (le_max_right n m)]
  rw [ProbabilityTheory.stepClock_sub_of_le (le_max_left n m)] at hsub
  exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
    fun i _ _ ↦ ha_nn i)

/-- At `k = borkarHorizonIndex a n T`, the sum `∑_{i=n}^k a_i` is at least `T`. -/
theorem le_sum_Icc_borkarHorizonIndex {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_div : ¬ Summable a) (n : ℕ) (T : ℝ) :
    T ≤ ∑ i ∈ Finset.Icc n (borkarHorizonIndex a n T), a i := by
  classical
  have hex := exists_le_sum_Icc_of_not_summable ha_nn ha_div n T
  rw [borkarHorizonIndex_def]; split_ifs; exact (Nat.find_spec hex).2

/-- Minimality of `borkarHorizonIndex a n T`: for `n ≤ k < borkarHorizonIndex a n T`,
`∑_{i=n}^k a_i < T`. -/
theorem sum_Icc_lt_of_lt_borkarHorizonIndex {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_div : ¬ Summable a) {n k : ℕ} {T : ℝ} (hnk : n ≤ k)
    (hk : k < borkarHorizonIndex a n T) : ∑ i ∈ Finset.Icc n k, a i < T := by
  classical
  have hex := exists_le_sum_Icc_of_not_summable ha_nn ha_div n T
  rw [borkarHorizonIndex_def] at hk; split_ifs at hk
  by_contra hnot; exact Nat.find_min hex hk ⟨hnk, not_lt.mp hnot⟩

/-- Combined specification of `borkarHorizonIndex a n T` under nonnegative divergent `a`. -/
theorem borkarHorizonIndex_spec {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_div : ¬ Summable a)
    (n : ℕ) (T : ℝ) : n ≤ borkarHorizonIndex a n T ∧
      T ≤ ∑ i ∈ Finset.Icc n (borkarHorizonIndex a n T), a i ∧
      ∀ k, n ≤ k → k < borkarHorizonIndex a n T → ∑ i ∈ Finset.Icc n k, a i < T :=
  ⟨le_borkarHorizonIndex a n T, le_sum_Icc_borkarHorizonIndex ha_nn ha_div n T,
    fun _ hnk hk ↦ sum_Icc_lt_of_lt_borkarHorizonIndex ha_nn ha_div hnk hk⟩

/-- Asymptotic rate-of-change noise condition (`as:borkar_noise`, `icml2025.tex:1855`):
for every `T > 0`, `sup_{n ≤ j ≤ m(n, T)} ‖∑_{i=n}^j a_i • η_i‖ → 0` as `n → ∞`. -/
def HasAsymptoticRateOfChange {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (η : ℕ → E) : Prop :=
  ∀ T > 0, Tendsto
    (fun n ↦ (Finset.Icc n (borkarHorizonIndex a n T)).sup'
      (Finset.nonempty_Icc.mpr (le_borkarHorizonIndex a n T))
      (fun j ↦ ‖∑ i ∈ Finset.Icc n j, a i • η i‖)) atTop (𝓝 0)

/-- Characterization of `HasAsymptoticRateOfChange`. -/
theorem hasAsymptoticRateOfChange_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {η : ℕ → E} :
    HasAsymptoticRateOfChange a η ↔ ∀ T > 0, Tendsto
      (fun n ↦ (Finset.Icc n (borkarHorizonIndex a n T)).sup'
        (Finset.nonempty_Icc.mpr (le_borkarHorizonIndex a n T))
        (fun j ↦ ‖∑ i ∈ Finset.Icc n j, a i • η i‖)) atTop (𝓝 0) :=
  Iff.rfl

private lemma tendsto_sup'_Icc_zero_of_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {η : ℕ → E} {T : ℝ}
    (hle : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ j ∈ Finset.Icc n (borkarHorizonIndex a n T), ‖∑ i ∈ Finset.Icc n j, a i • η i‖ ≤ ε) :
    Tendsto (fun n ↦ (Finset.Icc n (borkarHorizonIndex a n T)).sup'
      (Finset.nonempty_Icc.mpr (le_borkarHorizonIndex a n T))
      (fun j ↦ ‖∑ i ∈ Finset.Icc n j, a i • η i‖)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hle (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne := Finset.nonempty_Icc.mpr (le_borkarHorizonIndex a n T)
  have hsup_le := Finset.sup'_le hne _ (hN n hn)
  have hsup_nn : 0 ≤ (Finset.Icc n (borkarHorizonIndex a n T)).sup' hne
      (fun j ↦ ‖∑ i ∈ Finset.Icc n j, a i • η i‖) := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖∑ i ∈ Finset.Icc n j, a i • η i‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, le_borkarHorizonIndex a n T⟩))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith

/-- Uniform tail-norm bound `lim_{n→∞} sup_{j ≥ n} ‖∑_{i=n}^j a_i • η_i‖ = 0`
(`icml2025.tex:1623`) implies `HasAsymptoticRateOfChange a η`. -/
theorem hasAsymptoticRateOfChange_of_forall_tail_norm_sum_Icc_lt
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {a : ℕ → ℝ} {η : ℕ → E}
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ n, ‖∑ i ∈ Finset.Icc n j, a i • η i‖ < ε) :
    HasAsymptoticRateOfChange a η :=
  hasAsymptoticRateOfChange_iff.mpr fun _ _ ↦ tendsto_sup'_Icc_zero_of_le fun ε hε ↦ by
    obtain ⟨N, hN⟩ := htail ε hε
    exact ⟨N, fun n hn j hj ↦ (hN n hn j (Finset.mem_Icc.mp hj).1).le⟩

/-- If the weighted partial sums `∑_{k=0}^{n-1} a_k • η_k` form a Cauchy sequence, then
`HasAsymptoticRateOfChange a η` holds. -/
theorem hasAsymptoticRateOfChange_of_cauchySeq
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {a : ℕ → ℝ} {η : ℕ → E}
    (hc : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • η k)) :
    HasAsymptoticRateOfChange a η := by
  refine hasAsymptoticRateOfChange_of_forall_tail_norm_sum_Icc_lt fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N, fun n hn j hnj ↦ ?_⟩
  have hIco : Finset.Ico n (j + 1) = Finset.Icc n j := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsub : ∑ i ∈ Finset.Icc n j, a i • η i =
      (∑ i ∈ Finset.range (j + 1), a i • η i) - ∑ i ∈ Finset.range n, a i • η i := by
    rw [← hIco, ← Finset.sum_range_add_sum_Ico (fun i ↦ a i • η i) (hnj.trans (Nat.le_succ j)),
      add_sub_cancel_left]
  rw [hsub, ← dist_eq_norm]
  exact hN (j + 1) (hn.trans (hnj.trans (Nat.le_succ j))) n hn

/-- Under positive divergent step sizes, `HasAsymptoticRateOfChange a η` implies
`ProbabilityTheory.IsKushnerClarkNoise a η`. -/
theorem HasAsymptoticRateOfChange.isKushnerClarkNoise
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {a : ℕ → ℝ} {η : ℕ → E}
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (harc : HasAsymptoticRateOfChange a η) : ProbabilityTheory.IsKushnerClarkNoise a η := by
  rw [ProbabilityTheory.isKushnerClarkNoise_iff]
  intro T hT ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hasAsymptoticRateOfChange_iff.mp harc T hT) ε hε
  refine ⟨N, fun n hn m hnm hmT ↦ ?_⟩
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · simp [hε]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnj : n ≤ j := by omega
    have hIco : Finset.Ico n (j + 1) = Finset.Icc n j := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hj_le_m : j ≤ borkarHorizonIndex a n T := by
      by_contra hgt
      have hmlt : borkarHorizonIndex a n T < j := not_le.mp hgt
      have hm_le := le_sum_Icc_borkarHorizonIndex (fun k ↦ (ha_pos k).le) ha_div n T
      have hstrict := Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hmlt.le)
        (Finset.mem_Icc.mpr ⟨hnj, le_rfl⟩)
        (fun hmem ↦ not_lt_of_ge (Finset.mem_Icc.mp hmem).2 hmlt)
        (ha_pos j) (fun i _ _ ↦ (ha_pos i).le)
      have hclock : ∑ i ∈ Finset.Icc n j, a i ≤ T := by
        rw [← hIco, ← ProbabilityTheory.stepClock_sub_of_le hnm]; linarith
      linarith
    have hmem : j ∈ Finset.Icc n (borkarHorizonIndex a n T) := Finset.mem_Icc.mpr ⟨hnj, hj_le_m⟩
    have hle_sup := Finset.le_sup' (fun k ↦ ‖∑ i ∈ Finset.Icc n k, a i • η i‖) hmem
    have hd := hN n hn
    have hnn : 0 ≤ (Finset.Icc n (borkarHorizonIndex a n T)).sup' ⟨j, hmem⟩
        (fun k ↦ ‖∑ i ∈ Finset.Icc n k, a i • η i‖) := (norm_nonneg _).trans hle_sup
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    rw [hIco]; exact hle_sup.trans_lt hd

/-- Conversely, for nonnegative divergent step sizes `a n → 0`, `IsKushnerClarkNoise a η`
implies `HasAsymptoticRateOfChange a η`. -/
theorem isKushnerClarkNoise_hasAsymptoticRateOfChange
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {a : ℕ → ℝ} {η : ℕ → E}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0))
    (hkc : ProbabilityTheory.IsKushnerClarkNoise a η) : HasAsymptoticRateOfChange a η := by
  rw [hasAsymptoticRateOfChange_iff]
  refine fun T hT ↦ tendsto_sup'_Icc_zero_of_le fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ha_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ :=
    ProbabilityTheory.isKushnerClarkNoise_iff.mp hkc (T + 1) (by positivity) ε hε
  refine ⟨max N₁ N₂, fun n hn j hj ↦ ?_⟩
  obtain ⟨hnj, hjm⟩ := Finset.mem_Icc.mp hj
  have hIco : Finset.Ico n (j + 1) = Finset.Icc n j := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_le : ∑ i ∈ Finset.Icc n j, a i ≤ T + 1 := by
    rcases eq_or_lt_of_le hnj with rfl | hnj_lt
    · simp only [Finset.Icc_self, Finset.sum_singleton]
      exact (hN₁ n ((le_max_left N₁ N₂).trans hn)).le.trans (by linarith)
    · have hpred_lt : ∑ i ∈ Finset.Icc n (j - 1), a i < T :=
        sum_Icc_lt_of_lt_borkarHorizonIndex ha_nn ha_div (by omega)
          (lt_of_lt_of_le (by omega) hjm)
      have hsplit : Finset.Icc n j = insert j (Finset.Icc n (j - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega)]
      linarith [hN₁ j ((le_max_left N₁ N₂).trans (hn.trans hnj))]
  have hclock :
      ProbabilityTheory.stepClock a (j + 1) ≤ ProbabilityTheory.stepClock a n + (T + 1) := by
    rw [← hIco, ← ProbabilityTheory.stepClock_sub_of_le (hnj.trans (Nat.le_succ j))] at hsum_le
    linarith
  rw [← hIco]
  exact (hN₂ n ((le_max_right N₁ N₂).trans hn) (j + 1) (hnj.trans (Nat.le_succ j)) hclock).le

/-- Equivalence between `HasAsymptoticRateOfChange` and `ProbabilityTheory.IsKushnerClarkNoise`
under positive divergent step sizes tending to `0`. -/
theorem hasAsymptoticRateOfChange_iff_isKushnerClarkNoise
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {a : ℕ → ℝ} {η : ℕ → E}
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_zero : Tendsto a atTop (𝓝 0)) :
    HasAsymptoticRateOfChange a η ↔ ProbabilityTheory.IsKushnerClarkNoise a η :=
  ⟨HasAsymptoticRateOfChange.isKushnerClarkNoise ha_pos ha_div,
    isKushnerClarkNoise_hasAsymptoticRateOfChange (fun n ↦ (ha_pos n).le) ha_div ha_zero⟩

/-- `ProbabilityTheory.IsKushnerClarkNoise a` is closed under pointwise addition. -/
theorem isKushnerClarkNoise_add {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E} (h₁ : ProbabilityTheory.IsKushnerClarkNoise a ζ₁)
    (h₂ : ProbabilityTheory.IsKushnerClarkNoise a ζ₂) :
    ProbabilityTheory.IsKushnerClarkNoise a (fun k ↦ ζ₁ k + ζ₂ k) := by
  rw [ProbabilityTheory.isKushnerClarkNoise_iff] at h₁ h₂ ⊢
  intro T hT ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ T hT (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h₂ T hT (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn m hnm hmT ↦ ?_⟩
  simp_rw [smul_add, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans_lt (add_lt_add
    (hN₁ n ((le_max_left N₁ N₂).trans hn) m hnm hmT)
    (hN₂ n ((le_max_right N₁ N₂).trans hn) m hnm hmT) |>.trans_eq (add_halves ε))

/-- `ProbabilityTheory.IsKushnerClarkNoise a` is closed under pointwise negation. -/
theorem isKushnerClarkNoise_neg {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {ζ : ℕ → E} (h : ProbabilityTheory.IsKushnerClarkNoise a ζ) :
    ProbabilityTheory.IsKushnerClarkNoise a (fun k ↦ -ζ k) := by
  rw [ProbabilityTheory.isKushnerClarkNoise_iff] at h ⊢
  intro T hT ε hε; obtain ⟨N, hN⟩ := h T hT ε hε
  refine ⟨N, fun n hn m hnm hmT ↦ ?_⟩
  simp_rw [smul_neg, Finset.sum_neg_distrib, norm_neg]; exact hN n hn m hnm hmT

end IterationAndHorizon

/-! ### Finite-Dimensional Martingale-Difference Noise Convergence -/

section FiniteDimMartingaleBridge

private noncomputable def finBasisToEuclidean (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

/-- **Finite-dimensional eventwise martingale noise convergence (adapted weights)**: on a finite
measure space, in any finite-dimensional real normed space `E`, if `d` is an `L²` martingale
difference sequence and `w` is strongly adapted, then for `μ`-a.e. `ω`, summability of
`n ↦ w n ω ^ 2 * μ[‖d n‖² | ℱ n] ω` implies norm convergence of `weightedNoiseSum w d · ω`. -/
theorem ae_exists_tendsto_weightedNoiseSum_on_event_finiteDim
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ w n ω ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      ∃ s : E, Tendsto (fun n ↦ weightedNoiseSum w d n ω) atTop (𝓝 s) := by
  let eL := finBasisToEuclidean E
  let T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := eL.toContinuousLinearMap
  let S : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := eL.symm.toContinuousLinearMap
  let d' : ℕ → Ω → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun n ω ↦ T (d n ω)
  have hd' : IsMartingaleDifference d' ℱ μ := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun n ↦ T.continuous.comp_stronglyMeasurable (hd.stronglyMeasurable_succ n),
        fun n ↦ T.integrable_comp (hd.integrable n), fun n ↦ ?_⟩
    filter_upwards [T.comp_condExp_comm (hd.integrable n), hd.condExp_ae_eq_zero n]
      with ω hcomm hzero
    change μ[T ∘ d n | ℱ n] ω = 0
    rw [← hcomm]
    simp only [Function.comp_apply, Pi.zero_apply] at hzero ⊢
    rw [hzero, map_zero]
  have hd'_L2 : ∀ n, MemLp (d' n) 2 μ := fun n ↦ T.comp_memLp' (hd_L2 n)
  have hvar_le : ∀ n, μ[fun ω' ↦ ‖d' n ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ ‖T‖ ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω := fun n ↦ by
    have hpt : (fun ω' ↦ ‖d' n ω'‖ ^ 2) ≤ᵐ[μ] fun ω' ↦ ‖T‖ ^ 2 * ‖d n ω'‖ ^ 2 :=
      ae_of_all μ fun ω' ↦ by
        have := T.le_opNorm (d n ω')
        nlinarith [norm_nonneg (T (d n ω')), norm_nonneg T, norm_nonneg (d n ω')]
    have hmono := condExp_mono ((hd'_L2 n).integrable_norm_pow (by norm_num))
      (((hd_L2 n).integrable_norm_pow (by norm_num)).const_mul (‖T‖ ^ 2)) hpt (m := ℱ n)
    have hs : μ[‖T‖ ^ 2 • (fun ω' ↦ ‖d n ω'‖ ^ 2) | ℱ n] =ᵐ[μ]
        ‖T‖ ^ 2 • μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] :=
      condExp_smul (‖T‖ ^ 2) (fun ω' ↦ ‖d n ω'‖ ^ 2) (ℱ n)
    rw [show (‖T‖ ^ 2 • fun ω' ↦ ‖d n ω'‖ ^ 2) = fun ω' ↦ ‖T‖ ^ 2 * ‖d n ω'‖ ^ 2 from
      funext fun _ ↦ smul_eq_mul _ _] at hs
    have hsmul : μ[fun ω' ↦ ‖T‖ ^ 2 * ‖d n ω'‖ ^ 2 | ℱ n] =ᵐ[μ]
        fun ω ↦ ‖T‖ ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω :=
      hs.mono fun ω hω ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hω
    exact hmono.trans hsmul.le
  have hvar_nn : ∀ n, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖d' n ω'‖ ^ 2 | ℱ n] :=
    fun n ↦ condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  filter_upwards [hd'.ae_exists_tendsto_weightedNoiseSum_on_event hd'_L2 hw,
    ae_all_iff.mpr hvar_le, ae_all_iff.mpr hvar_nn] with ω hω_conv hω_le hω_nn hsum
  have hsum' : Summable (fun n ↦ w n ω ^ 2 * μ[fun ω' ↦ ‖d' n ω'‖ ^ 2 | ℱ n] ω) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hω_nn n)) (fun n ↦ by
      have hm := mul_le_mul_of_nonneg_left (hω_le n) (sq_nonneg (w n ω))
      linarith) (hsum.mul_left (‖T‖ ^ 2))
  obtain ⟨s', hs'⟩ := hω_conv hsum'
  refine ⟨S s', (S.continuous.tendsto s').comp (hs'.congr fun _ ↦ rfl) |>.congr fun n ↦ ?_⟩
  simp only [Function.comp_apply, weightedNoiseSum_def, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [S, T, d', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- Deterministic-weight specialization of
`ae_exists_tendsto_weightedNoiseSum_on_event_finiteDim`. -/
theorem ae_exists_tendsto_deterministic_weightedNoiseSum_on_event_finiteDim
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (a : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      ∃ s : E, Tendsto (fun n ↦ weightedNoiseSum (fun k _ ↦ a k) d n ω) atTop (𝓝 s) :=
  ae_exists_tendsto_weightedNoiseSum_on_event_finiteDim hd hd_L2
    (fun _ ↦ stronglyMeasurable_const)

/-- Eventwise Kushner–Clark criterion for `L²` martingale-difference sequences in any
finite-dimensional real normed space `E`. -/
theorem ae_isKushnerClarkNoise_on_event_finiteDim
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    (a : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω) →
      ProbabilityTheory.IsKushnerClarkNoise a (fun k ↦ d k ω) := by
  filter_upwards
    [ae_exists_tendsto_deterministic_weightedNoiseSum_on_event_finiteDim hd hd_L2 a]
    with ω hω hsum
  obtain ⟨s, hs⟩ := hω hsum
  exact ProbabilityTheory.isKushnerClarkNoise_of_tendsto
    (hs.congr fun n ↦ weightedNoiseSum_def (fun k _ ↦ a k) d n ω)

end FiniteDimMartingaleBridge

/-! ### Global ODE Flow and Continuum Connectedness of `ω`-Limit Sets -/

section ODEFlowAndOmegaLimit

/-- Global solution flow `(t, x) ↦ ODE.globalSolution h hv x t` of `dy/dt = h(y)`. -/
noncomputable def borkarFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) (t : ℝ) (x : E) : E :=
  ODE.globalSolution h hv x t

/-- Definitional formula for `borkarFlow`. -/
theorem borkarFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) :
    borkarFlow h hv = fun t x ↦ ODE.globalSolution h hv x t := by rfl

/-- Pointwise evaluation of `borkarFlow`. -/
@[grind =]
theorem borkarFlow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) (t : ℝ) (x : E) :
    borkarFlow h hv t x = ODE.globalSolution h hv x t := by rfl

/-- `borkarFlow` at time `0` is the identity. -/
@[simp, grind =]
theorem borkarFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) (x : E) : borkarFlow h hv 0 x = x :=
  ODE.globalSolution_zero h hv x

/-- Semigroup flow property of `borkarFlow`. -/
theorem borkarFlow_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) (t s : ℝ) (x : E) :
    borkarFlow h hv (t + s) x = borkarFlow h hv s (borkarFlow h hv t x) :=
  ODE.globalSolution_add h hv x t s

/-- `borkarFlow` solves `dy/dt = h(y)` at every time `t`. -/
theorem borkarFlow_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) (x : E) (t : ℝ) :
    HasDerivAt (fun u ↦ borkarFlow h hv u x) (h (borkarFlow h hv t x)) t :=
  ODE.hasDerivAt_globalSolution h hv x t

/-- Joint continuity of `(t, x) ↦ borkarFlow h hv t x` on `ℝ × E`. -/
theorem borkarFlow_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) :
    Continuous (Function.uncurry (borkarFlow h hv)) := ODE.continuous_globalSolution h hv

/-- `borkarFlow` is a continuous dynamical semigroup. -/
theorem borkarFlow_isContinuousSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : E → E) {K : ℝ≥0} (hv : LipschitzWith K h) :
    Dynamics.Semigroup.IsContinuousSemigroup (borkarFlow h hv) :=
  ProbabilityTheory.isContinuousSemigroup_of_continuousOn_uncurry (borkarFlow_zero h hv)
    (fun t s _ _ x ↦ by rw [add_comm, borkarFlow_add]) (borkarFlow_continuous h hv).continuousOn

/-- Independence of `borkarFlow` from the choice of Lipschitz constant. -/
theorem borkarFlow_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : E → E) {K K' : ℝ≥0} (hv : LipschitzWith K h) (hv' : LipschitzWith K' h) :
    borkarFlow h hv = borkarFlow h hv' :=
  funext fun t ↦ funext fun x ↦ congrFun (ODE.globalSolution_congr h hv hv' x) t

/-- Uniqueness of any global flow solving `dy/dt = h(y)` with initial condition `S 0 x = x`. -/
theorem eq_borkarFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : E → E} {K : ℝ≥0} (hv : LipschitzWith K h) {S : ℝ → E → E}
    (hS_zero : ∀ x, S 0 x = x) (hS_deriv : ∀ x t, HasDerivAt (fun u ↦ S u x) (h (S t x)) t) :
    S = borkarFlow h hv := by
  funext t x
  have hsol := ODE.eq_globalSolution h hv (hS_deriv x)
  rw [hS_zero x] at hsol; exact congrFun hsol t

/-- Existence and uniqueness of the global ODE flow under `as:borkar_lipschitz`. -/
theorem existsUnique_borkarFlow_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h : E → E}
    (hh_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) :
    ∃! S : ℝ → E → E, (∀ x, S 0 x = x) ∧ ∀ x t, HasDerivAt (fun u ↦ S u x) (h (S t x)) t := by
  obtain ⟨L, hL, hbound⟩ := hh_lip
  have hv : LipschitzWith ⟨L, hL.le⟩ h := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hbound x y
  exact ⟨borkarFlow h hv, ⟨borkarFlow_zero h hv, borkarFlow_hasDerivAt h hv⟩,
    fun _ hS ↦ eq_borkarFlow hv hS.1 hS.2⟩

/-- Characterization of `ProbabilityTheory.aptOmegaLimit X` as the decreasing intersection
`⋂ N : ℕ, closure (X '' Set.Ici (N : ℝ))`. -/
theorem aptOmegaLimit_eq_iInter_closure_image_Ici {M : Type*} [MetricSpace M] (X : ℝ → M) :
    ProbabilityTheory.aptOmegaLimit X = ⋂ N : ℕ, closure (X '' Set.Ici (N : ℝ)) := by
  ext z
  rw [ProbabilityTheory.mem_aptOmegaLimit_iff, Set.mem_iInter]
  constructor
  · rintro ⟨τ, hτ_top, hτ_lim⟩ N
    exact mem_closure_of_tendsto hτ_lim
      ((hτ_top.eventually_ge_atTop (N : ℝ)).mono fun k hk ↦ ⟨τ k, hk, rfl⟩)
  · intro hz
    have hex : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ dist (X t) z < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      obtain ⟨_, ⟨t, ht_ge, rfl⟩, hy⟩ :=
        Metric.mem_closure_iff.mp (hz k) ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨t, ht_ge, dist_comm z (X t) ▸ hy⟩
    choose τ hτ_ge hτ_dist using hex
    refine ⟨τ, tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop, Metric.tendsto_atTop.mpr
      fun ε hε ↦ ?_⟩
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds hε))
    exact ⟨K, fun k hk ↦ (hτ_dist k).trans (hK k hk)⟩

/-- For any continuous curve `X : ℝ → M` taking values in a compact subset `K ⊆ M` for `t ≥ 0`,
its sequential `ω`-limit set `ProbabilityTheory.aptOmegaLimit X` is connected. -/
theorem isConnected_aptOmegaLimit_of_isCompact {M : Type*} [MetricSpace M] {X : ℝ → M}
    (hX : Continuous X) {K : Set M} (hK : IsCompact K) (hXK : ∀ t ≥ 0, X t ∈ K) :
    IsConnected (ProbabilityTheory.aptOmegaLimit X) := by
  rw [aptOmegaLimit_eq_iInter_closure_image_Ici]
  let A : ℕ → Set M := fun N ↦ closure (X '' Set.Ici (N : ℝ))
  have hA_anti : Antitone A := fun m n hmn ↦
    closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)))
  exact TauCeti.isConnected_iInter_of_directed
    (fun i j ↦ ⟨max i j, hA_anti (le_max_left i j), hA_anti (le_max_right i j)⟩)
    (fun N ↦ ⟨X (N : ℝ), subset_closure ⟨(N : ℝ), Set.mem_Ici.mpr le_rfl, rfl⟩⟩)
    (fun N ↦ hK.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hXK t ((Nat.cast_nonneg N).trans ht))
        hK.isClosed))
    (fun N ↦ (isPreconnected_Ici.image X hX.continuousOn).closure)

end ODEFlowAndOmegaLimit

/-! ### Extended Borkar Theorems (`thm:borkar_2_thm1` and `thm:borkar_thm2`) -/

section BorkarTheorems

private lemma lipschitzWith_of_exists_pos {E : Type*} [NormedAddCommGroup E] {h : E → E} {L : ℝ}
    (hL : 0 < L) (hbound : ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL.le⟩ h := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
  rw [dist_eq_norm, dist_eq_norm]; exact hbound x y

private lemma ae_kushnerClarkNoise_total_of_borkar {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E}
    {a : ℕ → ℝ} {M ξ : ℕ → Ω → E} {y₀ : Ω → E} (ha_sq : Summable (fun n ↦ a n ^ 2))
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω))
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω) ∧
      ProbabilityTheory.IsKushnerClarkNoise a (fun n ↦ M (n + 1) ω + ξ (n + 1) ω) := by
  obtain ⟨K, hK, hK_var⟩ := hM_var
  have hcond_nn : ∀ n, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] :=
    fun n ↦ condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  filter_upwards [hy_bdd, hξ_arc, ae_all_iff.mpr hK_var, ae_all_iff.mpr hcond_nn,
    ae_isKushnerClarkNoise_on_event_finiteDim hM_mds hM_L2 a]
    with ω hbdd harc hvar hnn hkc_mds
  refine ⟨hbdd, ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hnorm_le : ∀ n, ‖borkarIterate h a M ξ y₀ n ω‖ ≤ R :=
    fun n ↦ mem_closedBall_zero_iff.mp (hR (Set.mem_range_self n))
  have hsum_var : Summable (fun n ↦ a n ^ 2 * μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ω) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hnn n)) (fun n ↦ ?_)
      (ha_sq.mul_right (K * (1 + R ^ 2)))
    have hsq_le : ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2 ≤ R ^ 2 := by
      have := norm_nonneg (borkarIterate h a M ξ y₀ n ω); nlinarith [hnorm_le n]
    exact mul_le_mul_of_nonneg_left
      ((hvar n).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)) (sq_nonneg _)
  exact isKushnerClarkNoise_add (hkc_mds hsum_var) (harc.isKushnerClarkNoise ha_pos ha_div)

/-- Almost-sure asymptotic pseudotrajectory property for `borkarIterate` along `borkarFlow`. -/
theorem ae_isAsymptoticPseudotrajectory_borkarIterate {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E} {K_lip : ℝ≥0}
    (hv : LipschitzWith K_lip h) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_sq : Summable (fun n ↦ a n ^ 2)) {M ξ : ℕ → Ω → E} {y₀ : Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω)) :
    ∀ᵐ ω ∂μ, ProbabilityTheory.IsAsymptoticPseudotrajectory (borkarFlow h hv)
      (ProbabilityTheory.interpolatedPath a (fun n ↦ borkarIterate h a M ξ y₀ n ω)) := by
  have ha_rm :=
    ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr ⟨fun n ↦ (ha_pos n).le, ha_div, ha_sq⟩
  filter_upwards [ae_kushnerClarkNoise_total_of_borkar ha_sq hM_mds hM_L2 hM_var hy_bdd hξ_arc
    ha_pos ha_div] with ω ⟨hbdd, hkc⟩
  exact ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt
    K_lip.coe_nonneg (fun x y ↦ by simpa [dist_eq_norm] using hv.dist_le_mul x y)
    (borkarFlow_zero h hv) (fun y r _ s _ ↦ borkarFlow_add h hv r s y)
    (borkarFlow_hasDerivAt h hv) ha_pos ha_div ha_rm.tendsto_zero
    (fun n ↦ by rw [borkarIterate_succ, add_assoc, add_zero]) hbdd hkc tendsto_const_nhds

private lemma tendsto_sSup_Icc_zero_of_norm_lt {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ → ℝ}
    (hg_cont : ∀ s, Continuous (g s)) (hg_nn : ∀ s t, 0 ≤ g s t)
    (hg_lt : ∀ ε > 0, ∃ t₀, ∀ s ≥ t₀, ∀ t ∈ Set.Icc s (s + T), g s t < ε) :
    Tendsto (fun s ↦ sSup (g s '' Set.Icc s (s + T))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := hg_lt (ε / 2) (half_pos hε)
  refine ⟨t₀, fun s hs ↦ ?_⟩
  have hle : sSup (g s '' Set.Icc s (s + T)) ≤ ε / 2 :=
    csSup_le ⟨g s s, ⟨s, ⟨le_rfl, by linarith⟩, rfl⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (ht₀ s hs t ht).le)
  have hnn : 0 ≤ sSup (g s '' Set.Icc s (s + T)) := (hg_nn s s).trans
    (le_csSup (isCompact_Icc.bddAbove_image (hg_cont s).continuousOn)
      ⟨s, ⟨le_rfl, by linarith⟩, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- **Appendix D Lemma (`thm:borkar_2_thm1`, `icml2025.tex:1930-1936`), `LipschitzWith` form**:
almost surely, for every `T > 0`, `yBar` uniformly tracks `y^s(t)` on `[s, s + T]` as well as
`y_{s+T}(t)` on `[s, s + T]` and `y_s(t)` on `[s - T, s]`. -/
theorem borkar_extension_thm1_of_lipschitzWith {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E} {K_lip : ℝ≥0}
    (hv : LipschitzWith K_lip h) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_sq : Summable (fun n ↦ a n ^ 2)) {M ξ : ℕ → Ω → E} {y₀ : Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω)) :
    ∀ᵐ ω ∂μ, ∀ T > 0,
      let yBar := ProbabilityTheory.interpolatedPath a (fun n ↦ borkarIterate h a M ξ y₀ n ω)
      Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - borkarFlow h hv (t - s) (yBar s)‖) ''
          Set.Icc s (s + T))) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ sSup
          ((fun t ↦ ‖yBar t - borkarFlow h hv (t - (s + T)) (yBar (s + T))‖) ''
            Set.Icc s (s + T))) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - borkarFlow h hv (t - s) (yBar s)‖) ''
          Set.Icc (s - T) s)) atTop (𝓝 0) := by
  filter_upwards [ae_isAsymptoticPseudotrajectory_borkarIterate hv ha_pos ha_div ha_sq
    hM_mds hM_L2 hM_var hy_bdd hξ_arc] with ω hAPT T hT
  intro yBar
  have hy_cont := ProbabilityTheory.continuous_interpolatedPath ha_pos ha_div
    (fun n ↦ borkarIterate h a M ξ y₀ n ω)
  have hAPT' := ProbabilityTheory.isAsymptoticPseudotrajectory_iff.mp hAPT T hT
  have hf_tend : Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - borkarFlow h hv (t - s) (yBar s)‖) ''
      Set.Icc s (s + T))) atTop (𝓝 0) := by
    refine tendsto_sSup_Icc_zero_of_norm_lt hT.le (fun s ↦ (hy_cont.sub
      ((borkarFlow_continuous h hv).comp ((continuous_id.sub continuous_const).prodMk
        continuous_const))).norm) (fun _ _ ↦ norm_nonneg _) fun ε hε ↦ ?_
    obtain ⟨t₀, ht₀⟩ := hAPT' ε hε
    refine ⟨t₀, fun s hs t ht ↦ ?_⟩
    simpa only [show s + (t - s) = t by ring, dist_eq_norm] using
      ht₀ s hs (t - s) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hb_tend : Tendsto (fun s ↦ sSup
      ((fun t ↦ ‖yBar t - borkarFlow h hv (t - (s + T)) (yBar (s + T))‖) ''
        Set.Icc s (s + T))) atTop (𝓝 0) := by
    refine tendsto_sSup_Icc_zero_of_norm_lt hT.le (fun s ↦ (hy_cont.sub
      ((borkarFlow_continuous h hv).comp ((continuous_id.sub continuous_const).prodMk
        continuous_const))).norm) (fun _ _ ↦ norm_nonneg _) fun ε hε ↦ ?_
    have hexp_pos : 0 < Real.exp ((K_lip : ℝ) * T) := Real.exp_pos _
    obtain ⟨t₀, ht₀⟩ := hAPT' (ε / Real.exp ((K_lip : ℝ) * T)) (div_pos hε hexp_pos)
    refine ⟨t₀, fun s hs t ht ↦ ?_⟩
    let u : ℝ := s + T - t
    have hu : u ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have hback : yBar t = borkarFlow h hv (-u) (borkarFlow h hv u (yBar t)) := by
      rw [← borkarFlow_add h hv u (-u) (yBar t), add_neg_cancel, borkarFlow_zero]
    have hgron :=
      ODE.dist_globalSolution_le h hv (borkarFlow h hv u (yBar t)) (yBar (s + T)) (-u)
    have hapt_t := ht₀ t (hs.trans ht.1) u hu
    rw [show t + u = s + T by dsimp [u]; ring, dist_comm] at hapt_t
    have hexp_le : Real.exp ((K_lip : ℝ) * |-u|) ≤ Real.exp ((K_lip : ℝ) * T) := by
      rw [abs_neg, abs_of_nonneg hu.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 K_lip.coe_nonneg)
    rw [show t - (s + T) = -u by dsimp [u]; ring, ← dist_eq_norm, hback]
    exact ((hgron.trans (mul_le_mul_of_nonneg_left hexp_le dist_nonneg)).trans_lt
      (mul_lt_mul_of_pos_right hapt_t hexp_pos)).trans_eq (div_mul_cancel₀ ε hexp_pos.ne')
  have hb_shift : Tendsto (fun s ↦ sSup
      ((fun t ↦ ‖yBar t - borkarFlow h hv (t - s) (yBar s)‖) '' Set.Icc (s - T) s))
      atTop (𝓝 0) :=
    (hb_tend.comp ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr
      fun s ↦ (sub_eq_add_neg s T).symm)).congr fun s ↦ by
      simp only [Function.comp_apply, sub_add_cancel]
  exact ⟨hf_tend, hb_tend, hb_shift⟩

/-- **Appendix D Lemma (`thm:borkar_2_thm1`, `icml2025.tex:1930-1936`)**: stated directly under
Assumption `as:borkar_lipschitz` for any global flow `S` solving `dy/dt = h(y)`. -/
theorem borkar_extension_thm1 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E}
    (hh_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_sq : Summable (fun n ↦ a n ^ 2))
    {M ξ : ℕ → Ω → E} {y₀ : Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω))
    {S : ℝ → E → E} (hS_zero : ∀ x, S 0 x = x)
    (hS_deriv : ∀ x t, HasDerivAt (fun u ↦ S u x) (h (S t x)) t) :
    ∀ᵐ ω ∂μ, ∀ T > 0,
      let yBar := ProbabilityTheory.interpolatedPath a (fun n ↦ borkarIterate h a M ξ y₀ n ω)
      Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - S (t - s) (yBar s)‖) ''
          Set.Icc s (s + T))) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - S (t - (s + T)) (yBar (s + T))‖) ''
          Set.Icc s (s + T))) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - S (t - s) (yBar s)‖) ''
          Set.Icc (s - T) s)) atTop (𝓝 0) := by
  obtain ⟨_, hL, hbound⟩ := hh_lip
  have hv := lipschitzWith_of_exists_pos hL hbound
  rw [eq_borkarFlow hv hS_zero hS_deriv]
  exact borkar_extension_thm1_of_lipschitzWith hv ha_pos ha_div ha_sq
    hM_mds hM_L2 hM_var hy_bdd hξ_arc

/-- **Appendix D Theorem (`thm:borkar_thm2`, `icml2025.tex:1898-1904`), `LipschitzWith` form**:
a.s., `L(ω) = aptOmegaLimit (interpolatedPath a (y · ω))` is nonempty, compact, connected,
internally chain transitive for `borkarFlow h hv`, and `Metric.infDist (y_n ω) (L ω) → 0`. -/
theorem borkar_extension_thm2_of_lipschitzWith {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E} {K_lip : ℝ≥0}
    (hv : LipschitzWith K_lip h) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_sq : Summable (fun n ↦ a n ^ 2)) {M ξ : ℕ → Ω → E} {y₀ : Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω)) :
    ∀ᵐ ω ∂μ,
      let L := ProbabilityTheory.aptOmegaLimit
        (ProbabilityTheory.interpolatedPath a (fun n ↦ borkarIterate h a M ξ y₀ n ω))
      L.Nonempty ∧ IsCompact L ∧ IsConnected L ∧
        Dynamics.Semigroup.IsInternallyChainTransitive (borkarFlow h hv) L ∧
        Tendsto (fun n ↦ Metric.infDist (borkarIterate h a M ξ y₀ n ω) L) atTop (𝓝 0) := by
  have hS := borkarFlow_isContinuousSemigroup h hv
  have hS_cont := borkarFlow_continuous h hv
  have hclk := (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable
    fun n ↦ (ha_pos n).le).mpr ha_div
  filter_upwards [hy_bdd, ae_isAsymptoticPseudotrajectory_borkarIterate hv ha_pos ha_div ha_sq
    hM_mds hM_L2 hM_var hy_bdd hξ_arc] with ω hbdd hAPT
  intro L
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hK_comp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have hxK : ∀ n, borkarIterate h a M ξ y₀ n ω ∈ Metric.closedBall (0 : E) R :=
    fun n ↦ hR (Set.mem_range_self n)
  have hXK : ∀ t ≥ 0, ProbabilityTheory.interpolatedPath a
      (fun n ↦ borkarIterate h a M ξ y₀ n ω) t ∈ Metric.closedBall (0 : E) R := fun t _ ↦
    ProbabilityTheory.interpolatedPath_mem_of_convex ha_pos ha_div
      (convex_closedBall (0 : E) R) hxK t
  have hict :=
    hAPT.isInternallyChainTransitive_aptOmegaLimit hS hS_cont.continuousOn hK_comp hXK
  have hconn := isConnected_aptOmegaLimit_of_isCompact
    (ProbabilityTheory.continuous_interpolatedPath ha_pos ha_div _) hK_comp hXK
  obtain ⟨_, _, hdist⟩ :=
    ProbabilityTheory.tendsto_infDist_of_aptOmegaLimit_subset hK_comp hXK Subset.rfl
  exact ⟨hict.nonempty, hict.isCompact, hconn, hict, (hdist.comp hclk).congr fun n ↦ by
    simp only [Function.comp_apply, ProbabilityTheory.interpolatedPath_stepClock ha_pos]; rfl⟩

/-- **Appendix D Theorem (`thm:borkar_thm2`, `icml2025.tex:1898-1904`)**: stated directly under
Assumption `as:borkar_lipschitz` for any global flow `S` solving `dy/dt = h(y)`. -/
theorem borkar_extension_thm2 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → E}
    (hh_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y : E, ‖h x - h y‖ ≤ L * ‖x - y‖) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_sq : Summable (fun n ↦ a n ^ 2))
    {M ξ : ℕ → Ω → E} {y₀ : Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate h a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω))
    {S : ℝ → E → E} (hS_zero : ∀ x, S 0 x = x)
    (hS_deriv : ∀ x t, HasDerivAt (fun u ↦ S u x) (h (S t x)) t) :
    ∀ᵐ ω ∂μ, ∃ L : Set E, L.Nonempty ∧ IsCompact L ∧ IsConnected L ∧
      Dynamics.Semigroup.IsInternallyChainTransitive S L ∧
      Tendsto (fun n ↦ Metric.infDist (borkarIterate h a M ξ y₀ n ω) L) atTop (𝓝 0) := by
  obtain ⟨_, hL, hbound⟩ := hh_lip
  have hv := lipschitzWith_of_exists_pos hL hbound
  rw [eq_borkarFlow hv hS_zero hS_deriv]
  filter_upwards [borkar_extension_thm2_of_lipschitzWith hv ha_pos ha_div ha_sq
    hM_mds hM_L2 hM_var hy_bdd hξ_arc] with ω hω
  exact ⟨_, hω⟩

end BorkarTheorems

/-! ### Linear Contraction Specialization (`dy/dt = -y`) -/

section LinearContraction

/-- Explicit formula for `dy/dt = -y`: `borkarFlow (fun u ↦ -u) hv t x = Real.exp (-t) • x`. -/
theorem borkarFlow_neg_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : ℝ≥0} (hv : LipschitzWith K (fun u : E ↦ -u)) (t : ℝ) (x : E) :
    borkarFlow (fun u : E ↦ -u) hv t x = Real.exp (-t) • x := by
  have heq := eq_borkarFlow hv (S := fun τ z ↦ Real.exp (-τ) • z) (fun z ↦ by simp)
    (fun z τ ↦ by simpa [neg_smul] using (hasDerivAt_id' τ).neg.exp.smul_const z)
  exact (congrFun (congrFun heq t) x).symm

/-- Every internally chain transitive set of `t x ↦ exp (-t) • x` equals `{0}`. -/
theorem isInternallyChainTransitive_expContractionFlow_eq_singleton_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E}
    (hL : Dynamics.Semigroup.IsInternallyChainTransitive
      (Dynamics.Semigroup.expContractionFlow (E := E) 1) L) : L = {0} := by
  have hS := Dynamics.Semigroup.isContinuousSemigroup_expContractionFlow (E := E) 1
  have hV_empty : interior ((fun u : E ↦ ‖u‖) '' ({0} : Set E)) = ∅ := by
    rw [Set.image_singleton, norm_zero, Set.eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hr)
    have h0 := hball (Metric.mem_ball_self hε)
    have h1 := hball (show r + ε / 2 ∈ Metric.ball r ε by
      rw [Metric.mem_ball, Real.dist_eq, show r + ε / 2 - r = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith)
    simp only [Set.mem_singleton_iff] at h0 h1; linarith
  have hsub := (hL.const_and_subset_of_setLyapunov hS continuous_norm.continuousOn
    (V := fun u : E ↦ ‖u‖) (Λ := {0})
    (fun x _ t ht ↦ by
      rw [Dynamics.Semigroup.expContractionFlow_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-1 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [norm_nonneg x])
    (fun x _ heq ↦ by
      have h1 := heq zero_le_one
      rw [Dynamics.Semigroup.expContractionFlow_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_one] at h1
      have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg x])))
    hV_empty).2
  exact Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hL.nonempty, fun x hx ↦ hsub hx⟩

/-- **Linear contraction convergence (`icml2025.tex:1631-1635`)**: for `h(u) = -u`, bounded
`borkarIterate` sequences under `as:borkar_lr`, `as:borkar_mds`, and `as:borkar_noise` tend
almost surely to `0`. -/
theorem tendsto_borkarIterate_neg_id_ae_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a) (ha_sq : Summable (fun n ↦ a n ^ 2))
    {M ξ : ℕ → Ω → E} {y₀ : Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hM_mds : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ μ)
    (hM_L2 : ∀ n, MemLp (M (n + 1)) 2 μ)
    (hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n, μ[fun ω' ↦ ‖M (n + 1) ω'‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ K * (1 + ‖borkarIterate (fun u ↦ -u) a M ξ y₀ n ω‖ ^ 2))
    (hy_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded
      (Set.range fun n ↦ borkarIterate (fun u ↦ -u) a M ξ y₀ n ω))
    (hξ_arc : ∀ᵐ ω ∂μ, HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ borkarIterate (fun u ↦ -u) a M ξ y₀ n ω) atTop (𝓝 0) := by
  have hv : LipschitzWith 1 (fun u : E ↦ -u) := LipschitzWith.id.neg
  have hflow_eq : borkarFlow (fun u : E ↦ -u) hv =
      Dynamics.Semigroup.expContractionFlow (E := E) 1 := by
    funext t x
    rw [borkarFlow_neg_id hv t x, Dynamics.Semigroup.expContractionFlow_apply, neg_one_mul]
  filter_upwards [borkar_extension_thm2_of_lipschitzWith hv ha_pos ha_div ha_sq
    hM_mds hM_L2 hM_var hy_bdd hξ_arc] with ω ⟨_, _, _, hict, hdist⟩
  rw [hflow_eq] at hict
  rw [isInternallyChainTransitive_expContractionFlow_eq_singleton_zero hict] at hdist
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hdist.congr fun n ↦ by rw [Metric.infDist_singleton, dist_zero_right])

end LinearContraction

end Papers.arxiv_2409_19546
