module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Bandits
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# General Robust Aggregation Strategy (GROS): Robust UCB Regret Analysis (Section 4.2)

This module formalizes the logarithmic pseudo-regret analysis of Robust UCB in Section 4.2
(*Bandits*) of *GROS: A General Robust Aggregation Strategy* in Lean with standard axioms,
building on the estimator and concentration results in `Papers/arxiv_2402_15442/Bandits.lean`:

- **Round confidence radius and index identity**: `rucbRoundRadius` at confidence schedule
  $\delta_t = t^{-4}$ and its connection `rucbIndex_eq_add_rucbRoundRadius` to `rucbIndex`.
- **Repaired Robust UCB logarithmic regret theorem (Bubeck et al., Proposition 1)**:
  - `rucb_pseudoRegret_le_log` and `rucb_pseudoRegret_eps_one_le_log`: proving logarithmic
    pseudo-regret with explicit leading constant
    $2^{1 + 1/\epsilon}(4c) v_i^{1/\epsilon} / \Delta_i^{1/\epsilon}$
    (specializing to $16 c (v_i / \Delta_i) \log T + 5 \Delta_i$ at $\epsilon = 1$) under
    confidence schedule $\delta_t = t^{-4}$.
  - `rucb_pseudoRegret_of_fulfillsRobustMeanAssumption`: deduces logarithmic pseudo-regret
    from any estimator family satisfying `FulfillsRobustMeanAssumption` after warm-up round `t₀`
    with warm-up cap `N_{t₀, i} ≤ m₀` and per-round threshold `N_{t, i} ≥ n₀(t⁻⁴)` on `[t₀, T)`.
  - `gros_rucb_pseudoRegret_le_log` and `gros_rucb_pseudoRegret_of_warmup_ceil_le_log`: instantiate
    Robust UCB with `grosBanditMeanEstimator` ($\epsilon = 1$, $c = 512$), yielding explicit regret
    bound $\sum_{i : \Delta_i > 0} (\max(m_0 \Delta_i, 8192 (v_i / \Delta_i) \log T) + 5 \Delta_i)$
    and pure logarithmic regret when $m_0 = \lceil 8 \log(T^4) \rceil$.
  - `exists_nontrivial_gros_rucb_witness`: constructs an explicit stochastic two-armed Rademacher
    bandit (`L = 2`, `T = 1000`, `m₀ = ⌈8 log(T⁴)⌉`, `t₀ = 2 m₀`) and an inductive GROS-UCB
    policy satisfying every hypothesis of `gros_rucb_pseudoRegret_le_log` jointly.
- **Section 4.2 constant and warm-up counterexamples**:
  - `not_rucb_regret_const_32_from_c16`: shows that even under $c = 16$ and $\delta_t = t^{-2}$,
    the pull threshold $2 r(s, t) \le \Delta_i$ requires $s \ge 128 v_i \log t / \Delta_i^2$,
    exceeding the paper's displayed constant $32$ by a factor of $4$.
  - `not_warmup_t0_sufficient_for_all_t`: refutes the remark in lines 364–366 that verifying
    $N_{t_0, i} / \lceil 8 \log(t_0^2) \rceil \ge 1$ at a fixed warm-up time $t_0$ suffices for
    all subsequent rounds $t > t_0$.

## Main declarations

- `Papers.arxiv_2402_15442.rucbRoundRadius`,
  `Papers.arxiv_2402_15442.rucbRoundRadius_eq_rucbRadius`,
  `Papers.arxiv_2402_15442.rucbIndex_eq_add_rucbRoundRadius`: round confidence radius at
  schedule $\delta_t = t^{-4}$ and link to `rucbIndex`.
- `Papers.arxiv_2402_15442.rucb_pseudoRegret_le_log`,
  `Papers.arxiv_2402_15442.rucb_pseudoRegret_eps_one_le_log`,
  `Papers.arxiv_2402_15442.rucb_pseudoRegret_of_fulfillsRobustMeanAssumption`,
  `Papers.arxiv_2402_15442.gros_rucb_pseudoRegret_le_log`,
  `Papers.arxiv_2402_15442.gros_rucb_pseudoRegret_of_warmup_ceil_le_log`,
  `Papers.arxiv_2402_15442.exists_nontrivial_gros_rucb_witness`: rigorous Robust UCB logarithmic
  regret theorems under Assumption 1, for `grosBanditMeanEstimator`, and non-vacuity witness.
- `Papers.arxiv_2402_15442.not_rucb_regret_const_32_from_c16`,
  `Papers.arxiv_2402_15442.not_warmup_t0_sufficient_for_all_t`: algebraic and asymptotic
  counterexamples to the displayed constant `32` and fixed-`t₀` warm-up remark.

## Source correspondence

From `manuscript.tex` (Section 4.2, lines 359–371):

- Robust UCB index and Proposition 1 regret bound (lines 359–370): `rucbRoundRadius`,
  `rucbRoundRadius_eq_rucbRadius`, `rucbIndex_eq_add_rucbRoundRadius`, `rucb_pseudoRegret_le_log`,
  `rucb_pseudoRegret_eps_one_le_log`, `rucb_pseudoRegret_of_fulfillsRobustMeanAssumption`,
  `gros_rucb_pseudoRegret_le_log`, `gros_rucb_pseudoRegret_of_warmup_ceil_le_log`,
  `exists_nontrivial_gros_rucb_witness`.
- Counterexamples to line 369 constant `32` and lines 364–366 fixed-`t₀` warm-up remark:
  `not_rucb_regret_const_32_from_c16`, `not_warmup_t0_sufficient_for_all_t`.

## Formalization Notes

5. **Regret constant `32` and fixed-`t₀` warm-up condition (Section 4.2, lines 364–370)**:
   - At $\epsilon = 1$ with confidence level $\delta_t = t^{-2}$ and index
     $\hat{\mu} + v^{1/2}(c\log(t^2)/s)^{1/2}$, the pull threshold $2 r(s, t) \le \Delta_i$
     yields $s \ge 8 c v \log(t) / \Delta_i^2$ (leading coefficient $8c = 128$, not $32$, even
     under $c = 16$; verified in `not_rucb_regret_const_32_from_c16`). Under a union-bound-safe
     schedule $\delta_t = t^{-4}$ over past sample counts $s, s^* \le t$,
     `rucb_pseudoRegret_eps_one_le_log` proves leading coefficient $16c$ and additive term
     $5 \Delta_i$, yielding $\max(m_0 \Delta_i, 8192 (v_i / \Delta_i) \log T) + 5 \Delta_i$ for
     GROS (`c = 512`) in `gros_rucb_pseudoRegret_le_log`.
   - Lines 364–366 specify warming up up to a fixed round $t_0$ satisfying
     $N_{t_0, i} / \lceil 8 \log(t_0^2) \rceil \ge 1$ and then running the group-mean GROS
     index at all $t > t_0$; because $\lceil 8 \log(t^2) \rceil \to \infty$, any fixed sample
     count $N_0 \ge 1$ eventually falls strictly below $\lceil 8 \log(t^2) \rceil$
     (`not_warmup_t0_sufficient_for_all_t`), so warm-up up to horizon-dependent round $t_0$
     ensuring $N_{t, i} \ge \lceil 8 \log(t^4) \rceil$ for $t \in [t_0, T)$ (for example
     $m_0 = \lceil 8 \log(T^4) \rceil$ pulls per arm) is used in
     `gros_rucb_pseudoRegret_le_log` and witnessed in `exists_nontrivial_gros_rucb_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_15442

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_fun P t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section RobustUCBRegret

/-- Confidence radius of the Robust UCB algorithm at round `t` (using confidence schedule `t⁻⁴`
so union bounds over past sample counts `s, s* ≤ t` telescope cleanly). -/
@[expose] noncomputable def rucbRoundRadius (v c ε : ℝ) (t s : ℕ) : ℝ :=
  v ^ (1 / (1 + ε)) * (c * Real.log ((t : ℝ) ^ 4) / (s : ℝ)) ^ (ε / (1 + ε))

lemma rucbRoundRadius_def (v c ε : ℝ) (t s : ℕ) :
    rucbRoundRadius v c ε t s =
      v ^ (1 / (1 + ε)) * (c * Real.log ((t : ℝ) ^ 4) / (s : ℝ)) ^ (ε / (1 + ε)) := rfl

@[simp, grind =]
lemma rucbRoundRadius_apply (v c ε : ℝ) (t s : ℕ) :
    rucbRoundRadius v c ε t s =
      v ^ (1 / (1 + ε)) * (c * Real.log ((t : ℝ) ^ 4) / (s : ℝ)) ^ (ε / (1 + ε)) := rfl

lemma rucbRoundRadius_eq_rucbRadius (v c ε : ℝ) (t s : ℕ) :
    rucbRoundRadius v c ε t s = rucbRadius v c ε ((t : ℝ)⁻¹ ^ 4) s := by
  simp only [rucbRoundRadius_apply, rucbRadius_apply, inv_pow, inv_inv]

/-- Expresses `rucbIndex` at confidence schedule `δ = t⁻⁴` as `meanHat + rucbRoundRadius`
whenever `1 ≤ s`. -/
lemma rucbIndex_eq_add_rucbRoundRadius {meanHat v c ε : ℝ} {t s : ℕ} (hs : 1 ≤ s) :
    rucbIndex meanHat v c ε ((t : ℝ)⁻¹ ^ 4) s = meanHat + rucbRoundRadius v c ε t s := by
  have hs0 : s ≠ 0 := by omega
  simp only [rucbIndex_apply, hs0, ↓reduceIte, rucbRoundRadius_apply, inv_pow, inv_inv]

private theorem rucb_pseudoRegret_le_log_of_sMin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ} (hL : 0 < L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i)
    {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (μHat : Fin L → ℕ → ℕ → Ω → ℝ)
    (t₀ m₀ : ℕ) (ht₀ : L ≤ t₀) (hm₀ : ∀ (i : Fin L) (ω : Ω), armPullCount A t₀ i ω ≤ m₀)
    {T : ℕ} (hT : t₀ ≤ T)
    (sMin : ℕ → ℕ)
    (hsMin1 : ∀ t : ℕ, t₀ ≤ t → t < T → 1 ≤ sMin t)
    (hsMin : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T → sMin t ≤ armPullCount A t i ω)
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), t₀ ≤ t → t < T → A t ω = i →
      μHat iStar t (armPullCount A t iStar ω) ω +
          rucbRoundRadius (v iStar) c ε t (armPullCount A t iStar ω) ≤
        μHat i t (armPullCount A t i ω) ω +
          rucbRoundRadius (v i) c ε t (armPullCount A t i ω))
    (hUpper : ∀ (i : Fin L) (t s : ℕ), t₀ ≤ t → t < T → sMin t ≤ s → s ≤ t →
      P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω} ≤ (t : ℝ)⁻¹ ^ 4)
    (hLower : ∀ (t s : ℕ), t₀ ≤ t → t < T → sMin t ≤ s → s ≤ t →
      P.real {ω | μHat iStar t s ω + rucbRoundRadius (v iStar) c ε t s < μ iStar} ≤
        (t : ℝ)⁻¹ ^ 4) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (max (((m₀ - 1 : ℕ) : ℝ) * armGap (μ iStar) μ i)
            (((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) /
              (armGap (μ iStar) μ i) ^ (1 / ε) * Real.log (T : ℝ)) +
          5 * armGap (μ iStar) μ i) := by
  have hdecomp := banditPseudoRegret_eq_sum_gap_mul_expected_pullCount P (μ iStar) μ A hA T
  rw [hdecomp]
  have hfilter_sum :
      (∑ i : Fin L, armGap (μ iStar) μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
          armGap (μ iStar) μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin L ↦ 0 < armGap (μ iStar) μ i)]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ 0 < armGap (μ iStar) μ i),
          armGap (μ iStar) μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : armGap (μ iStar) μ i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hge : 0 ≤ armGap (μ iStar) μ i := armGap_nonneg hopt i
      rw [le_antisymm hle hge, zero_mul]
    rw [hzero, add_zero]
  rw [hfilter_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hΔ : 0 < armGap (μ iStar) μ i := (Finset.mem_filter.mp hi).2
  set Δ : ℝ := armGap (μ iStar) μ i
  have hL2 : 2 ≤ L := by
    by_contra hnot
    have hL1 : L = 1 := by omega
    have hi_eq : i = iStar := by
      have := i.isLt; have := iStar.isLt; ext; omega
    have hΔ0 : armGap (μ iStar) μ i = 0 := by rw [hi_eq, armGap_apply, sub_self]
    change 0 < armGap (μ iStar) μ i at hΔ
    linarith
  have ht₀2 : 2 ≤ t₀ := le_trans hL2 ht₀
  have hT2 : 2 ≤ T := le_trans ht₀2 hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let uReal : ℝ :=
    (2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε) * Real.log (T : ℝ) / Δ ^ ((1 + ε) / ε)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT2)
  have huReal_nn : 0 ≤ uReal := by
    dsimp only [uReal]
    have h1 : 0 ≤ v i ^ (1 / ε) := Real.rpow_nonneg (hv i).le _
    have h2 : 0 ≤ Δ ^ ((1 + ε) / ε) := Real.rpow_nonneg hΔ.le _
    positivity
  let u : ℕ := Nat.floor uReal + 1
  have hu1 : 1 ≤ u := Nat.le_add_left 1 _
  have hu_le : (u : ℝ) ≤ uReal + 2 := by
    have hfl : (Nat.floor uReal : ℝ) ≤ uReal := Nat.floor_le huReal_nn
    dsimp only [u]; push_cast; linarith
  have hu_gt_uReal : uReal < (u : ℝ) := by
    dsimp only [u]; push_cast; exact Nat.lt_floor_add_one uReal
  let U : ℕ := max m₀ u
  have hU_m₀ : m₀ ≤ U := le_max_left m₀ u
  have hU_u : u ≤ U := le_max_right m₀ u
  have hU_le : (U : ℝ) ≤ max ((m₀ - 1 : ℕ) : ℝ) uReal + 2 := by
    rcases le_or_gt m₀ 1 with hm1 | hm2
    · have hU_eq : U = u := max_eq_right (le_trans hm1 hu1)
      rw [hU_eq]
      linarith [le_max_right ((m₀ - 1 : ℕ) : ℝ) uReal]
    · have hm_real : (m₀ : ℝ) ≤ ((m₀ - 1 : ℕ) : ℝ) + 2 := by
        have h1 : m₀ ≤ (m₀ - 1) + 2 := by omega
        exact_mod_cast h1
      have hm_le_rhs : (m₀ : ℝ) ≤ max ((m₀ - 1 : ℕ) : ℝ) uReal + 2 := by
        linarith [le_max_left ((m₀ - 1 : ℕ) : ℝ) uReal]
      have hu_le_rhs : (u : ℝ) ≤ max ((m₀ - 1 : ℕ) : ℝ) uReal + 2 := by
        linarith [le_max_right ((m₀ - 1 : ℕ) : ℝ) uReal]
      change ((max m₀ u : ℕ) : ℝ) ≤ _
      rw [Nat.cast_max]
      exact max_le hm_le_rhs hu_le_rhs
  have hrad_lt_half : ∀ {t s : ℕ}, t₀ ≤ t → t < T → U ≤ s →
      rucbRoundRadius (v i) c ε t s < Δ / 2 := by
    intro t s htt₀ htT hs
    have hs_u : u ≤ s := le_trans hU_u hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hu1 hs_u)
    have ht2 : 2 ≤ t := le_trans ht₀2 htt₀
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log ((t : ℝ) ^ 4) ≤ 4 * Real.log (T : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos (by exact_mod_cast htT.le))
        (by norm_num)
    have hlog_t_nn : 0 ≤ Real.log ((t : ℝ) ^ 4) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      exact mul_nonneg (by norm_num) (Real.log_pos (by exact_mod_cast ht2)).le
    have hbase_le : c * Real.log ((t : ℝ) ^ 4) / (s : ℝ) ≤
        c * (4 * Real.log (T : ℝ)) / (s : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hc.le) hs_pos.le
    have huReal_pos : 0 < uReal := by
      dsimp only [uReal]
      have h1 : 0 < v i ^ (1 / ε) := Real.rpow_pos_of_pos (hv i) _
      have h2 : 0 < Δ ^ ((1 + ε) / ε) := Real.rpow_pos_of_pos hΔ _
      positivity
    have hs_gt_uReal : uReal < (s : ℝ) := hu_gt_uReal.trans_le (by exact_mod_cast hs_u)
    have hbase_lt2 : c * (4 * Real.log (T : ℝ)) / (s : ℝ) <
        c * (4 * Real.log (T : ℝ)) / uReal :=
      div_lt_div_of_pos_left (by positivity) huReal_pos hs_gt_uReal
    have hbase_eq : c * (4 * Real.log (T : ℝ)) / uReal =
        Δ ^ ((1 + ε) / ε) / ((2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε)) := by
      dsimp only [uReal]
      have h1 : (2 : ℝ) ^ (1 + 1 / ε) ≠ 0 := by positivity
      have h2 : v i ^ (1 / ε) ≠ 0 := (Real.rpow_pos_of_pos (hv i) _).ne'
      have h3 : Δ ^ ((1 + ε) / ε) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
      field_simp [hc.ne', hlogT_pos.ne', h1, h2, h3]
    have hpow_lt : (c * Real.log ((t : ℝ) ^ 4) / (s : ℝ)) ^ (ε / (1 + ε)) <
        (Δ ^ ((1 + ε) / ε) / ((2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε))) ^ (ε / (1 + ε)) := by
      refine Real.rpow_lt_rpow (div_nonneg (mul_nonneg hc.le hlog_t_nn) hs_pos.le)
        (hbase_le.trans_lt (hbase_lt2.trans_eq hbase_eq)) (by positivity)
    have hexp_eq :
        (v i) ^ (1 / (1 + ε)) *
          (Δ ^ ((1 + ε) / ε) / ((2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε))) ^ (ε / (1 + ε)) =
          Δ / 2 := by
      have h1pε : 1 + ε ≠ 0 := by linarith
      have hden_nn : 0 ≤ (2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hv i).le _)
      have hdiv : (Δ ^ ((1 + ε) / ε) / ((2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε))) ^ (ε / (1 + ε)) =
          Δ / (2 * (v i) ^ (1 / (1 + ε))) := by
        rw [Real.div_rpow (Real.rpow_nonneg hΔ.le _) hden_nn,
          ← Real.rpow_mul hΔ.le,
          show ((1 + ε) / ε) * (ε / (1 + ε)) = 1 by field_simp [hε0.ne', h1pε],
          Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hv i).le _),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (hv i).le,
          show (1 + 1 / ε) * (ε / (1 + ε)) = 1 by field_simp [hε0.ne', h1pε]; ring,
          show (1 / ε) * (ε / (1 + ε)) = 1 / (1 + ε) by field_simp [hε0.ne', h1pε],
          Real.rpow_one]
      rw [hdiv]
      have hv_ne : (v i) ^ (1 / (1 + ε)) ≠ 0 := (Real.rpow_pos_of_pos (hv i) _).ne'
      field_simp [hv_ne]
    calc
      rucbRoundRadius (v i) c ε t s
          = (v i) ^ (1 / (1 + ε)) * (c * Real.log ((t : ℝ) ^ 4) / (s : ℝ)) ^ (ε / (1 + ε)) :=
            rfl
      _ < (v i) ^ (1 / (1 + ε)) *
          (Δ ^ ((1 + ε) / ε) / ((2 : ℝ) ^ (1 + 1 / ε) * v i ^ (1 / ε))) ^ (ε / (1 + ε)) :=
        mul_lt_mul_of_pos_left hpow_lt (Real.rpow_pos_of_pos (hv i) _)
      _ = Δ / 2 := hexp_eq
  have hpull_pointwise : ∀ ω : Ω,
      (armPullCount A T i ω : ℝ) ≤
        (U : ℝ) + ∑ t ∈ Finset.Ico t₀ T,
          if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0 := fun ω ↦ by
    have hm₀_i : armPullCount A t₀ i ω ≤ U := (hm₀ i ω).trans hU_m₀
    have hcount_le : armPullCount A T i ω ≤
        U + ∑ t ∈ Finset.Ico t₀ T, if A t ω = i ∧ U ≤ armPullCount A t i ω then 1 else 0 := by
      have hstep : ∀ k : ℕ, t₀ ≤ k →
          armPullCount A k i ω ≤
            U + ∑ t ∈ Finset.Ico t₀ k, if A t ω = i ∧ U ≤ armPullCount A t i ω then 1 else 0 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; exact hm₀_i
        | succ k hk ih =>
          rw [armPullCount_succ, Finset.sum_Ico_succ_top hk]
          by_cases hA_eq : A k ω = i
          · by_cases hge_U : U ≤ armPullCount A k i ω
            · simp only [hA_eq, hge_U, and_self, ite_true]; omega
            · simp only [hA_eq, hge_U, and_false, ite_true, ite_false]; omega
          · simp only [hA_eq, false_and, ite_false]; omega
      exact hstep T hT
    exact_mod_cast hcount_le
  have hbad_prob : ∀ t ∈ Finset.Ico t₀ T,
      P.real {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} ≤ 2 * (t : ℝ)⁻¹ ^ 3 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rcases ht with ⟨htt₀, htT⟩
    have ht_pos_nat : 0 < t := by omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos_nat
    have hsMin_t1 : 1 ≤ sMin t := hsMin1 t htt₀ htT
    have hsub : {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} ⊆
        (⋃ s ∈ Finset.Icc (max U (sMin t)) t,
            {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) ∪
          (⋃ sStar ∈ Finset.Icc (sMin t) t,
            {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar}) := by
      intro ω ⟨hAt, hN_ge⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc,
        not_or, not_exists, not_lt] at hnot
      have hN_max : max U (sMin t) ≤ armPullCount A t i ω :=
        max_le hN_ge (hsMin i t ω htt₀ htT)
      have hN_le : armPullCount A t i ω ≤ t := armPullCount_le A t i ω
      have hNStar_ge : sMin t ≤ armPullCount A t iStar ω := hsMin iStar t ω htt₀ htT
      have hNStar_le : armPullCount A t iStar ω ≤ t := armPullCount_le A t iStar ω
      have hgood_i := hnot.1 (armPullCount A t i ω) ⟨hN_max, hN_le⟩
      have hgood_Star := hnot.2 (armPullCount A t iStar ω) ⟨hNStar_ge, hNStar_le⟩
      have hsel := hSelect t ω i htt₀ htT hAt
      have hrad := hrad_lt_half htt₀ htT hN_ge
      have hΔ_eq : μ iStar - μ i = Δ := rfl
      linarith
    have hprob_u1 :
        P.real (⋃ s ∈ Finset.Icc (max U (sMin t)) t,
          {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) ≤
          ∑ s ∈ Finset.Icc (max U (sMin t)) t,
            P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω} :=
      measureReal_biUnion_finset_le _ _
    have hprob_u2 :
        P.real (⋃ sStar ∈ Finset.Icc (sMin t) t,
          {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar}) ≤
          ∑ sStar ∈ Finset.Icc (sMin t) t,
            P.real {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar} :=
      measureReal_biUnion_finset_le _ _
    have hsum1 :
        (∑ s ∈ Finset.Icc (max U (sMin t)) t,
          P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) ≤
          (t : ℝ) * (t : ℝ)⁻¹ ^ 4 := by
      have h1 : (∑ s ∈ Finset.Icc (max U (sMin t)) t,
          P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) ≤
          ∑ _s ∈ Finset.Icc (max U (sMin t)) t, (t : ℝ)⁻¹ ^ 4 := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        exact hUpper i t s htt₀ htT ((le_max_right U (sMin t)).trans hs.1) hs.2
      refine h1.trans ?_
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((t + 1 - max U (sMin t) : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (by omega : t + 1 - max U (sMin t) ≤ t)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsum2 :
        (∑ sStar ∈ Finset.Icc (sMin t) t,
          P.real {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar}) ≤
          (t : ℝ) * (t : ℝ)⁻¹ ^ 4 := by
      have h1 : (∑ sStar ∈ Finset.Icc (sMin t) t,
          P.real {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar}) ≤
          ∑ _sStar ∈ Finset.Icc (sMin t) t, (t : ℝ)⁻¹ ^ 4 := by
        refine Finset.sum_le_sum fun sStar hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        exact hLower t sStar htt₀ htT hs.1 hs.2
      refine h1.trans ?_
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((t + 1 - sMin t : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (by omega : t + 1 - sMin t ≤ t)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hpow_eq : (t : ℝ) * (t : ℝ)⁻¹ ^ 4 = (t : ℝ)⁻¹ ^ 3 := by
      field_simp [ht_pos.ne']
    calc
      P.real {ω | A t ω = i ∧ U ≤ armPullCount A t i ω}
          ≤ P.real ((⋃ s ∈ Finset.Icc (max U (sMin t)) t,
              {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) ∪
            (⋃ sStar ∈ Finset.Icc (sMin t) t,
              {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar})) :=
            measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real (⋃ s ∈ Finset.Icc (max U (sMin t)) t,
            {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω}) +
          P.real (⋃ sStar ∈ Finset.Icc (sMin t) t,
            {ω | μHat iStar t sStar ω + rucbRoundRadius (v iStar) c ε t sStar < μ iStar}) :=
            measureReal_union_le _ _
      _ ≤ 2 * (t : ℝ)⁻¹ ^ 3 := by linarith
  have hint_pull :
      ∫ ω, (armPullCount A T i ω : ℝ) ∂P ≤
        (U : ℝ) + ∑ t ∈ Finset.Ico t₀ T, P.real {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} := by
    have hmeas_ev : ∀ t, MeasurableSet {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} := fun t ↦
      (measurableSet_eq_fun (hA t) measurable_const).inter
        (measurableSet_le measurable_const (measurable_armPullCount A hA t i))
    have hInt_ind : ∀ t, Integrable (fun ω ↦
        if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) P := fun t ↦
      Integrable.of_bound
        (Measurable.ite (hmeas_ev t) measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    have hInt_sum : Integrable (fun ω ↦
        ∑ t ∈ Finset.Ico t₀ T, if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) P :=
      integrable_finset_sum_fun P _ fun t _ ↦ hInt_ind t
    have hInt_rhs : Integrable (fun ω ↦
        (U : ℝ) + ∑ t ∈ Finset.Ico t₀ T,
          if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) P :=
      (integrable_const _).add hInt_sum
    have hInt_lhs : Integrable (fun ω ↦ (armPullCount A T i ω : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_armPullCount A hA T i)).aestronglyMeasurable (T : ℝ)
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast armPullCount_le A T i ω)
    calc
      ∫ ω, (armPullCount A T i ω : ℝ) ∂P
          ≤ ∫ ω, ((U : ℝ) + ∑ t ∈ Finset.Ico t₀ T,
              if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) ∂P :=
            integral_mono hInt_lhs hInt_rhs hpull_pointwise
      _ = (U : ℝ) + ∑ t ∈ Finset.Ico t₀ T,
            ∫ ω, (if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) ∂P := by
            rw [integral_add (integrable_const _) hInt_sum,
              integral_const, probReal_univ, one_smul,
              integral_finset_sum_fun P _ fun t _ ↦ hInt_ind t]
      _ = (U : ℝ) + ∑ t ∈ Finset.Ico t₀ T,
            P.real {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} := by
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have heq : (fun ω ↦ if A t ω = i ∧ U ≤ armPullCount A t i ω then (1 : ℝ) else 0) =
                {ω | A t ω = i ∧ U ≤ armPullCount A t i ω}.indicator (fun _ ↦ (1 : ℝ)) := by
              ext ω; simp [Set.indicator_apply]
            rw [heq, integral_indicator (hmeas_ev t), setIntegral_const, smul_eq_mul, mul_one]
  have hsum_inv_cube : ∑ t ∈ Finset.Ico t₀ T, (2 : ℝ) * (t : ℝ)⁻¹ ^ 3 ≤ 3 := by
    have hsub_ico : Finset.Ico t₀ T ⊆ Finset.Ico 2 (max 2 T) :=
      Finset.Ico_subset_Ico ht₀2 (le_max_right 2 T)
    have h1 : ∑ t ∈ Finset.Ico t₀ T, (2 : ℝ) * (t : ℝ)⁻¹ ^ 3 ≤
        ∑ t ∈ Finset.Ico 2 (max 2 T), (2 : ℝ) * (t : ℝ)⁻¹ ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ ↦ by positivity)
    have h2 : ∑ t ∈ Finset.Ico 2 (max 2 T), (2 : ℝ) * (t : ℝ)⁻¹ ^ 3 ≤
        ∑ t ∈ Finset.Ico 2 (max 2 T), (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      have htm1 : 0 < (t : ℝ) - 1 := by linarith
      have hdiff : 1 / ((t : ℝ) - 1) - 1 / (t : ℝ) = 1 / ((t : ℝ) * ((t : ℝ) - 1)) := by
        field_simp [ht_ne, htm1.ne']; ring
      rw [hdiff]
      have hcube : 2 * (t : ℝ)⁻¹ ^ 3 = 2 / (t : ℝ) ^ 3 := by ring
      have ht_sq : 4 ≤ (t : ℝ) ^ 2 := by nlinarith
      have ht_cube : 2 * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by
        calc
          2 * (t : ℝ) ^ 2 ≤ (t : ℝ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
          _ = (t : ℝ) ^ 3 := by ring
      rw [hcube, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : ∑ t ∈ Finset.Ico 2 (max 2 T), (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) =
        1 - 1 / ((max 2 T : ℕ) : ℝ) - 1 / (((max 2 T : ℕ) : ℝ) * (((max 2 T : ℕ) : ℝ) - 1)) := by
      have hsucc : ∀ m : ℕ, 2 ≤ m →
          ∑ t ∈ Finset.Ico 2 m, (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) = 1 - 1 / ((m : ℝ) - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ih]
          push_cast
          have hm1 : (m : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hm0]; ring
      rw [hsucc (max 2 T) (le_max_left 2 T)]
      have hm2 : (2 : ℝ) ≤ ((max 2 T : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 T
      have hm1 : ((max 2 T : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have hm0 : ((max 2 T : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm0]; ring
    have h3 : 1 - 1 / ((max 2 T : ℕ) : ℝ) -
        1 / (((max 2 T : ℕ) : ℝ) * (((max 2 T : ℕ) : ℝ) - 1)) ≤ 1 := by
      have hm2 : (2 : ℝ) ≤ ((max 2 T : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 T
      have h1_nn : 0 ≤ 1 / ((max 2 T : ℕ) : ℝ) := by positivity
      have h2_nn : 0 ≤ 1 / (((max 2 T : ℕ) : ℝ) * (((max 2 T : ℕ) : ℝ) - 1)) := by
        have : 0 < ((max 2 T : ℕ) : ℝ) - 1 := by linarith
        positivity
      linarith
    linarith
  have hpull_bound : ∫ ω, (armPullCount A T i ω : ℝ) ∂P ≤
      max ((m₀ - 1 : ℕ) : ℝ) uReal + 5 := by
    have hsum_bad :
        ∑ t ∈ Finset.Ico t₀ T, P.real {ω | A t ω = i ∧ U ≤ armPullCount A t i ω} ≤ 3 :=
      (Finset.sum_le_sum fun t ht ↦ hbad_prob t ht).trans hsum_inv_cube
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpull_bound hΔ.le
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  have h1pε_eq : Δ * uReal =
      ((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) / Δ ^ (1 / ε) * Real.log (T : ℝ) := by
    dsimp only [uReal]
    have hpow_split : Δ ^ ((1 + ε) / ε) = Δ * Δ ^ (1 / ε) := by
      rw [show (1 + ε) / ε = 1 + 1 / ε by field_simp [hε0.ne']; ring,
        Real.rpow_add hΔ, Real.rpow_one]
    rw [hpow_split]
    have hΔp : Δ ^ (1 / ε) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
    field_simp [hΔ_ne, hΔp]
  have hrhs_eq : Δ * (max ((m₀ - 1 : ℕ) : ℝ) uReal + 5) =
      max (((m₀ - 1 : ℕ) : ℝ) * Δ)
        (((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) / Δ ^ (1 / ε) * Real.log (T : ℝ)) +
        5 * Δ := by
    rw [mul_add, mul_max_of_nonneg _ _ hΔ.le, mul_comm Δ ((m₀ - 1 : ℕ) : ℝ), h1pε_eq, mul_comm Δ 5]
  exact hmul.trans_eq hrhs_eq

/-- **Repaired Robust UCB logarithmic pseudo-regret theorem (Bubeck--Cesa-Bianchi--Lugosi 2013,
Proposition 1)**:
Suppose a Robust UCB policy on `L` arms (with `0 < L`, optimal mean `μStar = μ iStar`, and
suboptimality gaps `Δ i = μStar - μ i ≥ 0`) pulls each arm once during rounds `0, ..., L - 1` and,
at every round `t ≥ L`, pulls an arm maximizing
`μ_hat_t(i, N_{t, i}) + rucbRoundRadius (v i) c ε t (N_{t, i})`,
where at each `(t, i, s)` with `1 ≤ s ≤ t` the empirical estimator satisfies both one-sided tail
bounds of Assumption 1 at confidence `δ_t = t⁻⁴` (with `0 < ε` and `0 < c`).
Then for every horizon `T ≥ L`:
`banditPseudoRegret (μ iStar) μ A T P ≤`
`  ∑ i with 0 < Δ i, ((2^(1 + 1/ε) * (4 * c) * v i ^ (1/ε)) / (Δ i)^(1/ε) * log T + 5 * Δ i)`,
specializing at `ε = 1` to `16 * c * (v i / Δ i) * log T + 5 * Δ i`. -/
theorem rucb_pseudoRegret_le_log {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ} (hL : 0 < L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i)
    {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (μHat : Fin L → ℕ → ℕ → Ω → ℝ)
    (hInit : ∀ (i : Fin L) (t : ℕ) (ω : Ω), L ≤ t → 1 ≤ armPullCount A t i ω)
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), L ≤ t → A t ω = i →
      μHat iStar t (armPullCount A t iStar ω) ω +
          rucbRoundRadius (v iStar) c ε t (armPullCount A t iStar ω) ≤
        μHat i t (armPullCount A t i ω) ω +
          rucbRoundRadius (v i) c ε t (armPullCount A t i ω))
    (hUpper : ∀ (i : Fin L) (t s : ℕ), L ≤ t → 1 ≤ s → s ≤ t →
      P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω} ≤ (t : ℝ)⁻¹ ^ 4)
    (hLower : ∀ (t s : ℕ), L ≤ t → 1 ≤ s → s ≤ t →
      P.real {ω | μHat iStar t s ω + rucbRoundRadius (v iStar) c ε t s < μ iStar} ≤
        (t : ℝ)⁻¹ ^ 4)
    {T : ℕ} (hT : L ≤ T) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) /
            (armGap (μ iStar) μ i) ^ (1 / ε) * Real.log (T : ℝ) +
          5 * armGap (μ iStar) μ i) := by
  have hm₀ : ∀ (i : Fin L) (ω : Ω), armPullCount A L i ω ≤ 1 := fun i ω ↦ by
    have hge : ∀ j : Fin L, 1 ≤ armPullCount A L j ω := fun j ↦ hInit j L ω le_rfl
    have hsum := sum_armPullCount A L ω
    by_contra hnot
    have hgt : 1 < armPullCount A L i ω := by omega
    have hsum_gt : ∑ j : Fin L, 1 < ∑ j : Fin L, armPullCount A L j ω :=
      Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum_gt
    omega
  have hgen := rucb_pseudoRegret_le_log_of_sMin P hL hopt hv hε0 hc A hA μHat L 1 le_rfl hm₀ hT
    (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl) (fun i t ω ht _ ↦ hInit i t ω ht)
    (fun t ω i ht _ hAt ↦ hSelect t ω i ht hAt)
    (fun i t s ht _ hs hst ↦ hUpper i t s ht hs hst)
    (fun t s ht _ hs hst ↦ hLower t s ht hs hst)
  refine hgen.trans_eq ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hΔ : 0 < armGap (μ iStar) μ i := (Finset.mem_filter.mp hi).2
  have hT1 : 1 ≤ T := le_trans hL hT
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT1)
  have hterm_nn :
      0 ≤ ((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) /
        (armGap (μ iStar) μ i) ^ (1 / ε) * Real.log (T : ℝ) := by
    have h1 : 0 ≤ v i ^ (1 / ε) := Real.rpow_nonneg (hv i).le _
    have h2 : 0 ≤ (armGap (μ iStar) μ i) ^ (1 / ε) := Real.rpow_nonneg hΔ.le _
    positivity
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, max_eq_right hterm_nn]

/-- Specialization of `rucb_pseudoRegret_le_log` at `ε = 1` (finite-variance case). -/
theorem rucb_pseudoRegret_eps_one_le_log {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ} (hL : 0 < L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 < c)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (μHat : Fin L → ℕ → ℕ → Ω → ℝ)
    (hInit : ∀ (i : Fin L) (t : ℕ) (ω : Ω), L ≤ t → 1 ≤ armPullCount A t i ω)
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), L ≤ t → A t ω = i →
      μHat iStar t (armPullCount A t iStar ω) ω +
          rucbRoundRadius (v iStar) c 1 t (armPullCount A t iStar ω) ≤
        μHat i t (armPullCount A t i ω) ω +
          rucbRoundRadius (v i) c 1 t (armPullCount A t i ω))
    (hUpper : ∀ (i : Fin L) (t s : ℕ), L ≤ t → 1 ≤ s → s ≤ t →
      P.real {ω | μ i + rucbRoundRadius (v i) c 1 t s < μHat i t s ω} ≤ (t : ℝ)⁻¹ ^ 4)
    (hLower : ∀ (t s : ℕ), L ≤ t → 1 ≤ s → s ≤ t →
      P.real {ω | μHat iStar t s ω + rucbRoundRadius (v iStar) c 1 t s < μ iStar} ≤
        (t : ℝ)⁻¹ ^ 4)
    {T : ℕ} (hT : L ≤ T) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (16 * c * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ) +
          5 * armGap (μ iStar) μ i) := by
  have hgen := rucb_pseudoRegret_le_log P hL hopt hv one_pos hc A hA μHat
    hInit hSelect hUpper hLower hT
  refine hgen.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (1 : ℝ) + 1 / (1 : ℝ) = 2 := by norm_num
  have h2 : (1 : ℝ) / (1 : ℝ) = 1 := by norm_num
  rw [h1, h2, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_one, Real.rpow_one]
  ring

/-- **Logarithmic pseudo-regret of Robust UCB from Bubeck--Cesa-Bianchi--Lugosi Assumption 1**:
given any empirical mean estimator `μHatRaw` satisfying `FulfillsRobustMeanAssumption ε c n₀`,
any Robust UCB policy on `L ≥ 2` arms warmed up through round `t₀ ≥ L` with at most `m₀` initial
pulls per arm (`armPullCount A t₀ i ω ≤ m₀`), satisfying `1 ≤ N_{t, i}` and `n₀ (t⁻⁴) ≤ N_{t, i}`
for all `t ∈ [t₀, T)`, and maximizing `rucbIndex` at confidence `δ_t = t⁻⁴` on `t ∈ [t₀, T)`
attains pseudo-regret bounded by
`∑_{i : Δ i > 0} (max (m₀ * Δ i) (...) + 5 * Δ i)`. -/
theorem rucb_pseudoRegret_of_fulfillsRobustMeanAssumption.{u} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} (hL2 : 2 ≤ L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i)
    {ε c : ℝ} {n₀ : ℝ → ℕ} {μHatRaw : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ}
    (hAssump : FulfillsRobustMeanAssumption.{u} ε c n₀ μHatRaw)
    (X : Fin L → ℕ → Ω → ℝ)
    (hX_indep : ∀ i : Fin L, iIndepFun (X i) P)
    (hX_ident : ∀ (i : Fin L) (m m' : ℕ), IdentDistrib (X i m) (X i m') P P)
    (hX_meas : ∀ (i : Fin L) (m : ℕ), AEMeasurable (X i m) P)
    (hX_int : ∀ (i : Fin L) (m : ℕ), Integrable (fun ω ↦ |X i m ω - μ i| ^ (1 + ε)) P)
    (hX_mean : ∀ (i : Fin L) (m : ℕ), ∫ ω, X i m ω ∂P = μ i)
    (hX_moment : ∀ (i : Fin L) (m : ℕ), ∫ ω, |X i m ω - μ i| ^ (1 + ε) ∂P ≤ v i)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (t₀ m₀ : ℕ) (ht₀ : L ≤ t₀) (hm₀ : ∀ (i : Fin L) (ω : Ω), armPullCount A t₀ i ω ≤ m₀)
    {T : ℕ} (hT : t₀ ≤ T)
    (hInit : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T → 1 ≤ armPullCount A t i ω)
    (hwarmup : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T →
      n₀ ((t : ℝ)⁻¹ ^ 4) ≤ armPullCount A t i ω)
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), t₀ ≤ t → t < T → A t ω = i →
      rucbIndex
          (μHatRaw (armPullCount A t iStar ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t iStar ω) ↦ X iStar r.1 ω))
          (v iStar) c ε ((t : ℝ)⁻¹ ^ 4) (armPullCount A t iStar ω) ≤
        rucbIndex
          (μHatRaw (armPullCount A t i ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t i ω) ↦ X i r.1 ω))
          (v i) c ε ((t : ℝ)⁻¹ ^ 4) (armPullCount A t i ω)) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (max ((m₀ : ℝ) * armGap (μ iStar) μ i)
            (((2 : ℝ) ^ (1 + 1 / ε) * (4 * c) * v i ^ (1 / ε)) /
              (armGap (μ iStar) μ i) ^ (1 / ε) * Real.log (T : ℝ)) +
          5 * armGap (μ iStar) μ i) := by
  have hL_pos : 0 < L := by omega
  let μHat : Fin L → ℕ → ℕ → Ω → ℝ :=
    fun i t s ω ↦ μHatRaw s ((t : ℝ)⁻¹ ^ 4) (fun r : Fin s ↦ X i r.1 ω)
  let sMin : ℕ → ℕ := fun t ↦ max 1 (n₀ ((t : ℝ)⁻¹ ^ 4))
  have hsMin1 : ∀ t : ℕ, t₀ ≤ t → t < T → 1 ≤ sMin t := fun _ _ _ ↦ le_max_left 1 _
  have hsMin : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T → sMin t ≤ armPullCount A t i ω :=
    fun i t ω htt₀ htT ↦ max_le (hInit i t ω htt₀ htT) (hwarmup i t ω htt₀ htT)
  have hSelect' : ∀ (t : ℕ) (ω : Ω) (i : Fin L), t₀ ≤ t → t < T → A t ω = i →
      μHat iStar t (armPullCount A t iStar ω) ω +
          rucbRoundRadius (v iStar) c ε t (armPullCount A t iStar ω) ≤
        μHat i t (armPullCount A t i ω) ω +
          rucbRoundRadius (v i) c ε t (armPullCount A t i ω) := by
    intro t ω i htt₀ htT hAt
    have hsel := hSelect t ω i htt₀ htT hAt
    rwa [rucbIndex_eq_add_rucbRoundRadius (hInit iStar t ω htt₀ htT),
      rucbIndex_eq_add_rucbRoundRadius (hInit i t ω htt₀ htT)] at hsel
  have hδ_ioo : ∀ {t : ℕ}, t₀ ≤ t → ((t : ℝ)⁻¹ ^ 4) ∈ Set.Ioo 0 1 := by
    intro t htt₀
    have htL : L ≤ t := le_trans ht₀ htt₀
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans hL2 htL)
    have ht_inv_pos : 0 < (t : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have ht_inv_lt1 : (t : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨pow_pos ht_inv_pos 4, pow_lt_one₀ ht_inv_pos.le ht_inv_lt1 (by decide)⟩
  have hTail : ∀ (i : Fin L) (t s : ℕ), t₀ ≤ t → t < T → sMin t ≤ s → s ≤ t →
      P.real {ω | μ i + rucbRoundRadius (v i) c ε t s < μHat i t s ω} ≤ (t : ℝ)⁻¹ ^ 4 ∧
        P.real {ω | μHat i t s ω + rucbRoundRadius (v i) c ε t s < μ i} ≤ (t : ℝ)⁻¹ ^ 4 := by
    intro i t s htt₀ _ hsMin_le _
    have hs1 : 1 ≤ s := (le_max_left 1 _).trans hsMin_le
    have hn0_le : n₀ ((t : ℝ)⁻¹ ^ 4) ≤ s := (le_max_right 1 _).trans hsMin_le
    have htail := hAssump.tail_le P (hδ_ioo htt₀) (by omega : 0 < s) hn0_le
      (fun r : Fin s ↦ X i r.1) (hv i).le
      ((hX_indep i).precomp Fin.val_injective)
      (fun r r' ↦ hX_ident i r.1 r'.1)
      (fun r ↦ hX_meas i r.1)
      (fun r ↦ hX_int i r.1)
      (fun r ↦ hX_mean i r.1)
      (fun r ↦ hX_moment i r.1)
    simpa only [μHat, rucbRoundRadius_eq_rucbRadius] using htail
  have hbound := rucb_pseudoRegret_le_log_of_sMin P hL_pos hopt hv hAssump.eps_pos hAssump.c_pos
    A hA μHat t₀ m₀ ht₀ hm₀ hT sMin hsMin1 hsMin hSelect'
    (fun i t s htt₀ htT hs1 hst ↦ (hTail i t s htt₀ htT hs1 hst).1)
    (fun t s htt₀ htT hs1 hst ↦ (hTail iStar t s htt₀ htT hs1 hst).2)
  refine hbound.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hΔ : 0 ≤ armGap (μ iStar) μ i := armGap_nonneg hopt i
  have hm_cast : ((m₀ - 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Nat.sub_le m₀ 1
  gcongr

/-- **Logarithmic pseudo-regret of Robust UCB with the GROS estimator**:
instantiating `rucb_pseudoRegret_of_fulfillsRobustMeanAssumption` with `grosBanditMeanEstimator`
(`ε = 1`, `c = 512`, `n₀ δ = ⌈8 log(δ⁻¹)⌉`) yields explicit pseudo-regret
bound `∑_{i : Δ i > 0} (max (m₀ * Δ i) (8192 * (v i / Δ i) * log T) + 5 * Δ i)` whenever `L ≥ 2`,
`L ≤ t₀ ≤ T`, `N_{t₀, i} ≤ m₀`, and `⌈8 log(t⁴)⌉ ≤ N_{t, i}` for all `t ∈ [t₀, T)`. -/
theorem gros_rucb_pseudoRegret_le_log.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : ℕ} (hL2 : 2 ≤ L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i)
    (X : Fin L → ℕ → Ω → ℝ)
    (hX_indep : ∀ i : Fin L, iIndepFun (X i) P)
    (hX_ident : ∀ (i : Fin L) (m m' : ℕ), IdentDistrib (X i m) (X i m') P P)
    (hX_meas : ∀ (i : Fin L) (m : ℕ), AEMeasurable (X i m) P)
    (hX_int : ∀ (i : Fin L) (m : ℕ), MemLp (X i m) 2 P)
    (hX_mean : ∀ (i : Fin L) (m : ℕ), ∫ ω, X i m ω ∂P = μ i)
    (hX_var : ∀ (i : Fin L) (m : ℕ), ∫ ω, (X i m ω - μ i) ^ 2 ∂P ≤ v i)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (t₀ m₀ : ℕ) (ht₀ : L ≤ t₀) (hm₀ : ∀ (i : Fin L) (ω : Ω), armPullCount A t₀ i ω ≤ m₀)
    {T : ℕ} (hT : t₀ ≤ T)
    (hwarmup : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T →
      Nat.ceil (8 * Real.log ((t : ℝ) ^ 4)) ≤ armPullCount A t i ω)
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), t₀ ≤ t → t < T → A t ω = i →
      rucbIndex
          (grosBanditMeanEstimator (armPullCount A t iStar ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t iStar ω) ↦ X iStar r.1 ω))
          (v iStar) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t iStar ω) ≤
        rucbIndex
          (grosBanditMeanEstimator (armPullCount A t i ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t i ω) ↦ X i r.1 ω))
          (v i) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t i ω)) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (max ((m₀ : ℝ) * armGap (μ iStar) μ i)
            (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ)) +
          5 * armGap (μ iStar) μ i) := by
  have hsq_eq : ∀ (i : Fin L) (m : ℕ),
      (fun ω ↦ |X i m ω - μ i| ^ ((1 : ℝ) + 1)) = fun ω ↦ (X i m ω - μ i) ^ 2 := by
    intro i m; ext ω
    have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast, sq_abs]
  have hX_int1p1 : ∀ (i : Fin L) (m : ℕ),
      Integrable (fun ω ↦ |X i m ω - μ i| ^ ((1 : ℝ) + 1)) P := fun i m ↦ by
    rw [hsq_eq i m]
    have hsub : MemLp (fun ω ↦ X i m ω - μ i) 2 P := (hX_int i m).sub (memLp_const (μ i))
    convert hsub.integrable_mul hsub using 1
    ext ω; rw [Pi.mul_apply, ← sq]
  have hX_mom1p1 : ∀ (i : Fin L) (m : ℕ),
      ∫ ω, |X i m ω - μ i| ^ ((1 : ℝ) + 1) ∂P ≤ v i := fun i m ↦ by
    rw [hsq_eq i m]; exact hX_var i m
  have hInit : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T → 1 ≤ armPullCount A t i ω :=
    fun i t ω htt₀ htT ↦ by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
      have hlog_pos : 0 < Real.log ((t : ℝ) ^ 4) :=
        Real.log_pos (one_lt_pow₀ (by linarith : (1 : ℝ) < (t : ℝ)) (by decide))
      have hceil_pos : 1 ≤ Nat.ceil (8 * Real.log ((t : ℝ) ^ 4)) :=
        Nat.ceil_pos.mpr (by positivity)
      exact hceil_pos.trans (hwarmup i t ω htt₀ htT)
  have hwarmup' : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T →
      Nat.ceil (8 * Real.log (((t : ℝ)⁻¹ ^ 4)⁻¹)) ≤ armPullCount A t i ω :=
    fun i t ω htt₀ htT ↦ by
      rw [inv_pow, inv_inv]
      exact hwarmup i t ω htt₀ htT
  have hgen := rucb_pseudoRegret_of_fulfillsRobustMeanAssumption.{u} P hL2 hopt hv
    gros_fulfillsRobustMeanAssumption.{u} X hX_indep hX_ident hX_meas hX_int1p1
    hX_mean hX_mom1p1 A hA t₀ m₀ ht₀ hm₀ hT hInit hwarmup' hSelect
  refine hgen.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (1 : ℝ) + 1 / (1 : ℝ) = 2 := by norm_num
  have h2 : (1 : ℝ) / (1 : ℝ) = 1 := by norm_num
  rw [h1, h2, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_one, Real.rpow_one]
  congr 1; congr 1; ring

/-- **Pure logarithmic GROS-RUCB regret bound under horizon-calibrated warm-up
`m₀ = ⌈8 log(T⁴)⌉`**: when `m₀ = Nat.ceil (8 * Real.log ((T : ℝ) ^ 4))` and every arm has
`m₀` pulls at `t₀` (`L ≤ t₀ ≤ T`), both warm-up and UCB phases scale logarithmically as
`max (32 * Δ i) (8192 * v i / Δ i) * log T + 6 * Δ i`. -/
theorem gros_rucb_pseudoRegret_of_warmup_ceil_le_log.{u} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} (hL2 : 2 ≤ L)
    {μ : Fin L → ℝ} {v : Fin L → ℝ} {iStar : Fin L}
    (hopt : ∀ i, μ i ≤ μ iStar) (hv : ∀ i, 0 < v i)
    (X : Fin L → ℕ → Ω → ℝ)
    (hX_indep : ∀ i : Fin L, iIndepFun (X i) P)
    (hX_ident : ∀ (i : Fin L) (m m' : ℕ), IdentDistrib (X i m) (X i m') P P)
    (hX_meas : ∀ (i : Fin L) (m : ℕ), AEMeasurable (X i m) P)
    (hX_int : ∀ (i : Fin L) (m : ℕ), MemLp (X i m) 2 P)
    (hX_mean : ∀ (i : Fin L) (m : ℕ), ∫ ω, X i m ω ∂P = μ i)
    (hX_var : ∀ (i : Fin L) (m : ℕ), ∫ ω, (X i m ω - μ i) ^ 2 ∂P ≤ v i)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t))
    (t₀ : ℕ) (ht₀ : L ≤ t₀) {T : ℕ} (hT : t₀ ≤ T)
    (hm₀ : ∀ (i : Fin L) (ω : Ω),
      armPullCount A t₀ i ω = Nat.ceil (8 * Real.log ((T : ℝ) ^ 4)))
    (hSelect : ∀ (t : ℕ) (ω : Ω) (i : Fin L), t₀ ≤ t → t < T → A t ω = i →
      rucbIndex
          (grosBanditMeanEstimator (armPullCount A t iStar ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t iStar ω) ↦ X iStar r.1 ω))
          (v iStar) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t iStar ω) ≤
        rucbIndex
          (grosBanditMeanEstimator (armPullCount A t i ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t i ω) ↦ X i r.1 ω))
          (v i) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t i ω)) :
    banditPseudoRegret (μ iStar) μ A T P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ 0 < armGap (μ iStar) μ i),
        (max (32 * armGap (μ iStar) μ i) (8192 * (v i / armGap (μ iStar) μ i)) * Real.log (T : ℝ) +
          6 * armGap (μ iStar) μ i) := by
  let m₀ : ℕ := Nat.ceil (8 * Real.log ((T : ℝ) ^ 4))
  have hmono : ∀ (i : Fin L) (t : ℕ) (ω : Ω), t₀ ≤ t → t < T →
      Nat.ceil (8 * Real.log ((t : ℝ) ^ 4)) ≤ armPullCount A t i ω := by
    intro i t ω htt₀ htT
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hpow_le : (t : ℝ) ^ 4 ≤ (T : ℝ) ^ 4 := by gcongr
    have hlog_le : 8 * Real.log ((t : ℝ) ^ 4) ≤ 8 * Real.log ((T : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos ht_pos 4) hpow_le) (by norm_num)
    have hceil_le : Nat.ceil (8 * Real.log ((t : ℝ) ^ 4)) ≤ m₀ :=
      Nat.ceil_mono hlog_le
    have hpull_mono : armPullCount A t₀ i ω ≤ armPullCount A t i ω := by
      simp only [armPullCount_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htt₀)
        (fun _ _ _ ↦ Nat.zero_le _)
    exact hceil_le.trans ((hm₀ i ω).symm.le.trans hpull_mono)
  have hgen := gros_rucb_pseudoRegret_le_log.{u} P hL2 hopt hv X hX_indep hX_ident hX_meas hX_int
    hX_mean hX_var A hA t₀ m₀ ht₀ (fun i ω ↦ (hm₀ i ω).le) hT hmono hSelect
  refine hgen.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hΔ : 0 < armGap (μ iStar) μ i := (Finset.mem_filter.mp hi).2
  have hT2 : 2 ≤ T := le_trans (le_trans hL2 ht₀) hT
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := (Real.log_pos (by exact_mod_cast hT2)).le
  have hm₀_le : (m₀ : ℝ) ≤ 32 * Real.log (T : ℝ) + 1 := by
    have hpow1 : (1 : ℝ) ≤ (T : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
    have hceil_lt :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.log_nonneg hpow1))
    have hpow : Real.log ((T : ℝ) ^ 4) = 4 * Real.log (T : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hm₀_mul : (m₀ : ℝ) * armGap (μ iStar) μ i ≤
      32 * armGap (μ iStar) μ i * Real.log (T : ℝ) + armGap (μ iStar) μ i := by
    have hmul := mul_le_mul_of_nonneg_right hm₀_le hΔ.le
    linarith
  have hmax1 :
      max ((m₀ : ℝ) * armGap (μ iStar) μ i)
          (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ)) ≤
        max (32 * armGap (μ iStar) μ i * Real.log (T : ℝ))
            (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ)) +
          armGap (μ iStar) μ i := by
    refine max_le ?_ ?_
    · linarith [le_max_left (32 * armGap (μ iStar) μ i * Real.log (T : ℝ))
        (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ))]
    · linarith [le_max_right (32 * armGap (μ iStar) μ i * Real.log (T : ℝ))
        (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ))]
  have hmax_factor :
      max (32 * armGap (μ iStar) μ i * Real.log (T : ℝ))
          (8192 * (v i / armGap (μ iStar) μ i) * Real.log (T : ℝ)) =
        max (32 * armGap (μ iStar) μ i) (8192 * (v i / armGap (μ iStar) μ i)) *
          Real.log (T : ℝ) :=
    (max_mul_of_nonneg _ _ hlogT_nn).symm
  linarith

/-- Explicit two-armed round-robin warm-up + GROS-UCB witness policy used in
`exists_nontrivial_gros_rucb_witness`. -/
noncomputable def grosRucbWitnessPolicy
    (t₀ : ℕ) (X : Fin 2 → ℕ → (ℕ → Fin 2 → ℕ) → ℝ)
    (v : Fin 2 → ℝ) : ℕ → (ℕ → Fin 2 → ℕ) → Fin 2
  | t, ω =>
    if _ht : t < t₀ then
      if t % 2 = 0 then (0 : Fin 2) else 1
    else
      let s₀ : ℕ := ∑ s : Fin t,
        if grosRucbWitnessPolicy t₀ X v s.1 ω = 0 then 1 else 0
      let s₁ : ℕ := ∑ s : Fin t,
        if grosRucbWitnessPolicy t₀ X v s.1 ω = 1 then 1 else 0
      let idx₀ : ℝ := rucbIndex
        (grosBanditMeanEstimator s₀ ((t : ℝ)⁻¹ ^ 4) (fun r : Fin s₀ ↦ X 0 r.1 ω))
        (v 0) 512 1 ((t : ℝ)⁻¹ ^ 4) s₀
      let idx₁ : ℝ := rucbIndex
        (grosBanditMeanEstimator s₁ ((t : ℝ)⁻¹ ^ 4) (fun r : Fin s₁ ↦ X 1 r.1 ω))
        (v 1) 512 1 ((t : ℝ)⁻¹ ^ 4) s₁
      if idx₀ ≤ idx₁ then (1 : Fin 2) else 0

private lemma armPullCount_eq_fin_sum {L : ℕ} {Ω : Type*} (A : ℕ → Ω → Fin L)
    (t : ℕ) (i : Fin L) (ω : Ω) :
    armPullCount A t i ω = ∑ s : Fin t, if A s.1 ω = i then 1 else 0 := by
  rw [armPullCount_apply]
  symm
  exact Finset.sum_bij (fun (s : Fin t) _ ↦ (s.1 : ℕ))
    (fun s _ ↦ Finset.mem_range.mpr s.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun s hs ↦ ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Joint non-vacuity witness for `gros_rucb_pseudoRegret_le_log` and
`gros_rucb_pseudoRegret_of_warmup_ceil_le_log`**: constructs a genuine two-armed stochastic
Rademacher bandit (`L = 2`, `μ = ![0, 1]`, `v = ![1, 1]`, horizon `T = 1000`, warm-up
`m₀ = ⌈8 log(T⁴)⌉`, `t₀ = 2 m₀ ≤ T`) together with the explicit round-robin + GROS-UCB policy
`grosRucbWitnessPolicy` and proves that every hypothesis of `gros_rucb_pseudoRegret_le_log`
holds jointly. -/
theorem exists_nontrivial_gros_rucb_witness :
    let L : ℕ := 2
    let T : ℕ := 1000
    let m₀ : ℕ := Nat.ceil (8 * Real.log ((T : ℝ) ^ 4))
    let t₀ : ℕ := 2 * m₀
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let Ω : Type := ℕ → Fin 2 → ℕ
    let P : Measure Ω :=
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
    let μ : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → ℝ := ![1, 1]
    let iStar : Fin 2 := 1
    let X : Fin 2 → ℕ → Ω → ℝ :=
      fun i m ω ↦ μ i + (if ω m i = 1 then (1 : ℝ) else (-1 : ℝ))
    let A : ℕ → Ω → Fin 2 := grosRucbWitnessPolicy t₀ X v
    IsProbabilityMeasure P ∧
      (∀ i, μ i ≤ μ iStar) ∧
      (∀ i, 0 < v i) ∧
      0 < armGap (μ iStar) μ 0 ∧
      (∀ i, iIndepFun (X i) P) ∧
      (∀ i m m', IdentDistrib (X i m) (X i m') P P) ∧
      (∀ i m, AEMeasurable (X i m) P) ∧
      (∀ i m, MemLp (X i m) 2 P) ∧
      (∀ i m, ∫ ω, X i m ω ∂P = μ i) ∧
      (∀ i m, ∫ ω, (X i m ω - μ i) ^ 2 ∂P ≤ v i) ∧
      (∀ t, Measurable (A t)) ∧
      L ≤ t₀ ∧ t₀ ≤ T ∧
      (∀ i ω, armPullCount A t₀ i ω = m₀) ∧
      (∀ t ω i, t₀ ≤ t → t < T → A t ω = i →
        rucbIndex
            (grosBanditMeanEstimator (armPullCount A t iStar ω) ((t : ℝ)⁻¹ ^ 4)
              (fun r : Fin (armPullCount A t iStar ω) ↦ X iStar r.1 ω))
            (v iStar) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t iStar ω) ≤
          rucbIndex
            (grosBanditMeanEstimator (armPullCount A t i ω) ((t : ℝ)⁻¹ ^ 4)
              (fun r : Fin (armPullCount A t i ω) ↦ X i r.1 ω))
            (v i) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t i ω)) ∧
      banditPseudoRegret (μ iStar) μ A T P ≤
        (8192 + 6) * Real.log (T : ℝ) + 6 := by
  let L : ℕ := 2
  let T : ℕ := 1000
  let m₀ : ℕ := Nat.ceil (8 * Real.log ((T : ℝ) ^ 4))
  let t₀ : ℕ := 2 * m₀
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P_row : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)
  let P : Measure (ℕ → Fin 2 → ℕ) := Measure.infinitePi fun _ : ℕ ↦ P_row
  let μ : Fin 2 → ℝ := ![0, 1]
  let v : Fin 2 → ℝ := ![1, 1]
  let iStar : Fin 2 := 1
  let X : Fin 2 → ℕ → (ℕ → Fin 2 → ℕ) → ℝ :=
    fun i m ω ↦ μ i + (if ω m i = 1 then (1 : ℝ) else (-1 : ℝ))
  let A : ℕ → (ℕ → Fin 2 → ℕ) → Fin 2 := grosRucbWitnessPolicy t₀ X v
  have hP : IsProbabilityMeasure P := inferInstance
  have hopt : ∀ i, μ i ≤ μ iStar := fun i ↦ by fin_cases i <;> norm_num [μ, iStar]
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hgap : 0 < armGap (μ iStar) μ 0 := by simp [μ, iStar]
  have hm₀_bounds : 1 ≤ m₀ ∧ m₀ ≤ 224 := by
    have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one] at hsum
      linarith [show (1 : ℝ) ^ 0 / ↑(Nat.factorial 0) + (1 : ℝ) ^ 1 / ↑(Nat.factorial 1) +
        (1 : ℝ) ^ 2 / ↑(Nat.factorial 2) + (1 : ℝ) ^ 3 / ↑(Nat.factorial 3) +
        (1 : ℝ) ^ 4 / ↑(Nat.factorial 4) = 65 / 24 by norm_num]
    have hexp7 : (1000 : ℝ) < Real.exp 7 := by
      have h1 : (1000 : ℝ) < (65 / 24 : ℝ) ^ 7 := by norm_num
      have h2 : (65 / 24 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) hexp1 7
      have h3 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog_lt : Real.log (T : ℝ) < 7 :=
      (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1000)).mpr hexp7
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by norm_num)
    have hpow_eq : Real.log ((T : ℝ) ^ 4) = 4 * Real.log (T : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hm1 : 1 ≤ m₀ := Nat.ceil_pos.mpr (by rw [hpow_eq]; positivity)
    have hle224 : 8 * Real.log ((T : ℝ) ^ 4) ≤ (224 : ℝ) := by rw [hpow_eq]; linarith
    have hm2 : m₀ ≤ 224 := Nat.ceil_le.mpr (by exact_mod_cast hle224)
    exact ⟨hm1, hm2⟩
  have ht₀_lo : L ≤ t₀ := by dsimp only [L, t₀]; omega
  have ht₀_hi : t₀ ≤ T := by dsimp only [t₀, T]; omega
  have hrow_law : ∀ m : ℕ, HasLaw (fun ω : ℕ → Fin 2 → ℕ ↦ ω m) P_row P := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval _ m⟩
  have hcoord_law : ∀ (m : ℕ) (i : Fin 2),
      HasLaw (fun ω : ℕ → Fin 2 → ℕ ↦ ω m i) Ber((1 : ℕ), 0, p) P := fun m i ↦
    ⟨((measurable_pi_apply i).comp (measurable_pi_apply m)).aemeasurable, by
      change P.map ((fun r : Fin 2 → ℕ ↦ r i) ∘ fun ω : ℕ → Fin 2 → ℕ ↦ ω m) = _
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply m),
        (hrow_law m).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) i).map_eq]⟩
  have hindep_row : iIndepFun (fun (m : ℕ) (ω : ℕ → Fin 2 → ℕ) ↦ ω m) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_row) (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hX_indep : ∀ i : Fin 2, iIndepFun (X i) P := fun i ↦
    hindep_row.comp (fun _ row ↦ μ i + (if row i = 1 then (1 : ℝ) else (-1 : ℝ)))
      (fun _ ↦ Measurable.of_discrete)
  have hX_ident : ∀ (i : Fin 2) (m m' : ℕ), IdentDistrib (X i m) (X i m') P P := fun i m m' ↦
    ((hrow_law m).identDistrib (hrow_law m')).comp
      (Measurable.of_discrete : Measurable fun row : Fin 2 → ℕ ↦
        μ i + (if row i = 1 then (1 : ℝ) else (-1 : ℝ)))
  have hX_meas_fun : ∀ (i : Fin 2) (m : ℕ), Measurable (X i m) := fun i m ↦
    (Measurable.of_discrete : Measurable fun b : ℕ ↦ μ i + if b = 1 then (1 : ℝ) else -1).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply m))
  have hX_meas : ∀ (i : Fin 2) (m : ℕ), AEMeasurable (X i m) P := fun i m ↦
    (hX_meas_fun i m).aemeasurable
  have hX_lp : ∀ (i : Fin 2) (m : ℕ), MemLp (X i m) 2 P := fun i m ↦ by
    refine MemLp.of_bound (hX_meas_fun i m).aestronglyMeasurable (|μ i| + 1) ?_
    refine ae_of_all P fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |if ω m i = 1 then (1 : ℝ) else (-1 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    exact (abs_add_le _ _).trans (add_le_add le_rfl h1)
  have hint_g : ∀ (g : ℕ → ℝ) (m : ℕ) (i : Fin 2),
      ∫ ω, g (ω m i) ∂P = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g 0 := fun g m i ↦ by
    have hmeas_eval : Measurable (fun ω : ℕ → Fin 2 → ℕ ↦ ω m i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply m)
    have hlaw_int : ∫ ω, g (ω m i) ∂P = ∫ b, g b ∂Ber((1 : ℕ), 0, p) := by
      rw [← (hcoord_law m i).map_eq,
        integral_map hmeas_eval.aemeasurable
          (Measurable.of_discrete : Measurable g).aestronglyMeasurable]
    rw [hlaw_int, integral_bernoulliMeasure]
    simp only [smul_eq_mul, p]; ring
  have hX_mean : ∀ (i : Fin 2) (m : ℕ), ∫ ω, X i m ω ∂P = μ i := fun i m ↦ by
    let g : ℕ → ℝ := fun b ↦ μ i + if b = 1 then (1 : ℝ) else (-1 : ℝ)
    change ∫ ω, g (ω m i) ∂P = μ i
    rw [hint_g g m i]
    simp [g]; ring
  have hX_var : ∀ (i : Fin 2) (m : ℕ), ∫ ω, (X i m ω - μ i) ^ 2 ∂P ≤ v i := fun i m ↦ by
    let g : ℕ → ℝ := fun b ↦ ((if b = 1 then (1 : ℝ) else (-1 : ℝ))) ^ 2
    have heq : (fun ω ↦ (X i m ω - μ i) ^ 2) = fun ω ↦ g (ω m i) := by
      ext ω; dsimp only [X, g]; ring
    rw [heq, hint_g g m i]
    have hval : (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g 0 = 1 := by simp [g]; norm_num
    rw [hval]
    fin_cases i <;> norm_num [v]
  have hA_factors : ∀ t : ℕ, ∃ g : (Fin t → Fin 2 → ℕ) → Fin 2,
      ∀ ω : ℕ → Fin 2 → ℕ, A t ω = g (fun r : Fin t ↦ ω r.1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      choose g_sub hg_sub using fun (s : Fin t) ↦ ih s.1 s.2
      let proj : (ℕ → Fin 2 → ℕ) → (Fin t → Fin 2 → ℕ) := fun ω r ↦ ω r.1
      let A_sub : (Fin t → Fin 2 → ℕ) → Fin t → Fin 2 := fun y s ↦
        g_sub s (fun r : Fin s.1 ↦ y ⟨r.1, lt_trans r.2 s.2⟩)
      have hA_sub_eq : ∀ (ω : ℕ → Fin 2 → ℕ) (s : Fin t), A s.1 ω = A_sub (proj ω) s :=
        fun ω s ↦ hg_sub s ω
      by_cases ht : t < t₀
      · refine ⟨fun _ ↦ if t % 2 = 0 then 0 else 1, fun ω ↦ ?_⟩
        change grosRucbWitnessPolicy t₀ X v t ω = _
        rw [grosRucbWitnessPolicy]
        simp [ht]
      · let s_fun : Fin 2 → (Fin t → Fin 2 → ℕ) → ℕ := fun i y ↦
          ∑ s : Fin t, if A_sub y s = i then 1 else 0
        have hs_eq : ∀ i ω, s_fun i (proj ω) =
            ∑ s : Fin t, if A s.1 ω = i then 1 else 0 := fun i ω ↦ by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hA_sub_eq ω s]
        have hs_le : ∀ i y, s_fun i y ≤ t := fun i y ↦ by
          calc
            s_fun i y ≤ ∑ _s : Fin t, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
            _ = t := by simp
        let idx_fun : Fin 2 → (Fin t → Fin 2 → ℕ) → ℝ := fun i y ↦
          let si := s_fun i y
          rucbIndex
            (grosBanditMeanEstimator si ((t : ℝ)⁻¹ ^ 4)
              (fun r : Fin si ↦
                μ i + (if y ⟨r.1, lt_of_lt_of_le r.2 (hs_le i y)⟩ i = 1 then (1 : ℝ) else -1)))
            (v i) 512 1 ((t : ℝ)⁻¹ ^ 4) si
        refine ⟨fun y ↦ if idx_fun 0 y ≤ idx_fun 1 y then 1 else 0, fun ω ↦ ?_⟩
        change grosRucbWitnessPolicy t₀ X v t ω = _
        rw [grosRucbWitnessPolicy]
        simp only [ht, ↓reduceDIte]
        have h0_eq : (∑ s : Fin t, if grosRucbWitnessPolicy t₀ X v s.1 ω = 0 then 1 else 0) =
            s_fun 0 (proj ω) := (hs_eq 0 ω).symm
        have h1_eq : (∑ s : Fin t, if grosRucbWitnessPolicy t₀ X v s.1 ω = 1 then 1 else 0) =
            s_fun 1 (proj ω) := (hs_eq 1 ω).symm
        have hest_congr : ∀ i,
            grosBanditMeanEstimator
                (∑ s : Fin t, if grosRucbWitnessPolicy t₀ X v s.1 ω = i then 1 else 0)
                ((t : ℝ)⁻¹ ^ 4)
                (fun r ↦ X i r.1 ω) =
              grosBanditMeanEstimator (s_fun i (proj ω)) ((t : ℝ)⁻¹ ^ 4)
                (fun r : Fin (s_fun i (proj ω)) ↦
                  μ i + (if proj ω ⟨r.1, lt_of_lt_of_le r.2 (hs_le i (proj ω))⟩ i = 1 then
                    (1 : ℝ) else -1)) := fun i ↦ by
          have hs_i : (∑ s : Fin t, if grosRucbWitnessPolicy t₀ X v s.1 ω = i then 1 else 0) =
              s_fun i (proj ω) := (hs_eq i ω).symm
          rw [hs_i]
        dsimp only [idx_fun]
        rw [hest_congr 0, hest_congr 1, h0_eq, h1_eq]
  have hA : ∀ t, Measurable (A t) := fun t ↦ by
    obtain ⟨g, hg⟩ := hA_factors t
    have heq : A t = g ∘ fun ω : ℕ → Fin 2 → ℕ ↦ fun r : Fin t ↦ ω r.1 := funext hg
    rw [heq]
    exact (Measurable.of_discrete : Measurable g).comp
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
  have hpull_t₀ : ∀ (i : Fin 2) (ω : ℕ → Fin 2 → ℕ), armPullCount A t₀ i ω = m₀ := fun i ω ↦ by
    rw [armPullCount_apply]
    have hsplit : ∀ k : ℕ, 2 * k ≤ t₀ →
        (∑ s ∈ Finset.range (2 * k), if A s ω = i then 1 else 0) = k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : 2 * k ≤ t₀ := by omega
        have h2k_lt : 2 * k < t₀ := by omega
        have h2k1_lt : 2 * k + 1 < t₀ := by omega
        have hA2k : A (2 * k) ω = 0 := by
          change grosRucbWitnessPolicy t₀ X v (2 * k) ω = 0
          rw [grosRucbWitnessPolicy]; simp [h2k_lt]
        have hA2k1 : A (2 * k + 1) ω = 1 := by
          change grosRucbWitnessPolicy t₀ X v (2 * k + 1) ω = 1
          rw [grosRucbWitnessPolicy]; simp [h2k1_lt, Nat.add_mod]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih hk', hA2k, hA2k1]
        fin_cases i <;> simp
    exact hsplit m₀ le_rfl
  have hSelect : ∀ (t : ℕ) (ω : ℕ → Fin 2 → ℕ) (i : Fin 2), t₀ ≤ t → t < T → A t ω = i →
      rucbIndex
          (grosBanditMeanEstimator (armPullCount A t iStar ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t iStar ω) ↦ X iStar r.1 ω))
          (v iStar) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t iStar ω) ≤
        rucbIndex
          (grosBanditMeanEstimator (armPullCount A t i ω) ((t : ℝ)⁻¹ ^ 4)
            (fun r : Fin (armPullCount A t i ω) ↦ X i r.1 ω))
          (v i) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t i ω) := by
    intro t ω i htt₀ _ hAt
    have hnot : ¬ t < t₀ := by omega
    have hAt' : grosRucbWitnessPolicy t₀ X v t ω = i := hAt
    rw [grosRucbWitnessPolicy] at hAt'
    simp only [hnot, ↓reduceDIte] at hAt'
    rw [← armPullCount_eq_fin_sum A t 0 ω, ← armPullCount_eq_fin_sum A t 1 ω] at hAt'
    have hi01 : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi01 with rfl | rfl
    · have hlt :
          rucbIndex
              (grosBanditMeanEstimator (armPullCount A t 1 ω) ((t : ℝ)⁻¹ ^ 4)
                (fun r : Fin (armPullCount A t 1 ω) ↦ X 1 r.1 ω))
              (v 1) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t 1 ω) <
            rucbIndex
              (grosBanditMeanEstimator (armPullCount A t 0 ω) ((t : ℝ)⁻¹ ^ 4)
                (fun r : Fin (armPullCount A t 0 ω) ↦ X 0 r.1 ω))
              (v 0) 512 1 ((t : ℝ)⁻¹ ^ 4) (armPullCount A t 0 ω) := by
        by_contra hle; push Not at hle
        simp only [hle, ↓reduceIte] at hAt'
        exact absurd hAt' (by decide)
      exact hlt.le
    · exact le_rfl
  have hreg := gros_rucb_pseudoRegret_of_warmup_ceil_le_log P (by decide : 2 ≤ L) hopt hv X
    hX_indep hX_ident hX_meas hX_lp hX_mean hX_var A hA t₀ ht₀_lo ht₀_hi hpull_t₀ hSelect
  have hreg_bound : banditPseudoRegret (μ iStar) μ A T P ≤ (8192 + 6) * Real.log (T : ℝ) + 6 := by
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < armGap (μ iStar) μ i) = {0} := by
      ext i
      fin_cases i <;> simp [μ, iStar]
    rw [hfilt, Finset.sum_singleton] at hreg
    have hgap0 : armGap (μ iStar) μ 0 = 1 := by simp [μ, iStar]
    have hv0 : v 0 = 1 := by simp [v]
    rw [hgap0, hv0] at hreg
    norm_num [T] at hreg ⊢
    have hlog_nn : 0 ≤ Real.log (1000 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  exact ⟨hP, hopt, hv, hgap, hX_indep, hX_ident, hX_meas, hX_lp, hX_mean, hX_var, hA,
    ht₀_lo, ht₀_hi, hpull_t₀, hSelect, hreg_bound⟩

end RobustUCBRegret

/-! ### Counterexamples to Section 4.2 Lines 364–370 -/

section BanditRegretCounterexamples

/-- **Counterexample to the displayed constant `32` in Section 4.2 (line 369)**:
for any `v > 0`, `Δ > 0`, `t ≥ 2`, and `s > 0`, the confidence separation condition
`2 * Real.sqrt (v * (16 * Real.log ((t : ℝ) ^ 2) / s)) ≤ Δ` (under `c = 16` and `δ_t = t⁻²`) is
equivalent to `128 * v * Real.log (t : ℝ) / Δ ^ 2 ≤ s`, which is strictly stronger by a factor
of `4` than `32 * v * Real.log (t : ℝ) / Δ ^ 2 ≤ s`. -/
theorem not_rucb_regret_const_32_from_c16 {v Δ s : ℝ} {t : ℕ}
    (hv : 0 < v) (hΔ : 0 < Δ) (hs : 0 < s) (ht : 2 ≤ t) :
    (2 * Real.sqrt (v * (16 * Real.log ((t : ℝ) ^ 2) / s)) ≤ Δ ↔
      128 * v * Real.log (t : ℝ) / Δ ^ 2 ≤ s) ∧
      32 * v * Real.log (t : ℝ) / Δ ^ 2 < 128 * v * Real.log (t : ℝ) / Δ ^ 2 := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
  have hlog_sq : Real.log ((t : ℝ) ^ 2) = 2 * Real.log (t : ℝ) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hrad_nonneg : 0 ≤ v * (16 * Real.log ((t : ℝ) ^ 2) / s) := by
    rw [hlog_sq]; positivity
  refine ⟨?_, ?_⟩
  · constructor
    · intro hle
      have hsqrt_le : Real.sqrt (v * (16 * Real.log ((t : ℝ) ^ 2) / s)) ≤ Δ / 2 := by linarith
      have hsq : v * (16 * Real.log ((t : ℝ) ^ 2) / s) ≤ (Δ / 2) ^ 2 := by
        calc
          v * (16 * Real.log ((t : ℝ) ^ 2) / s)
              = Real.sqrt (v * (16 * Real.log ((t : ℝ) ^ 2) / s)) ^ 2 :=
                (Real.sq_sqrt hrad_nonneg).symm
          _ ≤ (Δ / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [hlog_sq] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hΔ)]
      have hmul_s : 128 * v * Real.log (t : ℝ) ≤ Δ ^ 2 * s := by
        have h1 : (v * (16 * (2 * Real.log (t : ℝ)) / s)) * (4 * s) ≤ (Δ / 2) ^ 2 * (4 * s) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        have h2 : (v * (16 * (2 * Real.log (t : ℝ)) / s)) * (4 * s) =
            128 * v * Real.log (t : ℝ) := by
          field_simp [hs.ne']; ring
        have h3 : (Δ / 2) ^ 2 * (4 * s) = Δ ^ 2 * s := by ring
        linarith
      linarith
    · intro hs_ge
      rw [div_le_iff₀ (sq_pos_of_pos hΔ)] at hs_ge
      have hsq : v * (16 * Real.log ((t : ℝ) ^ 2) / s) ≤ (Δ / 2) ^ 2 := by
        have hdiv : v * (16 * (2 * Real.log (t : ℝ)) / s) =
            (v * 16 * (2 * Real.log (t : ℝ))) / s := by ring
        rw [hlog_sq, hdiv, div_le_iff₀ hs]
        have h1 : v * (16 * (2 * Real.log (t : ℝ))) ≤ (Δ / 2) ^ 2 * s := by linarith
        linarith
      have hsqrt_le : Real.sqrt (v * (16 * Real.log ((t : ℝ) ^ 2) / s)) ≤ Δ / 2 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      linarith
  · exact div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hΔ)

/-- **Counterexample to the fixed-`t₀` warm-up remark in Section 4.2 (lines 364–366)**:
for any initial warm-up round `t₀ ≥ 2` and any fixed pull count `N₀ ≥ 1`, there exists a later
round `t > t₀` at which `(N₀ : ℝ) < Nat.ceil (8 * Real.log ((t : ℝ) ^ 2))`, refuting the claim
that verifying `N_{t₀, i} / ⌈8 log(t₀²)⌉ ≥ 1` at `t₀` guarantees `N_{t, i} ≥ ⌈8 log(t²)⌉` for
all `t > t₀`. -/
theorem not_warmup_t0_sufficient_for_all_t {t₀ N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ t : ℕ, t₀ < t ∧ (N₀ : ℝ) < (Nat.ceil (8 * Real.log ((t : ℝ) ^ 2)) : ℝ) := by
  let t : ℕ := max (t₀ + 1) (Nat.ceil (Real.exp (N₀ : ℝ)))
  refine ⟨t, ?_, ?_⟩
  · have h1 : t₀ + 1 ≤ t := le_max_left _ _
    omega
  · have ht_ge_exp : Real.exp (N₀ : ℝ) ≤ (t : ℝ) :=
      (Nat.le_ceil (Real.exp (N₀ : ℝ))).trans (by exact_mod_cast le_max_right (t₀ + 1) _)
    have ht_pos : (0 : ℝ) < (t : ℝ) := (Real.exp_pos _).trans_le ht_ge_exp
    have hlog_ge : (N₀ : ℝ) ≤ Real.log (t : ℝ) :=
      (Real.le_log_iff_exp_le ht_pos).mpr ht_ge_exp
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
    have hlog_sq : 8 * Real.log ((t : ℝ) ^ 2) = 16 * Real.log (t : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]; ring
    have hceil_ge : 8 * Real.log ((t : ℝ) ^ 2) ≤ (Nat.ceil (8 * Real.log ((t : ℝ) ^ 2)) : ℝ) :=
      Nat.le_ceil _
    linarith

end BanditRegretCounterexamples

end Papers.arxiv_2402_15442
