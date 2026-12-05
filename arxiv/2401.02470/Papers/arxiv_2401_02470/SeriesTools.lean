module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2401_02470.Sequences

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Alternating Series Endpoint Limits and Basic Generating Functions

This module establishes the real analytic power-series and endpoint-convergence machinery used
across the formalization of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals
involving odd harmonic numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* the Leibniz alternating series test with explicit tail bounds
  (`tendsto_sum_alternating_of_antitone`) and the Abel endpoint limit theorem for alternating power
  series (`tendsto_sum_alternating_mul_pow_one`);
* anti-monotonicity and asymptotic decay of the normalized central binomial-harmonic sequences
  $\frac{\binom{2n}{n}}{4^n} O_n$ and $\frac{\binom{2n}{n}}{4^n} H_n$;
* uniqueness of real power-series coefficients (`eq_of_hasSum_pow`) and Cauchy products of `HasSum`
  power series (`hasSum_pow_cauchy_product`);
* foundational generating series for central binomial coefficients (`hasSum_centralBinom_mul_pow`,
  including conditional convergence to $1/\sqrt{2}$ at $x = -1/4$), Catalan numbers
  (`hasSum_catalan_mul_pow_succ`), harmonic numbers (`hasSum_harmonic_mul_pow`,
  `hasSum_four_pow_mul_harmonic_mul_pow`), and shifted binomial coefficients
  (`hasSum_choose_add_mul_pow`).

## Main declarations

* `Papers.arxiv_2401_02470.tendsto_sum_alternating_of_antitone`,
  `Papers.arxiv_2401_02470.tendsto_sum_alternating_mul_pow_one`
* `Papers.arxiv_2401_02470.antitoneOn_centralBinomHalf_mul_oddHarmonic`,
  `Papers.arxiv_2401_02470.tendsto_centralBinomHalf_mul_oddHarmonic_atTop`,
  `Papers.arxiv_2401_02470.antitoneOn_centralBinomHalf_mul_harmonic`,
  `Papers.arxiv_2401_02470.tendsto_centralBinomHalf_mul_harmonic_atTop`
* `Papers.arxiv_2401_02470.eq_of_hasSum_pow`,
  `Papers.arxiv_2401_02470.hasSum_pow_cauchy_product`
* `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_pow`,
  `Papers.arxiv_2401_02470.tendsto_sum_centralBinom_neg_one_fourth`,
  `Papers.arxiv_2401_02470.hasSum_catalan_mul_pow_succ`,
  `Papers.arxiv_2401_02470.hasSum_harmonic_mul_pow`,
  `Papers.arxiv_2401_02470.hasSum_four_pow_mul_harmonic_mul_pow`,
  `Papers.arxiv_2401_02470.hasSum_choose_add_mul_pow`

## Source correspondence

* Section 2 of `arXiv:2401.02470v1`: central binomial series (L217), Catalan series (L243),
  harmonic series $-\ln(1 - 4x)/(1 - 4x) = \sum_{n=0}^\infty 4^n H_n x^n$ (L246), and Cauchy
  product coefficient extraction (`L248`, `L272`, `L286`, `L308`, `L351`, `L383`).

## Formalization Notes

None in these foundational identities; note that the endpoint convergence of
$\sum_{n=0}^\infty \binom{2n}{n} x^n$ at $x = 1/4$ claimed in the proof of Theorem 1 (`L217`)
diverges, while at $x = -1/4$ the series converges conditionally to $1/\sqrt{2}$
(`tendsto_sum_centralBinom_neg_one_fourth`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology

/-! ### Leibniz Alternating Series Test and Abel Endpoint Limit -/

private lemma alternating_partialSum_sub_le {c : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hanti : ∀ k, m ≤ k → c (k + 1) ≤ c k) (hnn : ∀ k, m ≤ k → 0 ≤ c k) :
    |∑ k ∈ Ico m n, (-1 : ℝ) ^ k * c k| ≤ c m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    rcases d with _ | _ | d
    · simp [hnn m le_rfl]
    · simp only [Nat.Ico_succ_singleton, sum_singleton, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      rw [abs_of_nonneg (hnn m le_rfl)]
    · have hpair :
          ∑ k ∈ Ico m (m + (d + 2)), (-1 : ℝ) ^ k * c k =
            (-1 : ℝ) ^ m * (c m - c (m + 1)) +
              ∑ k ∈ Ico (m + 2) (m + 2 + d), (-1 : ℝ) ^ k * c k := by
        rw [show m + (d + 2) = m + 1 + (d + 1) by omega]
        have h1 : Ico m (m + 1 + (d + 1)) = insert m (Ico (m + 1) (m + 1 + (d + 1))) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have h2 : Ico (m + 1) (m + 1 + (d + 1)) =
            insert (m + 1) (Ico (m + 2) (m + 2 + d)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [h1, sum_insert (by simp), h2, sum_insert (by simp), pow_succ (-1 : ℝ)]
        ring
      have hsub : |∑ k ∈ Ico (m + 2) (m + 2 + d), (-1 : ℝ) ^ k * c k| ≤ c (m + 2) :=
        ih d (by omega) (fun k hk ↦ hanti k (by omega)) (fun k hk ↦ hnn k (by omega))
      have hpair_abs : |(-1 : ℝ) ^ m * (c m - c (m + 1))| = c m - c (m + 1) := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (sub_nonneg.mpr (hanti m le_rfl))]
      have h12 : c (m + 2) ≤ c (m + 1) := hanti (m + 1) (by omega)
      have htri := abs_add_le ((-1 : ℝ) ^ m * (c m - c (m + 1)))
        (∑ k ∈ Ico (m + 2) (m + 2 + d), (-1 : ℝ) ^ k * c k)
      rw [hpair]
      linarith

/-- **Leibniz alternating series test** with explicit tail bound: if `b n` is eventually antitone,
nonnegative, and tends to `0`, then `∑_{k < N} (-1)^k b k` converges to a limit `L` with
`|∑_{k < N} (-1)^k b k - L| ≤ b N` for all `N ≥ N₀`. -/
theorem tendsto_sum_alternating_of_antitone {b : ℕ → ℝ} {N₀ : ℕ}
    (hanti : ∀ k, N₀ ≤ k → b (k + 1) ≤ b k) (hnn : ∀ k, N₀ ≤ k → 0 ≤ b k)
    (htend : Tendsto b atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k * b k) atTop (𝓝 L) ∧
      ∀ N, N₀ ≤ N → |∑ k ∈ range N, (-1 : ℝ) ^ k * b k - L| ≤ b N := by
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k * b k
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨max N₀ M, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hdiff : S n - S m = ∑ k ∈ Ico m n, (-1 : ℝ) ^ k * b k := by
        dsimp [S]
        rw [← sum_range_add_sum_Ico _ hmn]; ring
      rw [Real.dist_eq, abs_sub_comm, hdiff]
      calc |∑ k ∈ Ico m n, (-1 : ℝ) ^ k * b k|
          ≤ b m := alternating_partialSum_sub_le hmn
            (fun k hk ↦ hanti k (le_trans (le_max_left _ _) (hm.trans hk)))
            (fun k hk ↦ hnn k (le_trans (le_max_left _ _) (hm.trans hk)))
        _ = dist (b m) 0 := by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (hnn m (le_trans (le_max_left _ _) hm))]
        _ < ε := hM m (le_trans (le_max_right _ _) hm)
    · have hdiff : S m - S n = ∑ k ∈ Ico n m, (-1 : ℝ) ^ k * b k := by
        dsimp [S]
        rw [← sum_range_add_sum_Ico _ hnm]; ring
      rw [Real.dist_eq, hdiff]
      calc |∑ k ∈ Ico n m, (-1 : ℝ) ^ k * b k|
          ≤ b n := alternating_partialSum_sub_le hnm
            (fun k hk ↦ hanti k (le_trans (le_max_left _ _) (hn.trans hk)))
            (fun k hk ↦ hnn k (le_trans (le_max_left _ _) (hn.trans hk)))
        _ = dist (b n) 0 := by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (hnn n (le_trans (le_max_left _ _) hn))]
        _ < ε := hM n (le_trans (le_max_right _ _) hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun N hN ↦ ?_⟩
  have hlim : Tendsto (fun M : ℕ ↦ |S N - S M|) atTop (𝓝 |S N - L|) :=
    (tendsto_const_nhds.sub hL).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  have hdiff : S M - S N = ∑ k ∈ Ico N M, (-1 : ℝ) ^ k * b k := by
    dsimp [S]; rw [← sum_range_add_sum_Ico _ hNM]; ring
  rw [abs_sub_comm, hdiff]
  exact alternating_partialSum_sub_le hNM
    (fun k hk ↦ hanti k (hN.trans hk)) (fun k hk ↦ hnn k (hN.trans hk))

/-- **Abel endpoint limit theorem** for alternating series: if `b k` is eventually antitone,
nonnegative, and tends to `0`, and `∑' k, (-1)^k b k r^k = g r` on `[0, 1)` with `g r → L` as
`r → 1⁻`, then the partial sums `∑_{k < N} (-1)^k b k` converge to `L`. -/
theorem tendsto_sum_alternating_mul_pow_one {b : ℕ → ℝ} {g : ℝ → ℝ} {L : ℝ} {N₀ : ℕ}
    (hanti : ∀ k, N₀ ≤ k → b (k + 1) ≤ b k) (hnn : ∀ k, N₀ ≤ k → 0 ≤ b k)
    (htend : Tendsto b atTop (𝓝 0))
    (hg : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * b k * r ^ k) (g r))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k * b k) atTop (𝓝 L) := by
  obtain ⟨L₀, hL₀, _⟩ := tendsto_sum_alternating_of_antitone hanti hnn htend
  suffices hEq : L₀ = L by rwa [hEq] at hL₀
  by_contra hne
  have hpos : 0 < |L₀ - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε : ℝ := |L₀ - L|
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) hε4
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hL₀) (ε / 4) hε4
  set N := max N₀ (max N₁ N₂)
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN₁' : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₂' : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbN : b N < ε / 4 := by
    have h := hN₁ N hN₁'
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn N hN₀)] at h
  have hSN : |∑ k ∈ range N, (-1 : ℝ) ^ k * b k - L₀| < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ N hN₂'
  let P : ℝ → ℝ := fun r ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k * b k * r ^ k
  have hPcont : ContinuousAt P 1 := by
    dsimp [P]; fun_prop
  have hPtend : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
    hPcont.tendsto.mono_left nhdsWithin_le_nhds
  have hEv1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |P r - P 1| < ε / 4 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hPtend) (ε / 4) hε4
  have hEv2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |g r - L| < ε / 4 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hg_lim) (ε / 4) hε4
  have hEv3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ico (0 : ℝ) 1 :=
    Ico_mem_nhdsLT zero_lt_one
  obtain ⟨r, ⟨hPr, hgr⟩, hr⟩ := ((hEv1.and hEv2).and hEv3).exists
  have htail : |P r - g r| ≤ b N := by
    have hsum := hg r hr
    have h_eq := hsum.tendsto_sum_nat
    have h_lim : Tendsto (fun M : ℕ ↦ |P r - ∑ k ∈ range M, (-1 : ℝ) ^ k * b k * r ^ k|)
        atTop (𝓝 |P r - g r|) := (tendsto_const_nhds.sub h_eq).abs
    refine le_of_tendsto h_lim ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hdiff :
        (∑ k ∈ range M, (-1 : ℝ) ^ k * b k * r ^ k) - P r =
          ∑ k ∈ Ico N M, (-1 : ℝ) ^ k * (b k * r ^ k) := by
      dsimp [P]
      rw [← sum_range_add_sum_Ico _ hNM]
      simp [mul_assoc]
    rw [abs_sub_comm, hdiff]
    have hle_alt : |∑ k ∈ Ico N M, (-1 : ℝ) ^ k * (b k * r ^ k)| ≤ b N * r ^ N := by
      refine alternating_partialSum_sub_le hNM (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · have hk0 : N₀ ≤ k := hN₀.trans hk
        have hbn : 0 ≤ b k * r ^ k := mul_nonneg (hnn k hk0) (pow_nonneg hr.1 k)
        calc b (k + 1) * r ^ (k + 1)
            ≤ b k * r ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (hanti k hk0) (pow_nonneg hr.1 _)
          _ = b k * r ^ k * r := by rw [pow_succ]; ring
          _ ≤ b k * r ^ k * 1 := mul_le_mul_of_nonneg_left hr.2.le hbn
          _ = b k * r ^ k := by ring
      · exact mul_nonneg (hnn k (hN₀.trans hk)) (pow_nonneg hr.1 _)
    calc |∑ k ∈ Ico N M, (-1 : ℝ) ^ k * (b k * r ^ k)|
        ≤ b N * r ^ N := hle_alt
      _ ≤ b N * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1 hr.2.le) (hnn N hN₀)
      _ = b N := mul_one _
  have hP1 : P 1 = ∑ k ∈ range N, (-1 : ℝ) ^ k * b k := by
    simp [P]
  have h1 : |L₀ - P 1| < ε / 4 := by rwa [abs_sub_comm, ← hP1] at hSN
  have h2 : |P 1 - P r| < ε / 4 := by rwa [abs_sub_comm] at hPr
  have htri : |L₀ - L| ≤ |L₀ - P 1| + |P 1 - P r| + |P r - g r| + |g r - L| := by
    have t1 := abs_add_le (L₀ - P 1) (P 1 - P r)
    have t2 := abs_add_le (L₀ - P r) (P r - g r)
    have t3 := abs_add_le (L₀ - g r) (g r - L)
    ring_nf at t1 t2 t3 ⊢; linarith
  linarith

/-! ### Monotonicity and Decay of Normalized Central Binomial-Harmonic Terms -/

/-- For $n \ge 1$, the sequence $n \mapsto \frac{\binom{2n}{n}}{4^n} O_n$ is non-increasing. -/
theorem antitoneOn_centralBinomHalf_mul_oddHarmonic :
    ∀ n : ℕ, 1 ≤ n →
      Real.centralBinomHalf (n + 1) * Harmonic.oddHarmonic (n + 1) 1 ≤
        Real.centralBinomHalf n * Harmonic.oddHarmonic n 1 := by
  intro n hn
  have hOn : 1 ≤ Harmonic.oddHarmonic n 1 := by
    calc (1 : ℝ) = Harmonic.oddHarmonic 1 1 := (Harmonic.oddHarmonic_one_left 1).symm
      _ ≤ Harmonic.oddHarmonic n 1 := Harmonic.oddHarmonic_mono_left hn 1
  rw [Real.centralBinomHalf_succ, oddHarmonic_one_succ]
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hc : 0 ≤ Real.centralBinomHalf n := (Real.centralBinomHalf_pos n).le
  have hdiff :
      Real.centralBinomHalf n * Harmonic.oddHarmonic n 1 -
        (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) * Real.centralBinomHalf n *
          (Harmonic.oddHarmonic n 1 + 1 / (2 * (n : ℝ) + 1)) =
        Real.centralBinomHalf n * (Harmonic.oddHarmonic n 1 - 1) / (2 * (n : ℝ) + 2) := by
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2n1, hden.ne']
    ring
  have hpos_diff :
      0 ≤ Real.centralBinomHalf n * (Harmonic.oddHarmonic n 1 - 1) / (2 * (n : ℝ) + 2) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr hOn)) hden.le
  linarith

/-- Decay $\lim_{n \to \infty} \frac{\binom{2n}{n}}{4^n} O_n = 0$. -/
theorem tendsto_centralBinomHalf_mul_oddHarmonic_atTop :
    Tendsto (fun n : ℕ ↦ Real.centralBinomHalf n * Harmonic.oddHarmonic n 1) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hcomp :
      Tendsto (fun n : ℕ ↦
        (1 + Real.log (2 * (n : ℝ) + 1) / 2) / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2n1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h2n1)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / Real.sqrt (2 * (n : ℝ) + 1))
        atTop (𝓝 0) := by
      have h2' := hlog.comp h2n1
      simpa [Function.comp_def, Real.sqrt_eq_rpow] using h2'
    simpa [add_div, div_div, mul_comm (2 : ℝ)] using h1.add (h2.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.centralBinomHalf_pos n).le
      (Harmonic.oddHarmonic_nonneg n 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : Real.centralBinomHalf n ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) :=
    Real.centralBinomHalf_le_inv_sqrt n
  have h2 : Harmonic.oddHarmonic n 1 ≤ 1 + Real.log (2 * (n : ℝ) + 1) / 2 := by
    have hle := Harmonic.oddHarmonic_one_le_one_add_half_log hn
    have hlog_le : Real.log (2 * (n : ℝ) - 1) ≤ Real.log (2 * (n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  calc Real.centralBinomHalf n * Harmonic.oddHarmonic n 1
      ≤ (1 / Real.sqrt (2 * (n : ℝ) + 1)) * (1 + Real.log (2 * (n : ℝ) + 1) / 2) :=
        mul_le_mul h1 h2 (Harmonic.oddHarmonic_nonneg n 1) (by positivity)
    _ = (1 + Real.log (2 * (n : ℝ) + 1) / 2) / Real.sqrt (2 * (n : ℝ) + 1) := by ring

/-- For $n \ge 3$, the sequence $n \mapsto \frac{\binom{2n}{n}}{4^n} H_n$ is non-increasing. -/
theorem antitoneOn_centralBinomHalf_mul_harmonic :
    ∀ n : ℕ, 3 ≤ n →
      Real.centralBinomHalf (n + 1) * (harmonic (n + 1) : ℝ) ≤
        Real.centralBinomHalf n * (harmonic n : ℝ) := by
  intro n hn
  have hH_cmp : (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | hn4
    · norm_num [harmonic_succ, harmonic_zero]
    · have hmono : (harmonic 4 : ℝ) ≤ (harmonic n : ℝ) := by
        rw [← Harmonic.genHarmonic_one, ← Harmonic.genHarmonic_one]
        exact Harmonic.genHarmonic_mono_left (by omega) 1
      have h4 : (harmonic 4 : ℝ) = 25 / 12 := by
        norm_num [harmonic_succ, harmonic_zero]
      have hbd : (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  rw [Real.centralBinomHalf_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  have hc : 0 ≤ Real.centralBinomHalf n := (Real.centralBinomHalf_pos n).le
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hdiff :
      Real.centralBinomHalf n * (harmonic n : ℝ) -
        (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) * Real.centralBinomHalf n *
          ((harmonic n : ℝ) + (((n + 1 : ℕ) : ℝ))⁻¹) =
        Real.centralBinomHalf n * ((harmonic n : ℝ) - (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) /
          (2 * ((n : ℝ) + 1)) := by
    push_cast
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    ring
  have hnn : 0 ≤ Real.centralBinomHalf n *
      ((harmonic n : ℝ) - (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr hH_cmp)) hden.le
  linarith

/-- Decay $\lim_{n \to \infty} \frac{\binom{2n}{n}}{4^n} H_n = 0$. -/
theorem tendsto_centralBinomHalf_mul_harmonic_atTop :
    Tendsto (fun n : ℕ ↦ Real.centralBinomHalf n * (harmonic n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hcomp :
      Tendsto (fun n : ℕ ↦
        (1 + Real.log (2 * (n : ℝ) + 1)) / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2n1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h2n1)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / Real.sqrt (2 * (n : ℝ) + 1))
        atTop (𝓝 0) := by
      have h2' := hlog.comp h2n1
      simpa [Function.comp_def, Real.sqrt_eq_rpow] using h2'
    simpa [add_div] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun n ↦
      mul_nonneg (Real.centralBinomHalf_pos n).le (harmonic_nonneg n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : Real.centralBinomHalf n ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) :=
    Real.centralBinomHalf_le_inv_sqrt n
  have h2 : (harmonic n : ℝ) ≤ 1 + Real.log (2 * (n : ℝ) + 1) := by
    rw [← Harmonic.genHarmonic_one]
    have hle := Harmonic.genHarmonic_one_le_one_add_log hn
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  calc Real.centralBinomHalf n * (harmonic n : ℝ)
      ≤ (1 / Real.sqrt (2 * (n : ℝ) + 1)) * (1 + Real.log (2 * (n : ℝ) + 1)) :=
        mul_le_mul h1 h2 (harmonic_nonneg n) (by positivity)
    _ = (1 + Real.log (2 * (n : ℝ) + 1)) / Real.sqrt (2 * (n : ℝ) + 1) := by ring

/-! ### Power Series Uniqueness and Cauchy Products -/

/-- Two real power series agreeing on a neighborhood `|x| < r` (`r > 0`) have identical
coefficients. -/
theorem eq_of_hasSum_pow {a b : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x : ℝ, |x| < r → HasSum (fun n ↦ a n * x ^ n) (f x))
    (hb : ∀ x : ℝ, |x| < r → HasSum (fun n ↦ b n * x ^ n) (f x)) (n : ℕ) : a n = b n := by
  let c : ℕ → ℝ := fun k ↦ a k - b k
  have hc : ∀ x : ℝ, |x| < r → HasSum (fun k ↦ c k * x ^ k) 0 := fun x hx ↦ by
    simpa [c, sub_mul, sub_self] using (ha x hx).sub (hb x hx)
  suffices hzero : ∀ k, c k = 0 from sub_eq_zero.mp (hzero n)
  intro k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    let s : ℝ := r / 2
    have hs : 0 < s := by positivity
    have hs_lt : |s| < r := by rw [abs_of_pos hs]; simp only [s]; linarith
    have hsum_s : Summable (fun j ↦ |c j * s ^ j|) := (hc s hs_lt).summable.abs
    have hsum_shift : Summable (fun j ↦ |c (j + m + 1)| * s ^ (j + m + 1)) := by
      have h1 := (summable_nat_add_iff (m + 1)).mpr hsum_s
      refine h1.congr fun j ↦ ?_
      rw [abs_mul, abs_of_pos (pow_pos hs _)]
      rw [show j + (m + 1) = j + m + 1 by omega]
    set M : ℝ := ∑' j : ℕ, |c (j + m + 1)| * s ^ (j + m + 1)
    have hM_nn : 0 ≤ M := tsum_nonneg fun j ↦ by positivity
    have hM_le : ∀ j : ℕ, |c (j + m + 1)| * s ^ (j + m + 1) ≤ M := fun j ↦
      hsum_shift.le_tsum j fun i _ ↦ by positivity
    set B : ℝ := 2 * M / s ^ (m + 1)
    have hB_nn : 0 ≤ B := by positivity
    have hbd : ∀ x : ℝ, 0 < x → x ≤ s / 2 → |c m| ≤ B * x := by
      intro x hx0 hxs
      have hx_lt : |x| < r := by rw [abs_of_pos hx0]; simp only [s] at hxs; linarith
      have hcx := hc x hx_lt
      have hsh : HasSum (fun j ↦ c (j + m) * x ^ (j + m)) 0 := by
        have h1 := (hasSum_nat_add_iff' m).mpr hcx
        have hzero_sum : ∑ i ∈ range m, c i * x ^ i = 0 :=
          sum_eq_zero fun i hi ↦ by rw [ih i (mem_range.mp hi), zero_mul]
        simpa [hzero_sum] using h1
      have hdiv : HasSum (fun j ↦ c (j + m) * x ^ j) 0 := by
        have hxpow : x ^ m ≠ 0 := pow_ne_zero m hx0.ne'
        have h1 := hsh.div_const (x ^ m)
        rw [zero_div] at h1
        refine h1.congr_fun fun j ↦ ?_
        rw [pow_add, ← mul_assoc, div_eq_mul_inv, mul_assoc _ (x ^ m), mul_inv_cancel₀ hxpow,
          mul_one]
      have hpeel : HasSum (fun j ↦ c (j + m + 1) * x ^ (j + 1)) (-c m) := by
        have h1 := (hasSum_nat_add_iff' 1).mpr hdiv
        simp only [sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at h1
        exact h1.congr_fun fun j ↦ by ring_nf
      have hmaj : HasSum (fun j : ℕ ↦ (M / s ^ (m + 1)) * (1 / 2 : ℝ) ^ j) B := by
        have hgeo := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [h2] at hgeo
        have hmul := hgeo.mul_left (M / s ^ (m + 1))
        rwa [show (M / s ^ (m + 1)) * 2 = B by simp only [B]; ring] at hmul
      have hmaj_x :
          HasSum (fun j : ℕ ↦ x * ((M / s ^ (m + 1)) * (1 / 2 : ℝ) ^ j)) (x * B) :=
        hmaj.mul_left x
      have hle_sum : |(-c m)| ≤ x * B := by
        have hpeel_abs : Summable (fun j : ℕ ↦ ‖c (j + m + 1) * x ^ (j + 1)‖) :=
          hpeel.summable.abs
        rw [← hpeel.tsum_eq]
        refine (norm_tsum_le_tsum_norm hpeel_abs).trans ?_
        rw [← hmaj_x.tsum_eq]
        refine hpeel_abs.tsum_le_tsum (fun j ↦ ?_) hmaj_x.summable
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
        have hj := hM_le j
        have hsj_pos : 0 < s ^ (j + m + 1) := pow_pos hs _
        have hc_le : |c (j + m + 1)| ≤ M / s ^ (j + m + 1) := (le_div_iff₀ hsj_pos).mpr hj
        have hpow_le : x ^ (j + 1) ≤ x * (s / 2) ^ j := by
          rw [pow_succ']
          gcongr
        calc |c (j + m + 1)| * x ^ (j + 1)
            ≤ (M / s ^ (j + m + 1)) * (x * (s / 2) ^ j) :=
              mul_le_mul hc_le hpow_le (by positivity) (by positivity)
          _ = x * ((M / s ^ (m + 1)) * (1 / 2 : ℝ) ^ j) := by
              rw [show (s / 2) ^ j = s ^ j * (1 / 2 : ℝ) ^ j by rw [div_eq_mul_inv, mul_pow,
                one_div],
                show j + m + 1 = (m + 1) + j by omega, pow_add]
              field_simp [hs.ne']
      rw [abs_neg] at hle_sum
      linarith [mul_nonneg hx0.le hB_nn]
    by_contra hcm
    have hcm_pos : 0 < |c m| := abs_pos.mpr hcm
    set x₀ : ℝ := min (s / 2) (|c m| / (2 * (B + 1)))
    have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
    have hx₀_le : x₀ ≤ s / 2 := min_le_left _ _
    have hx₀_le2 : x₀ ≤ |c m| / (2 * (B + 1)) := min_le_right _ _
    have hcontra := hbd x₀ hx₀_pos hx₀_le
    have hlt : B * x₀ < |c m| := by
      calc B * x₀ ≤ B * (|c m| / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hx₀_le2 hB_nn
        _ < |c m| := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    linarith

/-- Cauchy product of two `HasSum` real power series. -/
theorem hasSum_pow_cauchy_product {a b : ℕ → ℝ} {x A B : ℝ}
    (ha : HasSum (fun n ↦ a n * x ^ n) A) (hb : HasSum (fun n ↦ b n * x ^ n) B) :
    HasSum (fun n ↦ (∑ j ∈ range (n + 1), a j * b (n - j)) * x ^ n) (A * B) := by
  have ha_abs : Summable (fun n ↦ ‖a n * x ^ n‖) := ha.summable.abs
  have hb_abs : Summable (fun n ↦ ‖b n * x ^ n‖) := hb.summable.abs
  have h1 := hasSum_sum_range_mul_of_summable_norm ha_abs hb_abs
  rw [ha.tsum_eq, hb.tsum_eq] at h1
  refine h1.congr_fun fun n ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  calc a j * b (n - j) * x ^ n
      = a j * b (n - j) * (x ^ j * x ^ (n - j)) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
    _ = a j * x ^ j * (b (n - j) * x ^ (n - j)) := by ring

/-! ### Basic Central Binomial, Catalan, and Harmonic Generating Series -/

/-- Central binomial generating series:
$\sum_{n=0}^\infty \binom{2n}{n} x^n = \frac{1}{\sqrt{1-4x}}$
on $|x| < 1/4$. -/
theorem hasSum_centralBinom_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * x ^ n) (1 / Real.sqrt (1 - 4 * x)) := by
  have hr : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hr]
  have h := Real.hasSum_centralBinomHalf_mul_pow hr
  rw [show (1 - 4 * x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - 4 * x) by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos.le]; norm_num] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.centralBinomHalf_def, mul_pow]
  field_simp [pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)]

/-- Conditional convergence at the left endpoint $x = -1/4$ (`Section 2`, proof of Theorem 1):
$\sum_{n=0}^\infty (-1)^n \frac{\binom{2n}{n}}{4^n} = \frac{1}{\sqrt{2}}$. -/
theorem tendsto_sum_centralBinom_neg_one_fourth :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (Nat.centralBinom n : ℝ) * (-1 / 4 : ℝ) ^ n)
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  have h1 :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n * Real.centralBinomHalf n)
        atTop (𝓝 (1 / Real.sqrt 2)) := by
    refine tendsto_sum_alternating_mul_pow_one (N₀ := 0)
      (fun k _ ↦ (Real.strictAnti_centralBinomHalf (Nat.lt_succ_self k)).le)
      (fun k _ ↦ (Real.centralBinomHalf_pos k).le)
      Real.tendsto_centralBinomHalf_atTop
      (g := fun r ↦ 1 / Real.sqrt (1 + r))
      (fun r hr ↦ ?_) ?_
    · have h4r : |-(r / 4)| < 1 / 4 := by
        rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hr.1]
        linarith [hr.2]
      have h := hasSum_centralBinom_mul_pow h4r
      rw [show 1 - 4 * -(r / 4) = 1 + r by ring] at h
      refine h.congr_fun fun k ↦ ?_
      rw [Real.centralBinomHalf_def, show -(r / 4) = (-1 : ℝ) * r / 4 by ring, div_pow, mul_pow]
      ring
    · have hcont : ContinuousAt (fun r : ℝ ↦ 1 / Real.sqrt (1 + r)) 1 := by
        refine (continuousAt_const.div ?_ (by positivity))
        exact Real.continuous_sqrt.continuousAt.comp
          (continuous_const.add continuous_id).continuousAt
      have hev := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hev
  refine h1.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
  rw [Real.centralBinomHalf_def, show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by norm_num, div_pow]
  ring

/-- Catalan square-root generating series (`Section 2`, L243):
$\sum_{n=0}^\infty C_n x^{n+1} = \frac{1}{2} - \frac{1}{2}\sqrt{1 - 4x}$ on $|x| < 1/4$. -/
theorem hasSum_catalan_mul_pow_succ {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * x ^ (n + 1))
      (1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x)) := by
  have hr : |-4 * x| < 1 := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith
  have h := Real.hasSum_ringChoose_one_half_mul_pow hr
  rw [show 1 + -4 * x = 1 - 4 * x by ring] at h
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at hshift
  have hdiv := hshift.div_const (-2 : ℝ)
  rw [show (Real.sqrt (1 - 4 * x) - 1) / -2 = 1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x) by ring]
    at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  rw [Real.choose_one_half_succ n, Real.centralBinomHalf_def,
    show (-4 * x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * 4 ^ (n + 1) * x ^ (n + 1) by
      rw [show -4 * x = (-1 : ℝ) * (4 * x) by ring, mul_pow, mul_pow]; ring]
  have hcb : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    have hnat : (n + 1) * catalan n = Nat.centralBinom n := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
    exact_mod_cast hnat
  have hpow1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [pow_succ (-1 : ℝ) n, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [← hcb]
  push_cast
  have hcalc : (-1 : ℝ) ^ n * (((n : ℝ) + 1) * (catalan n : ℝ) / 4 ^ n) / (2 * ((n : ℝ) + 1)) *
      ((-1) ^ (n + 1) * 4 ^ (n + 1) * x ^ (n + 1)) / -2 = (catalan n : ℝ) * x ^ (n + 1) := by
    calc (-1 : ℝ) ^ n * (((n : ℝ) + 1) * (catalan n : ℝ) / 4 ^ n) / (2 * ((n : ℝ) + 1)) *
          ((-1) ^ (n + 1) * 4 ^ (n + 1) * x ^ (n + 1)) / -2
        = (catalan n : ℝ) * ((-1) ^ n * (-1) ^ (n + 1)) *
            (4 ^ (n + 1) / 4 ^ n) * ((n + 1) / (n + 1)) * x ^ (n + 1) / -4 := by
          field_simp [h4n, hn1]
          ring
      _ = (catalan n : ℝ) * (-1) * 4 * 1 * x ^ (n + 1) / -4 := by
          rw [hpow1, pow_succ, mul_div_cancel_left₀ _ h4n, div_self hn1]
      _ = (catalan n : ℝ) * x ^ (n + 1) := by ring
  exact hcalc.symm

/-- Harmonic number generating series (`Section 2`, L246):
$\sum_{n=0}^\infty H_n x^n = -\frac{\ln(1 - x)}{1 - x}$ on $|x| < 1$. -/
theorem hasSum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) (-Real.log (1 - x) / (1 - x)) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n : ℝ))⁻¹
  have ha : HasSum (fun n : ℕ ↦ a n * x ^ n) (-Real.log (1 - x)) := by
    refine (Real.hasSum_pow_div_natCast hx).congr_fun fun n ↦ ?_
    rcases n with _ | k <;> simp [a, div_eq_mul_inv, mul_comm]
  have hb : HasSum (fun n : ℕ ↦ (1 : ℝ) * x ^ n) (1 - x)⁻¹ := by
    simpa using hasSum_geometric_of_abs_lt_one hx
  have hcp := hasSum_pow_cauchy_product ha hb
  rw [← div_eq_mul_inv] at hcp
  refine hcp.congr_fun fun n ↦ ?_
  congr 1
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_range_succ, ← ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    simp [a]

/-- Scaled harmonic generating series $-\frac{\ln(1 - 4x)}{1 - 4x} = \sum_{n=0}^\infty 4^n H_n x^n$
on $|x| < 1/4$. -/
theorem hasSum_four_pow_mul_harmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (4 : ℝ) ^ n * (harmonic n : ℝ) * x ^ n)
      (-Real.log (1 - 4 * x) / (1 - 4 * x)) := by
  have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  refine (hasSum_harmonic_mul_pow h4x).congr_fun fun n ↦ ?_
  rw [mul_pow]; ring

private lemma sum_range_add_choose_eq (p n : ℕ) :
    ∑ j ∈ range (n + 1), (j + p).choose p = (n + p + 1).choose (p + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show n + 1 + p + 1 = (n + p + 1) + 1 by omega,
      show n + 1 + p = n + p + 1 by omega,
      Nat.choose_succ_succ (n + p + 1) p, add_comm]

/-- Shifted-binomial generating series
$\sum_{n=0}^\infty \binom{n+p}{p} x^n = \frac{1}{(1-x)^{p+1}}$
for all $p \in \mathbb{N}$ and $|x| < 1$. -/
theorem hasSum_choose_add_mul_pow (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n + p).choose p : ℝ) * x ^ n) (1 / (1 - x) ^ (p + 1)) := by
  induction p with
  | zero =>
    simpa [one_div] using hasSum_geometric_of_abs_lt_one hx
  | succ p ih =>
    have hgeo : HasSum (fun n : ℕ ↦ (1 : ℝ) * x ^ n) (1 - x)⁻¹ := by
      simpa using hasSum_geometric_of_abs_lt_one hx
    have hcp := hasSum_pow_cauchy_product ih hgeo
    have hx1 : (1 : ℝ) - x ≠ 0 := by linarith [abs_lt.mp hx]
    have harg : 1 / (1 - x) ^ (p + 1) * (1 - x)⁻¹ = 1 / (1 - x) ^ (p + 1 + 1) := by
      rw [pow_succ (1 - x) (p + 1)]; field_simp [hx1]
    rw [harg] at hcp
    refine hcp.congr_fun fun n ↦ ?_
    congr 1
    have hsum : ((n + (p + 1)).choose (p + 1) : ℝ) =
        ∑ j ∈ range (n + 1), ((j + p).choose p : ℝ) := by
      have hn : ∑ j ∈ range (n + 1), (j + p).choose p = (n + (p + 1)).choose (p + 1) := by
        simpa [Nat.add_assoc] using sum_range_add_choose_eq p n
      exact_mod_cast hn.symm
    simp [hsum]

end Papers.arxiv_2401_02470
