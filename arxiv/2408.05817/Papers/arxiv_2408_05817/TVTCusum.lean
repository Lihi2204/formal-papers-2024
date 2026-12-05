module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v1), https://arxiv.org/abs/2408.05817v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ChangePoint
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2408_05817.Model

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Time-Varying Threshold CuSum (TVT-CuSum) Detector: False-Alarm and Latency Bounds

This module formalizes Section III and Appendix A of Yu-Han Huang and Venugopal V. Veeravalli,
*High Probability Latency Quickest Change Detection over a Finite Horizon*
(`arXiv:2408.05817v1`), under standard Lean axioms:

1. **Riemann zeta series and logarithmic threshold** (`zetaReal`, `tvtThreshold`): convergence
   of $\zeta(r) = \sum_{n=1}^\infty n^{-r}$ for $r > 1$, identification with
   $\mathrm{Re}\,\zeta(r)$, positivity of $\zeta(r) > 1$, and positivity and monotonicity of the
   time-varying threshold
   $\beta(n, \delta_{\mathrm{F}}, r) = \log(\zeta(r) n^r / \delta_{\mathrm{F}})$.
2. **TVT-CuSum statistic and stopping times** (`tvtCusumStat`, `constCusumStoppingTime`,
   `tvtCusumStoppingTime`): recursive and suffix-maximum representations of $W_n$, bridge to
   `ProbabilityTheory.cusumProcess`, adaptedness to `obsFiltration`, and stopping-time
   characterizations.
3. **Discounted likelihood-ratio supermartingale** (`shiftedObsFiltration`, `supMartingaleSeq`,
   `supermartingale_supMartingaleSeq`): for $r > 1$ and $n \ge 1$, the sequence
   $((n + m)^{-r} \prod_{i=n}^{n+m} f_1(X_i)/f_0(X_i))_{m \ge 0}$ is a nonnegative supermartingale
   under $\mathbb{P}_\infty$.
4. **Anytime and finite-horizon false-alarm control** (`tvtCusum_anytime_false_alarm_le`,
   `tvtCusum_false_alarm_le`): Ville's maximal supermartingale inequality and a countable union
   bound yield $\mathbb{P}_\infty(\tau_r \le T) \le \mathbb{P}_\infty(\tau_r < \infty) \le
   \delta_{\mathrm{F}}$ uniformly in the horizon $T$.
5. **High-probability detection latency upper bound** (`tvtCusumLatency`, `tvtCusumBoundReal`,
   `postChangeMeasure_tvtCusumStoppingTime_ge_le`, `tvtCusumLatency_le_natCeil_bound`,
   `tvtCusumLatency_le_iInf_ceil`, `tvtCusumLatency_le_iInf_add_one`,
   `tvtCusumLatency_le_const_mul_log`): Chernoff tail bounds under $\mathbb{P}_\nu$, feasibility
   for the oblivious finite-horizon QCD problem, and $O(\log T)$ latency scaling.

## Main declarations

- Real Riemann zeta series and time-varying threshold:
  `Papers.arxiv_2408_05817.zetaReal`,
  `Papers.arxiv_2408_05817.summable_one_div_nat_add_one_rpow`,
  `Papers.arxiv_2408_05817.zetaReal_eq_riemannZeta_re`,
  `Papers.arxiv_2408_05817.one_lt_zetaReal`,
  `Papers.arxiv_2408_05817.tvtThreshold`,
  `Papers.arxiv_2408_05817.tvtThreshold_pos`,
  `Papers.arxiv_2408_05817.tvtThreshold_mono`.
- TVT-CuSum statistic and stopping times:
  `Papers.arxiv_2408_05817.tvtCusumStat`,
  `Papers.arxiv_2408_05817.tvtCusumStat_eq_sup'_sum_Icc`,
  `Papers.arxiv_2408_05817.max_tvtCusumStat_zero_eq_cusumProcess`,
  `Papers.arxiv_2408_05817.stronglyMeasurable_tvtCusumStat`,
  `Papers.arxiv_2408_05817.constCusumStoppingTime`,
  `Papers.arxiv_2408_05817.tvtCusumStoppingTime`,
  `Papers.arxiv_2408_05817.one_le_tvtCusumStoppingTime`,
  `Papers.arxiv_2408_05817.isStoppingTime_tvtCusumStoppingTime`,
  `Papers.arxiv_2408_05817.tvtCusumStoppingTime_le_iff`,
  `Papers.arxiv_2408_05817.tvtCusumStoppingTime_ne_top_iff`,
  `Papers.arxiv_2408_05817.le_tvtCusumStoppingTime_iff`.
- Supermartingale lemma and false-alarm bound:
  `Papers.arxiv_2408_05817.shiftedObsFiltration`,
  `Papers.arxiv_2408_05817.sigmaFiniteFiltration_shiftedObsFiltration`,
  `Papers.arxiv_2408_05817.supMartingaleSeq`,
  `Papers.arxiv_2408_05817.supermartingale_supMartingaleSeq`,
  `Papers.arxiv_2408_05817.tvtCusum_anytime_false_alarm_le`,
  `Papers.arxiv_2408_05817.tvtCusum_false_alarm_le`.
- High-probability detection latency and $O(\log T)$ scaling:
  `Papers.arxiv_2408_05817.tvtCusumLatency`,
  `Papers.arxiv_2408_05817.postChangeMeasure_tvtCusumStoppingTime_ge_le`,
  `Papers.arxiv_2408_05817.tvtCusumBoundReal`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_le_natCeil_bound`,
  `Papers.arxiv_2408_05817.isObliviousQCDFeasible_tvtCusumLatency`,
  `Papers.arxiv_2408_05817.optLatency_le_tvtCusumLatency`,
  `Papers.arxiv_2408_05817.obliviousOptLatency_le_tvtCusumLatency`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_le_iInf_ceil`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_le_iInf_add_one`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_le_const_mul_log`.

## Source correspondence

- `\label{sec:CuSum}` (`arXiv:2408.05817v1`, Section III): performance analysis of the
  time-varying threshold CuSum detector.
- `\label{eq:TVT_CuSum_statistic}` (`arXiv:2408.05817v1`, Eq. (3)): suffix-maximum CuSum
  statistic $W_n = \max_{1 \le k \le n} \sum_{i=k}^n \log(f_1(X_i)/f_0(X_i))$, formalized via
  `tvtCusumStat_eq_sup'_sum_Icc`.
- `\label{eq:TVT_CuSum_recursion}` (`arXiv:2408.05817v1`, Eq. (4)): recursive update
  $W_n = \max\{W_{n-1}, 0\} + \log(f_1(X_n)/f_0(X_n))$ with $W_0 = 0$, formalized via
  `tvtCusumStat`, `tvtCusumStat_zero`, and `tvtCusumStat_succ`.
- `\label{def:cusum_st}` (`arXiv:2408.05817v1`, Eq. (5)): constant-threshold CuSum stopping
  time $\tilde{\tau}_b$, formalized via `constCusumStoppingTime`.
- `\label{eq:TVT_CuSum}` (`arXiv:2408.05817v1`, Eq. (6)): time-varying threshold CuSum stopping
  time $\tau_r$, formalized via `tvtCusumStoppingTime`.
- `\label{eq:threshold}` (`arXiv:2408.05817v1`, Eq. (7)): logarithmic threshold
  $\beta(n, \delta_{\mathrm{F}}, r) = \log(\zeta(r) n^r / \delta_{\mathrm{F}})$, formalized via
  `tvtThreshold` and `zetaReal`.
- `\label{prop:FA}` (`arXiv:2408.05817v1`, Theorem 1): anytime and finite-horizon false-alarm
  probability bound $\mathbb{P}_\infty(\tau_r \le T) \le \delta_{\mathrm{F}}$, formalized via
  `tvtCusum_anytime_false_alarm_le` and `tvtCusum_false_alarm_le`.
- `\label{eq:HPDD-CuSum}` (`arXiv:2408.05817v1`, Eq. (8)): high-probability detection latency
  $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$ of the TVT-CuSum test, formalized via
  `tvtCusumLatency`.
- `\label{prop:HPDD_CuSum}` and `\label{eq:HPDD_upp}` (`arXiv:2408.05817v1`, Theorem 2 and
  Eq. (10)): exponential post-change delay tail bound
  (`postChangeMeasure_tvtCusumStoppingTime_ge_le`) and upper bound on
  $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$ (`tvtCusumBoundReal`,
  `tvtCusumLatency_le_natCeil_bound`, `tvtCusumLatency_le_iInf_ceil`,
  `tvtCusumLatency_le_iInf_add_one`, `tvtCusumLatency_le_const_mul_log`).
- `\label{sec:lem1}` and `\label{lem:sup_martin}` (`arXiv:2408.05817v1`, Appendix A, Lemma 1):
  nonnegative supermartingale property of
  $((n+m)^{-r} \prod_{i=n}^{n+m} f_1(X_i)/f_0(X_i))_{m \ge 0}$ under $\mathbb{P}_\infty$,
  formalized via `shiftedObsFiltration`, `supMartingaleSeq`, and
  `supermartingale_supMartingaleSeq`.

## Formalization Notes

- `\label{eq:HPDD_upp}` (`arXiv:2408.05817v1`, Theorem 2, Eq. (10)): the theorem defines
  $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \in \mathbb{N}$ as an integer infimum over
  $d \in \mathbb{N}$ in `\label{eq:HPDD-CuSum}`, whereas the right-hand side of
  `\label{eq:HPDD_upp}` is a real-valued expression $\tilde{d}(\theta)$ without an integer
  ceiling. Since $d_r$ must be an integer, the proof step $d_r \le \tilde{d}$ only yields
  $d_r \le \lceil \tilde{d}(\theta) \rceil$ (and hence
  $d_r \le \inf_{\theta \in (0, 1)} \lceil \tilde{d}(\theta) \rceil \le
  \inf_{\theta \in (0, 1)} \tilde{d}(\theta) + 1$). The sharp repaired bounds are formalized in
  `tvtCusumLatency_le_natCeil_bound`, `tvtCusumLatency_le_iInf_ceil`, and
  `tvtCusumLatency_le_iInf_add_one`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05817

section ZetaAndThreshold

/-- The real Riemann zeta series `ζ(r) = ∑_{n=1}^∞ 1 / n^r` for `r : ℝ`. -/
noncomputable def zetaReal (r : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ r

/-- Definitional equation for `zetaReal`. -/
theorem zetaReal_def (r : ℝ) :
    zetaReal r = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ r :=
  rfl

/-- The shifted `p`-series `∑' n : ℕ, 1 / (n + 1 : ℕ) ^ r` converges iff `1 < r`. -/
theorem summable_one_div_nat_add_one_rpow {r : ℝ} :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ r) ↔ 1 < r := by
  rw [← Real.summable_one_div_nat_rpow (p := r)]
  exact _root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ r) 1

/-- For `1 < r`, `zetaReal r` equals the real part of the complex Riemann zeta function `ζ(r)`. -/
theorem zetaReal_eq_riemannZeta_re {r : ℝ} (hr : 1 < r) :
    zetaReal r = (riemannZeta r).re := by
  have hre : 1 < (r : ℂ).re := by simpa using hr
  rw [zetaReal_def, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ (r : ℂ)) =
      fun n : ℕ ↦ ((1 / ((n + 1 : ℕ) : ℝ) ^ r : ℝ) : ℂ) := by
    funext n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For `1 < r`, `1 < zetaReal r`. -/
theorem one_lt_zetaReal {r : ℝ} (hr : 1 < r) : 1 < zetaReal r := by
  rw [zetaReal_def]
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ r) :=
    summable_one_div_nat_add_one_rpow.mpr hr
  have hle := hsum.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [zero_add, Nat.cast_one, Real.one_rpow, div_one, Nat.reduceAdd,
    Nat.cast_ofNat] at hle
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ r := by positivity
  linarith

/-- For `1 < r`, `0 < zetaReal r`. -/
theorem zetaReal_pos {r : ℝ} (hr : 1 < r) : 0 < zetaReal r :=
  zero_lt_one.trans (one_lt_zetaReal hr)

/-- Time-varying threshold `β(n, δ_F, r) = log(ζ(r) · n^r / δ_F)` of the TVT-CuSum test. -/
noncomputable def tvtThreshold (r δ_F : ℝ) (n : ℕ) : ℝ :=
  Real.log (zetaReal r * ((n : ℝ) ^ r / δ_F))

/-- Definitional equation for `tvtThreshold`. -/
theorem tvtThreshold_def (r δ_F : ℝ) (n : ℕ) :
    tvtThreshold r δ_F n = Real.log (zetaReal r * ((n : ℝ) ^ r / δ_F)) :=
  rfl

/-- For `1 < r`, `0 < δ_F < 1`, and `1 ≤ n`, the TVT-CuSum threshold is strictly positive. -/
theorem tvtThreshold_pos {r δ_F : ℝ} {n : ℕ} (hr : 1 < r) (hδF0 : 0 < δ_F)
    (hδF1 : δ_F < 1) (hn : 1 ≤ n) :
    0 < tvtThreshold r δ_F n := by
  rw [tvtThreshold_def]
  refine Real.log_pos ?_
  have hzeta : 1 < zetaReal r := one_lt_zetaReal hr
  have hnr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hdiv : 1 < (n : ℝ) ^ r / δ_F := by
    rw [lt_div_iff₀ hδF0]
    linarith
  nlinarith

/-- For `1 < r` and `0 < δ_F`, `tvtThreshold r δ_F` is monotone nondecreasing on `n ≥ 1`. -/
theorem tvtThreshold_mono {r δ_F : ℝ} {m n : ℕ} (hr : 1 < r) (hδF : 0 < δ_F)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    tvtThreshold r δ_F m ≤ tvtThreshold r δ_F n := by
  rw [tvtThreshold_def, tvtThreshold_def]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr_pos : 0 < (m : ℝ) ^ r := Real.rpow_pos_of_pos hm_pos r
  have hpos : 0 < zetaReal r * ((m : ℝ) ^ r / δ_F) :=
    mul_pos (zetaReal_pos hr) (div_pos hmr_pos hδF)
  refine Real.log_le_log hpos ?_
  have hrpow : (m : ℝ) ^ r ≤ (n : ℝ) ^ r :=
    Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) (by linarith)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow hδF.le)
    (zetaReal_pos hr).le

end ZetaAndThreshold

section StatisticAndStoppingTimes

variable {𝒳 : Type*}

private lemma sup'_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun i ↦ f i + c) = s.sup' hs f + c := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ add_le_add_left (Finset.le_sup' f hi) c) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hs f
  exact h ▸ Finset.le_sup' (fun j ↦ f j + c) hi

/-- CuSum test statistic `W_0 = 0`, `W_{n+1} = max(W_n, 0) + log(f₁(X_{n+1}) / f₀(X_{n+1}))`. -/
noncomputable def tvtCusumStat (f₀ f₁ : 𝒳 → ℝ) : ℕ → (ℕ → 𝒳) → ℝ
  | 0, _ => 0
  | n + 1, ω => max (tvtCusumStat f₀ f₁ n ω) 0 + llr f₀ f₁ (ω (n + 1))

/-- Definitional recursion for `tvtCusumStat`. -/
theorem tvtCusumStat_def (f₀ f₁ : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    tvtCusumStat f₀ f₁ n ω =
      match n with
      | 0 => 0
      | k + 1 => max (tvtCusumStat f₀ f₁ k ω) 0 + llr f₀ f₁ (ω (k + 1)) := by
  cases n <;> rfl

/-- At time `0`, `tvtCusumStat f₀ f₁ 0 ω` equals `0`. -/
@[simp, grind =]
theorem tvtCusumStat_zero (f₀ f₁ : 𝒳 → ℝ) (ω : ℕ → 𝒳) :
    tvtCusumStat f₀ f₁ 0 ω = 0 :=
  rfl

/-- One-step recursion `W_{n+1}(ω) = max(W_n(ω), 0) + llr f₀ f₁ (ω (n + 1))` for `tvtCusumStat`. -/
@[simp, grind =]
theorem tvtCusumStat_succ (f₀ f₁ : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    tvtCusumStat f₀ f₁ (n + 1) ω =
      max (tvtCusumStat f₀ f₁ n ω) 0 + llr f₀ f₁ (ω (n + 1)) :=
  rfl

/-- Suffix-maximum representation `W_n(ω) = max_{1 ≤ k ≤ n} ∑_{i=k}^n llr f₀ f₁ (ω i)` for
`1 ≤ n`. -/
theorem tvtCusumStat_eq_sup'_sum_Icc (f₀ f₁ : 𝒳 → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → 𝒳) :
    tvtCusumStat f₀ f₁ n ω =
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [tvtCusumStat_succ, tvtCusumStat_zero, max_self, zero_add]
    simp
  | succ n hn ih =>
    let hne₁ := Finset.nonempty_Icc.mpr hn
    let hne₂ := Finset.nonempty_Icc.mpr (Nat.le_succ_of_le hn)
    have hins_eq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsup_eq : (Finset.Icc 1 (n + 1)).sup' hne₂
          (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), llr f₀ f₁ (ω i)) =
        (insert (n + 1) (Finset.Icc 1 n)).sup' (hins_eq ▸ hne₂)
          (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), llr f₀ f₁ (ω i)) := by
      congr!
    rw [hsup_eq, Finset.sup'_insert hne₁]
    have htop : (∑ i ∈ Finset.Icc (n + 1) (n + 1), llr f₀ f₁ (ω i)) = llr f₀ f₁ (ω (n + 1)) := by
      simp
    have hcongr : (Finset.Icc 1 n).sup' hne₁
          (fun k ↦ ∑ i ∈ Finset.Icc k (n + 1), llr f₀ f₁ (ω i)) =
        (Finset.Icc 1 n).sup' hne₁
          (fun k ↦ (∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i)) + llr f₀ f₁ (ω (n + 1))) := by
      refine Finset.sup'_congr hne₁ rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hsub : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : n + 1 ∉ Finset.Icc k n := by simp
      rw [hsub, Finset.sum_insert hnotMem, add_comm]
    rw [htop, hcongr, sup'_add_const hne₁, ← ih, tvtCusumStat_succ]
    rcases le_total (tvtCusumStat f₀ f₁ n ω) 0 with h | h <;> simp [h]

/-- Bridge between `max (tvtCusumStat f₀ f₁ n ω) 0` and `ProbabilityTheory.cusumProcess`. -/
theorem max_tvtCusumStat_zero_eq_cusumProcess (f₀ f₁ : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    max (tvtCusumStat f₀ f₁ n ω) 0 =
      cusumProcess (fun k ω' ↦ llr f₀ f₁ (ω' (k + 1))) n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [tvtCusumStat_succ, cusumProcess_succ, ih]

/-- For measurable densities `f₀, f₁`, `tvtCusumStat f₀ f₁ n` is strongly measurable with
respect to `obsFiltration n`. -/
theorem stronglyMeasurable_tvtCusumStat [MeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (n : ℕ) :
    StronglyMeasurable[obsFiltration n] (tvtCusumStat f₀ f₁ n) := by
  induction n with
  | zero =>
    exact @stronglyMeasurable_const _ _ (obsFiltration 0) _ 0
  | succ n ih =>
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration (n + 1)
    have hprev : StronglyMeasurable[obsFiltration (n + 1)] (tvtCusumStat f₀ f₁ n) :=
      ih.mono (obsFiltration.mono (Nat.le_succ n))
    have hmax : StronglyMeasurable[obsFiltration (n + 1)]
        (fun ω ↦ max (tvtCusumStat f₀ f₁ n ω) 0) :=
      hprev.sup (@stronglyMeasurable_const _ _ (obsFiltration (n + 1)) _ 0)
    have hllr : StronglyMeasurable[obsFiltration (n + 1)] (fun ω ↦ llr f₀ f₁ (ω (n + 1))) :=
      stronglyMeasurable_obs_of_mem_Icc (measurable_llr hf₀ hf₁)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    exact hmax.add hllr

private lemma natCast_withTop_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | n + 1 => by rw [Nat.cast_add, Nat.cast_one, natCast_withTop_eq_some n]; rfl

private noncomputable def firstHitFromOne (P : ℕ → Prop) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ P n})

private lemma one_le_firstHitFromOne (P : ℕ → Prop) :
    (1 : WithTop ℕ) ≤ firstHitFromOne P :=
  le_sInf fun _ hx ↦ by
    rcases hx with ⟨n, ⟨hn, _⟩, rfl⟩
    exact WithTop.coe_le_coe.mpr hn

private lemma firstHitFromOne_le_iff {P : ℕ → Prop} {T : ℕ} :
    firstHitFromOne P ≤ (T : WithTop ℕ) ↔ ∃ n ∈ Finset.Icc 1 T, P n := by
  classical
  constructor
  · intro hle
    by_cases hne : {n : ℕ | 1 ≤ n ∧ P n}.Nonempty
    · let m := sInf {n : ℕ | 1 ≤ n ∧ P n}
      have hm_mem : 1 ≤ m ∧ P m := Nat.sInf_mem hne
      have hmem_m : (m : WithTop ℕ) ∈ (Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ P n} :=
        ⟨m, hm_mem, rfl⟩
      have hm_eq : firstHitFromOne P = (m : WithTop ℕ) := by
        refine le_antisymm (sInf_le hmem_m) (le_sInf ?_)
        rintro _ ⟨k, hk, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
      have hmT : m ≤ T := by
        have h1 : (m : WithTop ℕ) ≤ (T : WithTop ℕ) := by rwa [← hm_eq]
        rwa [natCast_withTop_eq_some m, natCast_withTop_eq_some T, WithTop.coe_le_coe] at h1
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm_mem.1, hmT⟩, hm_mem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [firstHitFromOne, hne] at hle
  · rintro ⟨n, hn, hPn⟩
    have hn' := Finset.mem_Icc.mp hn
    have hmem : (n : WithTop ℕ) ∈ (Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ P k} :=
      ⟨n, ⟨hn'.1, hPn⟩, rfl⟩
    exact (sInf_le hmem).trans (WithTop.coe_le_coe.mpr hn'.2)

private lemma firstHitFromOne_ne_top_iff {P : ℕ → Prop} :
    firstHitFromOne P ≠ ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ P n := by
  constructor
  · intro hne
    cases h : firstHitFromOne P with
    | top => exact absurd h hne
    | coe T =>
      have hle : firstHitFromOne P ≤ (T : WithTop ℕ) := by rw [h, natCast_withTop_eq_some T]
      obtain ⟨n, hn, hPn⟩ := firstHitFromOne_le_iff.mp hle
      exact ⟨n, (Finset.mem_Icc.mp hn).1, hPn⟩
  · rintro ⟨n, hn1, hPn⟩
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := n))
      (firstHitFromOne_le_iff.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, hPn⟩)

private lemma le_firstHitFromOne_iff {P : ℕ → Prop} {m : ℕ} (hm : 1 ≤ m) :
    (m : WithTop ℕ) ≤ firstHitFromOne P ↔ ∀ n ∈ Finset.Icc 1 (m - 1), ¬ P n := by
  have hnot : (m : WithTop ℕ) ≤ firstHitFromOne P ↔
      ¬ firstHitFromOne P ≤ ((m - 1 : ℕ) : WithTop ℕ) := by
    rw [natCast_withTop_eq_some m, natCast_withTop_eq_some (m - 1)]
    cases firstHitFromOne P with
    | top => simp
    | coe k =>
      simp only [WithTop.coe_le_coe, not_le]
      omega
  rw [hnot, firstHitFromOne_le_iff]
  push Not
  rfl

/-- Constant-threshold CuSum stopping time `τ̃_b(ω) = inf {n ≥ 1 | b ≤ W_n(ω)}`. -/
noncomputable def constCusumStoppingTime (f₀ f₁ : 𝒳 → ℝ) (b : ℝ) (ω : ℕ → 𝒳) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ tvtCusumStat f₀ f₁ n ω})

/-- Definitional formula for `constCusumStoppingTime`. -/
theorem constCusumStoppingTime_def (f₀ f₁ : 𝒳 → ℝ) (b : ℝ) (ω : ℕ → 𝒳) :
    constCusumStoppingTime f₀ f₁ b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ b ≤ tvtCusumStat f₀ f₁ n ω}) :=
  rfl

/-- Time-varying threshold CuSum (TVT-CuSum) stopping time
`τ_r(ω) = inf {n ≥ 1 | β(n, δ_F, r) ≤ W_n(ω)}`. -/
noncomputable def tvtCusumStoppingTime (f₀ f₁ : 𝒳 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝒳) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 ≤ n ∧ tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω})

/-- Definitional formula for `tvtCusumStoppingTime`. -/
theorem tvtCusumStoppingTime_def (f₀ f₁ : 𝒳 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝒳) :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω}) :=
  rfl

/-- The TVT-CuSum stopping time takes values at least `1`. -/
theorem one_le_tvtCusumStoppingTime (f₀ f₁ : 𝒳 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝒳) :
    (1 : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω :=
  one_le_firstHitFromOne _

/-- `tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ T` iff the threshold is crossed at some `1 ≤ n ≤ T`. -/
theorem tvtCusumStoppingTime_le_iff {f₀ f₁ : 𝒳 → ℝ} {δ_F r : ℝ} {T : ℕ} {ω : ℕ → 𝒳} :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (T : WithTop ℕ) ↔
      ∃ n ∈ Finset.Icc 1 T, tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω :=
  firstHitFromOne_le_iff

/-- `tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤` iff the threshold is crossed at some `n ≥ 1`. -/
theorem tvtCusumStoppingTime_ne_top_iff {f₀ f₁ : 𝒳 → ℝ} {δ_F r : ℝ} {ω : ℕ → 𝒳} :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤ ↔
      ∃ n : ℕ, 1 ≤ n ∧ tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω :=
  firstHitFromOne_ne_top_iff

/-- For `1 ≤ m`, `m ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω` iff `W_n(ω) < β(n, δ_F, r)` for all
`1 ≤ n ≤ m - 1`. -/
theorem le_tvtCusumStoppingTime_iff {f₀ f₁ : 𝒳 → ℝ} {δ_F r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {ω : ℕ → 𝒳} :
    (m : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω ↔
      ∀ n ∈ Finset.Icc 1 (m - 1), tvtCusumStat f₀ f₁ n ω < tvtThreshold r δ_F n := by
  rw [tvtCusumStoppingTime_def]
  exact (le_firstHitFromOne_iff
    (P := fun n ↦ tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω) hm).trans (by simp only [not_le])

/-- For measurable densities `f₀, f₁`, `tvtCusumStoppingTime f₀ f₁ δ_F r` is an
`obsFiltration`-stopping time. -/
theorem isStoppingTime_tvtCusumStoppingTime [MeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (δ_F r : ℝ) :
    IsStoppingTime obsFiltration (tvtCusumStoppingTime f₀ f₁ δ_F r) := by
  intro i
  have hset : {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (i : WithTop ℕ)} =
      ⋃ n ∈ Finset.Icc 1 i, {ω | tvtThreshold r δ_F n ≤ tvtCusumStat f₀ f₁ n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, tvtCusumStoppingTime_le_iff, exists_prop]
  change MeasurableSet[obsFiltration i]
    {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (i : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion (Finset.Icc 1 i) fun n hn ↦ ?_
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration i
  have hmeas : Measurable (tvtCusumStat f₀ f₁ n) :=
    ((stronglyMeasurable_tvtCusumStat hf₀ hf₁ n).mono
      (obsFiltration.mono (Finset.mem_Icc.mp hn).2)).measurable
  exact measurableSet_le measurable_const hmeas

end StatisticAndStoppingTimes

section SupermartingaleAndFalseAlarm

variable {𝒳 : Type*}

/-- The discounted cumulative likelihood-ratio sequence
`M_m^(n)(ω) = (n + m)^{-r} ∏_{i = n}^{n + m} (f₁(ω_i) / f₀(ω_i))`. -/
noncomputable def supMartingaleSeq (f₀ f₁ : 𝒳 → ℝ) (r : ℝ) (n m : ℕ) (ω : ℕ → 𝒳) : ℝ :=
  (1 / ((n + m : ℕ) : ℝ) ^ r) * ∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i)

/-- Definitional equation for `supMartingaleSeq`. -/
theorem supMartingaleSeq_def (f₀ f₁ : 𝒳 → ℝ) (r : ℝ) (n m : ℕ) (ω : ℕ → 𝒳) :
    supMartingaleSeq f₀ f₁ r n m ω =
      (1 / ((n + m : ℕ) : ℝ) ^ r) * ∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i) :=
  rfl

/-- Pointwise nonnegativity of `supMartingaleSeq` for nonnegative densities `f₀, f₁`. -/
theorem supMartingaleSeq_nonneg {f₀ f₁ : 𝒳 → ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x)
    (r : ℝ) (n m : ℕ) (ω : ℕ → 𝒳) :
    0 ≤ supMartingaleSeq f₀ f₁ r n m ω :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ lr_nonneg hf₀ hf₁ (ω i))

private lemma supMartingaleSeq_succ {f₀ f₁ : 𝒳 → ℝ} (r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (ω : ℕ → 𝒳) :
    supMartingaleSeq f₀ f₁ r n (m + 1) ω =
      (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
        (supMartingaleSeq f₀ f₁ r n m ω * lr f₀ f₁ (ω (n + m + 1))) := by
  have hIcc : Finset.Icc n (n + (m + 1)) = insert (n + m + 1) (Finset.Icc n (n + m)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : n + m + 1 ∉ Finset.Icc n (n + m) := by simp
  have hpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) ^ r := by
    have : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    exact Real.rpow_pos_of_pos this r
  rw [supMartingaleSeq_def, supMartingaleSeq_def, hIcc, Finset.prod_insert hnotMem]
  have hmul : (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
      (1 / ((n + m : ℕ) : ℝ) ^ r) = 1 / ((n + (m + 1) : ℕ) : ℝ) ^ r := by
    field_simp [hpos.ne']
  calc (1 / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
        (lr f₀ f₁ (ω (n + m + 1)) * ∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i))
    _ = ((1 / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
          ∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i)) * lr f₀ f₁ (ω (n + m + 1)) := by ring
    _ = (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
          (1 / ((n + m : ℕ) : ℝ) ^ r) *
          (∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i)) * lr f₀ f₁ (ω (n + m + 1)) := by
        rw [hmul]
    _ = _ := by ring

/-- The shifted observation filtration `𝒢_m = ℱ_{n + m}` starting at index `n`. -/
noncomputable def shiftedObsFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝒳) _) where
  seq m := obsFiltration (n + m)
  mono' _ _ hmn := by exact obsFiltration.mono (Nat.add_le_add_left hmn n)
  le' m := by exact obsFiltration.le (n + m)

/-- Definitional equation for `shiftedObsFiltration`. -/
theorem shiftedObsFiltration_def (𝒳 : Type*) [MeasurableSpace 𝒳] (n m : ℕ) :
    shiftedObsFiltration 𝒳 n m = obsFiltration (n + m) :=
  rfl

variable [MeasurableSpace 𝒳]

/-- The shifted observation filtration is `σ`-finite with respect to `ℙ_∞`. -/
theorem sigmaFiniteFiltration_shiftedObsFiltration {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) (n : ℕ) :
    SigmaFiniteFiltration (preChangeMeasure lam f₀) (shiftedObsFiltration 𝒳 n) := by
  have := isProbabilityMeasure_preChangeMeasure hf₀_lint
  infer_instance

private lemma measurable_finset_prod {Ω ι : Type*} (m : MeasurableSpace Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∏ i ∈ s, f i ω) := by
  classical
  let _ : MeasurableSpace Ω := m
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact measurable_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_supMartingaleSeq {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Measurable[obsFiltration (n + m)] (supMartingaleSeq f₀ f₁ r n m) := by
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration (n + m)
  have hprod : Measurable[obsFiltration (n + m)]
      (fun ω ↦ ∏ i ∈ Finset.Icc n (n + m), lr f₀ f₁ (ω i)) := by
    refine measurable_finset_prod (obsFiltration (n + m)) (Finset.Icc n (n + m)) fun i hi ↦ ?_
    have hi_mem : i ∈ Finset.Icc 1 (n + m) :=
      Finset.mem_Icc.mpr ⟨hn.trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
    exact (measurable_lr hf₀ hf₁).comp (measurable_obs_of_mem_Icc hi_mem)
  exact measurable_const.mul hprod

private lemma integrable_lr_obs_preChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (k : ℕ) :
    Integrable (fun ω ↦ lr f₀ f₁ (ω k)) (preChangeMeasure lam f₀) := by
  have hlaw := hasLaw_obs_preChangeMeasure hf₀_lint k
  have hstep : Integrable (lr f₀ f₁) (preStepMeasure lam f₀) := by
    rw [integrable_preStepMeasure_iff hf₀_nn hf₀_meas]
    refine (integrable_density_of_lintegral_eq_one hf₁_nn hf₁_meas hf₁_lint).congr ?_
    filter_upwards [hf₀_pos] with x hx0
    rw [lr_apply, div_mul_cancel₀ _ hx0.ne']
  rw [← hlaw.map_eq] at hstep
  exact (integrable_map_measure (measurable_lr hf₀_meas hf₁_meas).aestronglyMeasurable
    (measurable_obs k).aemeasurable).mp hstep

private lemma integral_lr_obs_preChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (k : ℕ) :
    ∫ ω, lr f₀ f₁ (ω k) ∂preChangeMeasure lam f₀ = 1 := by
  have hlaw := hasLaw_obs_preChangeMeasure hf₀_lint k
  have hobs : (fun ω : ℕ → 𝒳 ↦ lr f₀ f₁ (ω k)) = fun ω ↦ lr f₀ f₁ (obs k ω) := rfl
  rw [hobs, ← integral_map (measurable_obs k).aemeasurable
    (measurable_lr hf₀_meas hf₁_meas).aestronglyMeasurable,
    hlaw.map_eq, integral_preStepMeasure hf₀_nn hf₀_meas]
  have hae : (fun x ↦ f₀ x • lr f₀ f₁ x) =ᵐ[lam] f₁ := by
    filter_upwards [hf₀_pos] with x hx0
    rw [smul_eq_mul, lr_apply, mul_div_cancel₀ _ hx0.ne']
  rw [integral_congr_ae hae, integral_density_eq_one hf₁_nn hf₁_meas hf₁_lint]

private lemma indepFun_of_measurable_obsFiltration_singleton {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) {g : 𝒳 → ℝ} (hg : Measurable g)
    (m : ℕ) {F : (ℕ → 𝒳) → ℝ} (hF : Measurable[obsFiltration m] F) :
    IndepFun F (fun ω ↦ g (ω (m + 1))) (preChangeMeasure lam f₀) := by
  have hind := (iIndepFun_obs_preChangeMeasure hf₀_lint).precomp
    (g := ((↑) : ↥((Finset.Icc 1 m : Set ℕ) ∪ {m + 1}) → ℕ)) Subtype.val_injective
  have hdisj : Disjoint (Finset.Icc 1 m : Set ℕ) {m + 1} := by simp
  have hU : Measurable[TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳))
      (Finset.Icc 1 m : Set ℕ)] F := hF
  have hobs_mem : Measurable[TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) ({m + 1} : Set ℕ)]
      (obs (𝒳 := 𝒳) (m + 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (m + 1))
  have hV : Measurable[TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) ({m + 1} : Set ℕ)]
      (fun ω ↦ g (ω (m + 1))) :=
    hg.comp hobs_mem
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma hind
    (fun i _ ↦ measurable_obs i) hdisj hU hV

private lemma integral_supMartingaleSeq_zero {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (r : ℝ) (n : ℕ) :
    ∫ ω, supMartingaleSeq f₀ f₁ r n 0 ω ∂preChangeMeasure lam f₀ = 1 / (n : ℝ) ^ r := by
  have heq : supMartingaleSeq f₀ f₁ r n 0 =
      fun ω ↦ (1 / (n : ℝ) ^ r) * lr f₀ f₁ (ω n) := by
    ext ω
    rw [supMartingaleSeq_def, add_zero, Finset.Icc_self, Finset.prod_singleton]
  rw [heq, integral_const_mul,
    integral_lr_obs_preChangeMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₀_lint hf₁_lint n,
    mul_one]

/-- Discounted cumulative likelihood-ratio sequence `supMartingaleSeq f₀ f₁ r n` is a
supermartingale with respect to `(shiftedObsFiltration 𝒳 n, preChangeMeasure lam f₀)` for `1 < r`
and `1 ≤ n`. -/
theorem supermartingale_supMartingaleSeq {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    Supermartingale (supMartingaleSeq f₀ f₁ r n) (shiftedObsFiltration 𝒳 n)
      (preChangeMeasure lam f₀) := by
  have := isProbabilityMeasure_preChangeMeasure hf₀_lint
  have hadp : StronglyAdapted (shiftedObsFiltration 𝒳 n) (supMartingaleSeq f₀ f₁ r n) := fun m ↦
    (measurable_supMartingaleSeq hf₀_meas hf₁_meas r hn m).stronglyMeasurable
  have hint : ∀ m, Integrable (supMartingaleSeq f₀ f₁ r n m) (preChangeMeasure lam f₀) := by
    intro m
    induction m with
    | zero =>
      have heq : supMartingaleSeq f₀ f₁ r n 0 =
          fun ω ↦ (1 / (n : ℝ) ^ r) * lr f₀ f₁ (ω n) := by
        ext ω
        rw [supMartingaleSeq_def, add_zero, Finset.Icc_self, Finset.prod_singleton]
      rw [heq]
      exact (integrable_lr_obs_preChangeMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₀_lint hf₁_lint n).const_mul _
    | succ m ih =>
      have hind := indepFun_of_measurable_obsFiltration_singleton hf₀_lint
        (measurable_lr hf₀_meas hf₁_meas) (n + m)
        (measurable_supMartingaleSeq hf₀_meas hf₁_meas r hn m)
      have hlr := integrable_lr_obs_preChangeMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₀_lint hf₁_lint (n + m + 1)
      have heq : supMartingaleSeq f₀ f₁ r n (m + 1) =
          fun ω ↦ (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
            (supMartingaleSeq f₀ f₁ r n m ω * lr f₀ f₁ (ω (n + m + 1))) := by
        ext ω
        exact supMartingaleSeq_succ r hn m ω
      rw [heq]
      exact (ProbabilityTheory.IndepFun.integrable_mul hind ih hlr).const_mul _
  refine supermartingale_of_setIntegral_succ_le hadp hint fun m s hs ↦ ?_
  have hs' : MeasurableSet[obsFiltration (n + m)] s := hs
  have hs_amb : MeasurableSet s := obsFiltration.le (n + m) s hs'
  have hind := indepFun_of_measurable_obsFiltration_singleton hf₀_lint
    (measurable_lr hf₀_meas hf₁_meas) (n + m)
    ((measurable_supMartingaleSeq hf₀_meas hf₁_meas r hn m).indicator hs')
  have hmeas_ind : AEStronglyMeasurable (s.indicator (supMartingaleSeq f₀ f₁ r n m))
      (preChangeMeasure lam f₀) :=
    ((measurable_supMartingaleSeq hf₀_meas hf₁_meas r hn m).mono
      (obsFiltration.le (n + m)) le_rfl).indicator hs_amb |>.aestronglyMeasurable
  have hmeas_lr : AEStronglyMeasurable (fun ω ↦ lr f₀ f₁ (ω (n + m + 1)))
      (preChangeMeasure lam f₀) :=
    ((measurable_lr hf₀_meas hf₁_meas).comp (measurable_obs (n + m + 1))).aestronglyMeasurable
  have hprod_eq : ∫ ω in s, supMartingaleSeq f₀ f₁ r n m ω * lr f₀ f₁ (ω (n + m + 1))
      ∂preChangeMeasure lam f₀ =
      ∫ ω in s, supMartingaleSeq f₀ f₁ r n m ω ∂preChangeMeasure lam f₀ := by
    rw [← integral_indicator hs_amb, ← integral_indicator hs_amb]
    have hfun : s.indicator (fun ω ↦ supMartingaleSeq f₀ f₁ r n m ω * lr f₀ f₁ (ω (n + m + 1))) =
        fun ω ↦ s.indicator (supMartingaleSeq f₀ f₁ r n m) ω * lr f₀ f₁ (ω (n + m + 1)) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hfun, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind hmeas_ind hmeas_lr,
      integral_lr_obs_preChangeMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₀_lint hf₁_lint (n + m + 1),
      mul_one]
  have hsucc_eq : ∫ ω in s, supMartingaleSeq f₀ f₁ r n (m + 1) ω ∂preChangeMeasure lam f₀ =
      (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
        ∫ ω in s, supMartingaleSeq f₀ f₁ r n m ω ∂preChangeMeasure lam f₀ := by
    have hfun : (fun ω ↦ supMartingaleSeq f₀ f₁ r n (m + 1) ω) =
        fun ω ↦ (((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r) *
          (supMartingaleSeq f₀ f₁ r n m ω * lr f₀ f₁ (ω (n + m + 1))) := by
      ext ω
      exact supMartingaleSeq_succ r hn m ω
    rw [hfun, integral_const_mul, hprod_eq]
  have hc_le : ((n + m : ℕ) : ℝ) ^ r / ((n + (m + 1) : ℕ) : ℝ) ^ r ≤ 1 := by
    have hpos : (0 : ℝ) < ((n + (m + 1) : ℕ) : ℝ) ^ r := by
      have : (0 : ℝ) < ((n + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + (m + 1))
      exact Real.rpow_pos_of_pos this r
    rw [div_le_one hpos]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : n + m ≤ n + (m + 1))) (by linarith)
  have hint_nn : 0 ≤ ∫ ω in s, supMartingaleSeq f₀ f₁ r n m ω ∂preChangeMeasure lam f₀ :=
    setIntegral_nonneg hs_amb fun ω _ ↦ supMartingaleSeq_nonneg hf₀_nn hf₁_nn r n m ω
  rw [hsucc_eq]
  exact mul_le_of_le_one_left hint_nn hc_le

private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : ℕ → Set Ω) {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g)
    (hE : ∀ n, μ.real (E n) ≤ g n) :
    μ.real (⋃ n, E n) ≤ ∑' n, g n := by
  have h1 : ∀ n, μ (E n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hE n)
  have h2 : μ (⋃ n, E n) ≤ ENNReal.ofReal (∑' n, g n) :=
    (measure_iUnion_le E).trans
      ((tsum_le_tsum h1).trans_eq (ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum).symm)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hg_nn))

/-- Anytime false-alarm bound for TVT-CuSum: for `1 < r` and `0 < δ_F < 1`, the pre-change
probability that `tvtCusumStoppingTime` ever fires is at most `δ_F`. -/
theorem tvtCusum_anytime_false_alarm_le {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {r δ_F : ℝ} (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (preChangeMeasure lam f₀).real {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤} ≤ δ_F := by
  have := isProbabilityMeasure_preChangeMeasure hf₀_lint
  let P₀ := preChangeMeasure lam f₀
  let l : ℝ := zetaReal r / δ_F
  have hl_pos : 0 < l := div_pos (zetaReal_pos hr) hδF0
  let N : Set (ℕ → 𝒳) := {ω | ∀ i, 0 < f₀ (ω i) ∧ 0 < f₁ (ω i)}
  have hN_ae : ∀ᵐ ω ∂P₀, ω ∈ N :=
    ae_forall_pos_preChangeMeasure hf₀_pos hf₁_pos
  have hNc_zero : P₀.real Nᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hN_ae
  let E : ℕ → Set (ℕ → 𝒳) := fun m ↦ {ω | ∃ k : ℕ, l ≤ supMartingaleSeq f₀ f₁ r (m + 1) k ω}
  have hsub : {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤} ⊆ (⋃ m : ℕ, E m) ∪ Nᶜ := by
    intro ω hω
    by_cases hωN : ω ∈ N
    · left
      rw [Set.mem_ofPred_eq, tvtCusumStoppingTime_ne_top_iff] at hω
      obtain ⟨n, hn1, hge⟩ := hω
      rw [tvtCusumStat_eq_sup'_sum_Icc f₀ f₁ hn1 ω] at hge
      obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn1)
        (fun k ↦ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i))
      rw [hsup] at hge
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      let m := j - 1
      let k := n - j
      have hjm : j = m + 1 := by omega
      have hjk : j + k = n := by omega
      have hthr_pos : 0 < tvtThreshold r δ_F n := tvtThreshold_pos hr hδF0 hδF1 hn1
      have harg_nn : 0 ≤ zetaReal r * ((n : ℝ) ^ r / δ_F) :=
        mul_nonneg (zetaReal_pos hr).le (by positivity)
      have harg_pos : 0 < zetaReal r * ((n : ℝ) ^ r / δ_F) := by
        rw [tvtThreshold_def, Real.log_pos_iff harg_nn] at hthr_pos
        exact zero_lt_one.trans hthr_pos
      have hexp_le := Real.exp_le_exp.mpr hge
      rw [tvtThreshold_def, Real.exp_log harg_pos, Real.exp_sum] at hexp_le
      have hprod_eq : (∏ i ∈ Finset.Icc j n, Real.exp (llr f₀ f₁ (ω i))) =
          ∏ i ∈ Finset.Icc j n, lr f₀ f₁ (ω i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        obtain ⟨hf0i, hf1i⟩ := hωN i
        rw [llr_apply, Real.exp_log (div_pos hf1i hf0i), lr_apply]
      have hnr_pos : 0 < (n : ℝ) ^ r := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact Real.rpow_pos_of_pos hn_pos r
      have hdiv_le : l ≤ supMartingaleSeq f₀ f₁ r (m + 1) k ω := by
        have hstep := div_le_div_of_nonneg_right hexp_le hnr_pos.le
        have hl_eq : l = (zetaReal r * ((n : ℝ) ^ r / δ_F)) / (n : ℝ) ^ r := by
          dsimp only [l]
          field_simp [hnr_pos.ne']
        rw [supMartingaleSeq_def, ← hjm, hjk, ← hprod_eq, one_div_mul_eq_div]
        exact hl_eq ▸ hstep
      exact Set.mem_iUnion.mpr ⟨m, ⟨k, hdiv_le⟩⟩
    · exact Or.inr hωN
  have hterm : ∀ m : ℕ, P₀.real (E m) ≤ (δ_F / zetaReal r) * (1 / ((m + 1 : ℕ) : ℝ) ^ r) := by
    intro m
    have hsm := supermartingale_supMartingaleSeq hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₀_lint hf₁_lint hr (Nat.succ_pos m)
    have hnn : ∀ k, 0 ≤ᵐ[P₀] supMartingaleSeq f₀ f₁ r (m + 1) k := fun k ↦
      Eventually.of_forall fun ω ↦ supMartingaleSeq_nonneg hf₀_nn hf₁_nn r (m + 1) k ω
    have hville := hsm.mul_measureReal_exists_ge_le hnn hl_pos.le
    rw [integral_supMartingaleSeq_zero hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₀_lint hf₁_lint r (m + 1)] at hville
    have hzeta_ne : zetaReal r ≠ 0 := (zetaReal_pos hr).ne'
    have h1 : P₀.real (E m) ≤ (1 / ((m + 1 : ℕ) : ℝ) ^ r) / l := by
      rwa [le_div_iff₀ hl_pos, mul_comm]
    refine h1.trans_eq ?_
    dsimp only [l]
    field_simp [hzeta_ne, hδF0.ne']
  have hsum : Summable (fun m : ℕ ↦ (δ_F / zetaReal r) * (1 / ((m + 1 : ℕ) : ℝ) ^ r)) :=
    (summable_one_div_nat_add_one_rpow.mpr hr).mul_left (δ_F / zetaReal r)
  have htsum : (∑' m : ℕ, (δ_F / zetaReal r) * (1 / ((m + 1 : ℕ) : ℝ) ^ r)) = δ_F := by
    rw [tsum_mul_left, ← zetaReal_def]
    have hzeta_ne : zetaReal r ≠ 0 := (zetaReal_pos hr).ne'
    field_simp [hzeta_ne]
  have hterm_nn : ∀ m : ℕ, 0 ≤ (δ_F / zetaReal r) * (1 / ((m + 1 : ℕ) : ℝ) ^ r) := fun _ ↦
    mul_nonneg (div_nonneg hδF0.le (zetaReal_pos hr).le) (by positivity)
  have hunion : P₀.real (⋃ m : ℕ, E m) ≤ δ_F :=
    (measureReal_iUnion_le_tsum P₀ E hterm_nn hsum hterm).trans_eq htsum
  have hmono : P₀.real {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤} ≤ P₀.real ((⋃ m, E m) ∪ Nᶜ) :=
    measureReal_mono hsub
  exact hmono.trans ((measureReal_union_le _ _).trans (by linarith))

/-- Finite-horizon false-alarm bound for TVT-CuSum: for every horizon `T : ℕ`, `1 < r`, and
`0 < δ_F < 1`, `ℙ_∞(τ_r ≤ T) ≤ δ_F`. -/
theorem tvtCusum_false_alarm_le {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (T : ℕ) {r δ_F : ℝ} (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (preChangeMeasure lam f₀).real {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (T : WithTop ℕ)} ≤
      δ_F := by
  have := isProbabilityMeasure_preChangeMeasure hf₀_lint
  have hsub : {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (T : WithTop ℕ)} ⊆
      {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≠ ⊤} := by
    intro ω hω htop
    rw [Set.mem_ofPred_eq, htop, natCast_withTop_eq_some T] at hω
    simp at hω
  exact (measureReal_mono hsub).trans
    (tvtCusum_anytime_false_alarm_le hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hr hδF0 hδF1)

end SupermartingaleAndFalseAlarm

section LatencyUpperBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- High-probability detection latency `d_r(T, δ_F, δ_D)` of the TVT-CuSum test. -/
noncomputable def tvtCusumLatency (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (r : ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ ∀ ν ∈ Finset.Icc 1 (T - d),
    (postChangeMeasure lam f₀ f₁ ν).real
      {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤ δ_D}

/-- Definitional formula for `tvtCusumLatency`. -/
theorem tvtCusumLatency_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (r : ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) :
    tvtCusumLatency lam f₀ f₁ r T δ_F δ_D =
      sInf {d : ℕ | 1 ≤ d ∧ ∀ ν ∈ Finset.Icc 1 (T - d),
        (postChangeMeasure lam f₀ f₁ ν).real
          {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤ δ_D} :=
  rfl

private lemma postChangeMeasure_tvtCusumStoppingTime_ge_le_add {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {r δ_F : ℝ} (hr : 1 < r) (hδF : 0 < δ_F)
    {T d ν : ℕ} (hd : 1 ≤ d) (hν : ν ∈ Finset.Icc 1 (T - d))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    (postChangeMeasure lam f₀ f₁ ν).real
      {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤
      (zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F)) ^ θ *
        Real.exp ((d : ℝ) * nullLLRCgf lam f₀ f₁ θ) := by
  let Pν := postChangeMeasure lam f₀ f₁ ν
  have := isProbabilityMeasure_postChangeMeasure hf₀_lint hf₁_lint ν
  have hν1 : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
  let m := ν + d - 1
  have hm1 : 1 ≤ m := by omega
  have hνm : ν ≤ m := by omega
  let g : 𝒳 → ℝ := fun x ↦ Real.log (f₀ x / f₁ x)
  have hg_meas : Measurable g := (hf₀_meas.div hf₁_meas).log
  let Y : ℕ → (ℕ → 𝒳) → ℝ := fun i ω ↦ g (ω i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hg_meas.comp (measurable_obs i)
  have hindep : iIndepFun Y Pν :=
    (iIndepFun_obs_postChangeMeasure hf₀_lint hf₁_lint ν).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hint_step : Integrable (fun x ↦ Real.exp (θ * g x)) (postStepMeasure lam f₁) :=
    integrable_exp_mul_log_postStepMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint (Set.Ioo_subset_Icc_self hθ)
  have hint_Y : ∀ i ∈ Finset.Icc ν m, Integrable (fun ω ↦ Real.exp (θ * Y i ω)) Pν := by
    intro i hi
    have hlaw := hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint (Finset.mem_Icc.mp hi).1
    have hstep := hint_step
    rw [← hlaw.map_eq] at hstep
    exact (integrable_map_measure (hg_meas.const_mul θ).exp.aestronglyMeasurable
      (measurable_obs i).aemeasurable).mp hstep
  have hcgf_Y : ∀ i ∈ Finset.Icc ν m, cgf (Y i) Pν θ = nullLLRCgf lam f₀ f₁ θ := by
    intro i hi
    have hlaw := hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint (Finset.mem_Icc.mp hi).1
    have hcomp : Y i = g ∘ obs i := rfl
    rw [hcomp, cgf, ← mgf_map (measurable_obs i).aemeasurable
      (hg_meas.const_mul θ).exp.aestronglyMeasurable, hlaw.map_eq, ← cgf, ← nullLLRCgf_def]
  have hint_sum : Integrable (fun ω ↦ Real.exp (θ * (∑ i ∈ Finset.Icc ν m, Y i) ω)) Pν :=
    hindep.integrable_exp_mul_sum hY_meas hint_Y
  have hcgf_sum : cgf (∑ i ∈ Finset.Icc ν m, Y i) Pν θ = (d : ℝ) * nullLLRCgf lam f₀ f₁ θ := by
    rw [hindep.cgf_sum hY_meas hint_Y]
    have hcongr : ∑ i ∈ Finset.Icc ν m, cgf (Y i) Pν θ =
        ∑ _ ∈ Finset.Icc ν m, nullLLRCgf lam f₀ f₁ θ :=
      Finset.sum_congr rfl fun i hi ↦ hcgf_Y i hi
    rw [hcongr, Finset.sum_const, Nat.card_Icc]
    have hcard : m + 1 - ν = d := by omega
    rw [hcard, nsmul_eq_mul]
  let ε : ℝ := - tvtThreshold r δ_F (ν + d)
  have hsub : {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ⊆
      {ω | ε ≤ (∑ i ∈ Finset.Icc ν m, Y i) ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, le_tvtCusumStoppingTime_iff (by omega : 1 ≤ ν + d)] at hω
    have hm_mem : m ∈ Finset.Icc 1 (ν + d - 1) := Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩
    have hlt := hω m hm_mem
    rw [tvtCusumStat_eq_sup'_sum_Icc f₀ f₁ hm1 ω] at hlt
    have hν_mem : ν ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hν1, hνm⟩
    have hle_stat := Finset.le_sup' (fun k ↦ ∑ i ∈ Finset.Icc k m, llr f₀ f₁ (ω i)) hν_mem
    have hthr_mono := tvtThreshold_mono hr hδF hm1 (by omega : m ≤ ν + d)
    have hsum_le : ∑ i ∈ Finset.Icc ν m, llr f₀ f₁ (ω i) ≤ tvtThreshold r δ_F (ν + d) :=
      hle_stat.trans (hlt.le.trans hthr_mono)
    have hneg : ε ≤ - ∑ i ∈ Finset.Icc ν m, llr f₀ f₁ (ω i) := neg_le_neg hsum_le
    have hneg_eq : (- ∑ i ∈ Finset.Icc ν m, llr f₀ f₁ (ω i)) = (∑ i ∈ Finset.Icc ν m, Y i) ω := by
      rw [Finset.sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Y, g]
      rw [llr_apply, ← Real.log_inv, inv_div]
    rwa [Set.mem_ofPred_eq, ← hneg_eq]
  have hchernoff := measure_ge_le_exp_cgf (μ := Pν) ε hθ.1.le hint_sum
  rw [hcgf_sum] at hchernoff
  have hA_pos : 0 < zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F) := by
    have hpos_nd : (0 : ℝ) < ((ν + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ν + d)
    exact mul_pos (zetaReal_pos hr) (div_pos (Real.rpow_pos_of_pos hpos_nd r) hδF)
  have hexp_eq : Real.exp (-θ * ε + (d : ℝ) * nullLLRCgf lam f₀ f₁ θ) =
      (zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F)) ^ θ *
        Real.exp ((d : ℝ) * nullLLRCgf lam f₀ f₁ θ) := by
    have h1 : -θ * ε = Real.log (zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F)) * θ := by
      dsimp only [ε]
      rw [tvtThreshold_def]
      ring
    rw [h1, Real.exp_add, ← Real.rpow_def_of_pos hA_pos]
  exact (measureReal_mono hsub).trans (hchernoff.trans_eq hexp_eq)

/-- Post-change detection-delay tail bound for TVT-CuSum: for `1 ≤ d`, `ν ∈ Finset.Icc 1 (T - d)`,
and `θ ∈ Set.Ioo 0 1`, `ℙ_ν(τ_r ≥ ν + d) ≤ (ζ(r) · T^r / δ_F)^θ · exp(d · Λ(θ))`. -/
theorem postChangeMeasure_tvtCusumStoppingTime_ge_le {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {r δ_F : ℝ} (hr : 1 < r) (hδF : 0 < δ_F)
    {T d ν : ℕ} (hd : 1 ≤ d) (hν : ν ∈ Finset.Icc 1 (T - d))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    (postChangeMeasure lam f₀ f₁ ν).real
      {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤
      (zetaReal r * ((T : ℝ) ^ r / δ_F)) ^ θ *
        Real.exp ((d : ℝ) * nullLLRCgf lam f₀ f₁ θ) := by
  have h1 := postChangeMeasure_tvtCusumStoppingTime_ge_le_add hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hr hδF hd hν hθ
  refine h1.trans ?_
  have hν1 : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
  have hνT : ν ≤ T - d := (Finset.mem_Icc.mp hν).2
  have hν_le : ν + d ≤ T := by omega
  have hrpow : ((ν + d : ℕ) : ℝ) ^ r ≤ (T : ℝ) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hν_le) (by linarith)
  have hbase : zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F) ≤ zetaReal r * ((T : ℝ) ^ r / δ_F) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow hδF.le) (zetaReal_pos hr).le
  have hbase_nn : 0 ≤ zetaReal r * (((ν + d : ℕ) : ℝ) ^ r / δ_F) :=
    mul_nonneg (zetaReal_pos hr).le (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase_nn hbase hθ.1.le) (Real.exp_pos _).le

/-- Real-valued Chernoff latency upper-bound expression for TVT-CuSum at tilt `θ`. -/
noncomputable def tvtCusumBoundReal (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (r : ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) (θ : ℝ) : ℝ :=
  (1 / |nullLLRCgf lam f₀ f₁ θ|) *
    (Real.log (1 / δ_D) + θ * Real.log (1 / δ_F) + r * θ * Real.log (T : ℝ) +
      θ * Real.log (zetaReal r))

/-- Definitional equation for `tvtCusumBoundReal`. -/
theorem tvtCusumBoundReal_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (r : ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) (θ : ℝ) :
    tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ =
      (1 / |nullLLRCgf lam f₀ f₁ θ|) *
        (Real.log (1 / δ_D) + θ * Real.log (1 / δ_F) + r * θ * Real.log (T : ℝ) +
          θ * Real.log (zetaReal r)) :=
  rfl

/-- Strict positivity of `tvtCusumBoundReal` for `1 ≤ T`, `1 < r`, `δ_F, δ_D, θ ∈ (0, 1)`, and
distinct densities `¬ (f₀ =ᵐ[lam] f₁)`. -/
theorem tvtCusumBoundReal_pos {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D θ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1) :
    0 < tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ := by
  rw [tvtCusumBoundReal_def]
  have hcgf_neg := nullLLRCgf_neg_of_mem_Ioo hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hθ
  have habs_pos : 0 < |nullLLRCgf lam f₀ f₁ θ| := abs_pos.mpr hcgf_neg.ne
  have hlogD : 0 < Real.log (1 / δ_D) := Real.log_pos (one_lt_one_div hδD.1 hδD.2)
  have hlogF : 0 < Real.log (1 / δ_F) := Real.log_pos (one_lt_one_div hδF.1 hδF.2)
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  have hlogZ : 0 < Real.log (zetaReal r) := Real.log_pos (one_lt_zetaReal hr)
  have hnum : 0 < Real.log (1 / δ_D) + θ * Real.log (1 / δ_F) + r * θ * Real.log (T : ℝ) +
      θ * Real.log (zetaReal r) := by
    have h1 : 0 < θ * Real.log (1 / δ_F) := mul_pos hθ.1 hlogF
    have h2 : 0 ≤ r * θ * Real.log (T : ℝ) := mul_nonneg (mul_nonneg (by linarith) hθ.1.le) hlogT
    have h3 : 0 < θ * Real.log (zetaReal r) := mul_pos hθ.1 hlogZ
    linarith
  exact mul_pos (div_pos zero_lt_one habs_pos) hnum

private lemma ceil_bound_mem_latency_set {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D θ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1) :
    Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ) ∈
      {d : ℕ | 1 ≤ d ∧ ∀ ν ∈ Finset.Icc 1 (T - d),
        (postChangeMeasure lam f₀ f₁ ν).real
          {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤ δ_D} := by
  let b := tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ
  let d := Nat.ceil b
  have hb_pos : 0 < b := tvtCusumBoundReal_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD hθ
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hb_pos)
  refine ⟨hd1, fun ν hν ↦ ?_⟩
  have htail := postChangeMeasure_tvtCusumStoppingTime_ge_le hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hr hδF.1 hd1 hν hθ
  have hcgf_neg := nullLLRCgf_neg_of_mem_Ioo hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hθ
  have habs_eq : |nullLLRCgf lam f₀ f₁ θ| = - nullLLRCgf lam f₀ f₁ θ := abs_of_neg hcgf_neg
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hTr_pos : 0 < (T : ℝ) ^ r := Real.rpow_pos_of_pos hT_pos r
  have hA_pos : 0 < zetaReal r * ((T : ℝ) ^ r / δ_F) :=
    mul_pos (zetaReal_pos hr) (div_pos hTr_pos hδF.1)
  have hlogA : Real.log (zetaReal r * ((T : ℝ) ^ r / δ_F)) =
      Real.log (zetaReal r) + r * Real.log (T : ℝ) - Real.log δ_F := by
    rw [Real.log_mul (zetaReal_pos hr).ne' (div_pos hTr_pos hδF.1).ne',
      Real.log_div hTr_pos.ne' hδF.1.ne', Real.log_rpow hT_pos]
    ring
  have hlog1D : Real.log (1 / δ_D) = - Real.log δ_D := by
    rw [one_div, Real.log_inv]
  have hlog1F : Real.log (1 / δ_F) = - Real.log δ_F := by
    rw [one_div, Real.log_inv]
  have hdiv : (1 / |nullLLRCgf lam f₀ f₁ θ|) * nullLLRCgf lam f₀ f₁ θ = -1 := by
    rw [habs_eq, one_div]
    field_simp [hcgf_neg.ne]
  have hb_mul : b * nullLLRCgf lam f₀ f₁ θ =
      -(Real.log (1 / δ_D) + θ * Real.log (1 / δ_F) + r * θ * Real.log (T : ℝ) +
        θ * Real.log (zetaReal r)) := by
    dsimp only [b]
    rw [tvtCusumBoundReal_def, mul_right_comm, hdiv]
    ring
  have hd_mul : (d : ℝ) * nullLLRCgf lam f₀ f₁ θ ≤ b * nullLLRCgf lam f₀ f₁ θ :=
    mul_le_mul_of_nonpos_right (Nat.le_ceil b) hcgf_neg.le
  have hexp_ident : (zetaReal r * ((T : ℝ) ^ r / δ_F)) ^ θ *
      Real.exp (b * nullLLRCgf lam f₀ f₁ θ) = δ_D := by
    rw [Real.rpow_def_of_pos hA_pos, ← Real.exp_add, hlogA, hb_mul, hlog1D, hlog1F]
    have hsum : (Real.log (zetaReal r) + r * Real.log (T : ℝ) - Real.log δ_F) * θ +
        -(-Real.log δ_D + θ * -Real.log δ_F + r * θ * Real.log (T : ℝ) +
          θ * Real.log (zetaReal r)) = Real.log δ_D := by ring
    rw [hsum, Real.exp_log hδD.1]
  refine htail.trans ?_
  calc (zetaReal r * ((T : ℝ) ^ r / δ_F)) ^ θ * Real.exp ((d : ℝ) * nullLLRCgf lam f₀ f₁ θ)
    _ ≤ (zetaReal r * ((T : ℝ) ^ r / δ_F)) ^ θ * Real.exp (b * nullLLRCgf lam f₀ f₁ θ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd_mul) (Real.rpow_nonneg hA_pos.le θ)
    _ = δ_D := hexp_ident

/-- Ceiling upper bound on the TVT-CuSum high-probability latency at any tilt `θ ∈ (0, 1)`. -/
theorem tvtCusumLatency_le_natCeil_bound {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D θ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1) :
    tvtCusumLatency lam f₀ f₁ r T δ_F δ_D ≤
      Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ) := by
  rw [tvtCusumLatency_def]
  exact Nat.sInf_le (ceil_bound_mem_latency_set hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD hθ)

/-- Nonemptiness of the feasible latency set defining `tvtCusumLatency`. -/
theorem tvtCusumLatency_nonempty {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    {d : ℕ | 1 ≤ d ∧ ∀ ν ∈ Finset.Icc 1 (T - d),
      (postChangeMeasure lam f₀ f₁ ν).real
        {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω} ≤ δ_D}.Nonempty :=
  ⟨Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D (1 / 2)),
    ceil_bound_mem_latency_set hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD ⟨by norm_num, by norm_num⟩⟩

/-- `1 ≤ tvtCusumLatency lam f₀ f₁ r T δ_F δ_D`. -/
theorem one_le_tvtCusumLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    1 ≤ tvtCusumLatency lam f₀ f₁ r T δ_F δ_D := by
  rw [tvtCusumLatency_def]
  exact (Nat.sInf_mem (tvtCusumLatency_nonempty hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD)).1

/-- The TVT-CuSum stopping rule achieves its latency `tvtCusumLatency` as an oblivious QCD
detector. -/
theorem isObliviousQCDFeasible_tvtCusumLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D) := by
  have hmem := Nat.sInf_mem (tvtCusumLatency_nonempty hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD)
  rw [← tvtCusumLatency_def] at hmem
  exact ⟨hmem.1, tvtCusumStoppingTime f₀ f₁ δ_F r,
    isStoppingTime_tvtCusumStoppingTime hf₀_meas hf₁_meas δ_F r,
    fun T' ↦ tvtCusum_false_alarm_le hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint T' hr hδF.1 hδF.2,
    hmem.2⟩

/-- The optimal causal latency `optLatency` is bounded above by `tvtCusumLatency`. -/
theorem optLatency_le_tvtCusumLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    optLatency lam f₀ f₁ T δ_F δ_D ≤ tvtCusumLatency lam f₀ f₁ r T δ_F δ_D :=
  optLatency_le_of_isQCDFeasible (isObliviousQCDFeasible_tvtCusumLatency hf₀_meas hf₁_meas
    hf₀_nn hf₁_nn hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD).isQCDFeasible

/-- The optimal horizon-oblivious latency `obliviousOptLatency` is bounded above by
`tvtCusumLatency`. -/
theorem obliviousOptLatency_le_tvtCusumLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    obliviousOptLatency lam f₀ f₁ T δ_F δ_D ≤ tvtCusumLatency lam f₀ f₁ r T δ_F δ_D :=
  obliviousOptLatency_le_of_isObliviousQCDFeasible (isObliviousQCDFeasible_tvtCusumLatency
    hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD)

/-- Infimum-of-ceilings upper bound on `tvtCusumLatency` over `θ ∈ (0, 1)`. -/
theorem tvtCusumLatency_le_iInf_ceil {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤
      ⨅ θ : Set.Ioo 0 1, ((Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ.1) : ℕ) : ℝ) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine le_ciInf fun θ ↦ Nat.cast_le.mpr ?_
  exact tvtCusumLatency_le_natCeil_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD θ.2

/-- Real infimum-plus-one upper bound on `tvtCusumLatency` over `θ ∈ (0, 1)`. -/
theorem tvtCusumLatency_le_iInf_add_one {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤
      (⨅ θ : Set.Ioo 0 1, tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ.1) + 1 := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun θ ↦ ?_
  have hb_pos := tvtCusumBoundReal_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD θ.2
  have h1 : (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤
      ((Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ.1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (tvtCusumLatency_le_natCeil_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT hr hδF hδD θ.2)
  have h2 := (Nat.ceil_lt_add_one hb_pos.le).le
  linarith

/-- Logarithmic latency scaling `d_r(T, δ_F, δ_D) ≤ B · log T` for all horizons `T ≥ 2`. -/
theorem tvtCusumLatency_le_const_mul_log {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    ∃ B > 0, ∀ T ≥ 2, (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤ B * Real.log (T : ℝ) := by
  let θ₀ : ℝ := 1 / 2
  have hθ₀ : θ₀ ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcgf_neg := nullLLRCgf_neg_of_mem_Ioo hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hθ₀
  let c₁ : ℝ := 1 / |nullLLRCgf lam f₀ f₁ θ₀|
  have hc₁ : 0 < c₁ := div_pos zero_lt_one (abs_pos.mpr hcgf_neg.ne)
  let c₀ : ℝ := Real.log (1 / δ_D) + θ₀ * Real.log (1 / δ_F) + θ₀ * Real.log (zetaReal r)
  have hc₀ : 0 < c₀ := by
    have hlogD : 0 < Real.log (1 / δ_D) := Real.log_pos (one_lt_one_div hδD.1 hδD.2)
    have hlogF : 0 < Real.log (1 / δ_F) := Real.log_pos (one_lt_one_div hδF.1 hδF.2)
    have hlogZ : 0 < Real.log (zetaReal r) := Real.log_pos (one_lt_zetaReal hr)
    have h1 : 0 < θ₀ * Real.log (1 / δ_F) := mul_pos hθ₀.1 hlogF
    have h2 : 0 < θ₀ * Real.log (zetaReal r) := mul_pos hθ₀.1 hlogZ
    dsimp only [c₀]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := c₁ * (c₀ / Real.log 2 + r * θ₀) + 1 / Real.log 2
  have hB : 0 < B := by
    have hrθ : 0 < r * θ₀ := mul_pos (by linarith) hθ₀.1
    have hdiv : 0 < c₀ / Real.log 2 := div_pos hc₀ hlog2
    have hinv : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
    exact add_pos (mul_pos hc₁ (add_pos hdiv hrθ)) hinv
  refine ⟨B, hB, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hb_pos := tvtCusumBoundReal_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT1 hr hδF hδD hθ₀
  have hceil : (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤
      tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ₀ + 1 := by
    have h1 : (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤
        ((Nat.ceil (tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ₀) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (tvtCusumLatency_le_natCeil_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT1 hr hδF hδD hθ₀)
    exact h1.trans (Nat.ceil_lt_add_one hb_pos.le).le
  have hlogT : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hT)
  have h1_le : 1 ≤ (1 / Real.log 2) * Real.log (T : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2, one_mul]
    exact hlogT
  have hc₀_le : c₀ ≤ (c₀ / Real.log 2) * Real.log (T : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogT hc₀.le
  have hb_eq : tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ₀ =
      c₁ * (c₀ + r * θ₀ * Real.log (T : ℝ)) := by
    rw [tvtCusumBoundReal_def]
    dsimp only [c₁, c₀]
    ring
  calc (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ)
    _ ≤ c₁ * (c₀ + r * θ₀ * Real.log (T : ℝ)) + 1 := by rwa [hb_eq] at hceil
    _ ≤ c₁ * ((c₀ / Real.log 2) * Real.log (T : ℝ) + r * θ₀ * Real.log (T : ℝ)) +
          (1 / Real.log 2) * Real.log (T : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hc₀_le _) hc₁.le) h1_le
    _ = B * Real.log (T : ℝ) := by
        dsimp only [B]
        ring

end LatencyUpperBound

end Papers.arxiv_2408_05817

end
