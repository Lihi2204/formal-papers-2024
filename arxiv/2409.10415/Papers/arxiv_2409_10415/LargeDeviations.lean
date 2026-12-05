module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_10415.HeightFunction
public import Papers.arxiv_2409_10415.QPochhammerAsymptotics
public import Papers.arxiv_2409_10415.RateFunction

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Compactness.Compact

/-!
# Large Deviation Principle and Laws of Large Numbers for the Mallows Height Function

This module formalizes Section 4.2 of Alexey Bufetov and Kailun Chen, *Local central limit theorem
for Mallows measure* (`arXiv:2409.10415v1`), establishing the pointwise logarithmic asymptotics,
the upper- and lower-tail large deviation principle, summability of height deviations, the weak
law of large numbers, and the strong law of large numbers for the single-point height function
$H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega)$ under $\mathcal{M}_N^{1 - \beta / N}$.

## Main declarations

* `Papers.arxiv_2409_10415.tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq`:
  pointwise logarithmic limit $\frac{1}{N} \log \mathcal{M}_N^{1 - \beta / N}
  (H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(w) = s_N) \to -a_\beta(x, y; \delta)$ for
  all $\delta \in [\max(x + y - 1, 0), \min(x, y)]$ and in-support $s_N / N \to \delta$.
* `Papers.arxiv_2409_10415.tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge`,
  `Papers.arxiv_2409_10415.tendsto_one_div_mul_log_mallowsMeasure_heightFun_le`,
  `Papers.arxiv_2409_10415.tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge_real`,
  `Papers.arxiv_2409_10415.tendsto_one_div_mul_log_mallowsMeasure_heightFun_le_real`:
  upper-tail large deviation limit on $(h_\beta(x, y), \min(x, y)]$ and lower-tail large deviation
  limit on $[\max(x + y - 1, 0), h_\beta(x, y))$, in both floored discrete-threshold and unfloored
  real-threshold forms.
* `Papers.arxiv_2409_10415.summable_mallowsMeasure_heightFun_deviation`,
  `Papers.arxiv_2409_10415.tendsto_mallowsMeasure_heightFun_deviation_zero`:
  summability of macroscopic deviation probabilities and the weak law of large numbers.
* `Papers.arxiv_2409_10415.ae_tendsto_heightFun_div_of_marginal`,
  `Papers.arxiv_2409_10415.mallowsClampedParam`,
  `Papers.arxiv_2409_10415.mallowsProductMeasure`,
  `Papers.arxiv_2409_10415.isProbabilityMeasure_mallowsProductMeasure`,
  `Papers.arxiv_2409_10415.ae_tendsto_heightFun_div_mallowsProductMeasure`:
  strong law of large numbers under arbitrary probability-space couplings with Mallows marginals
  and on the canonical infinite product probability space.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10415v1`):
* Theorem 4.4:
  `tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq`,
  `tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge`,
  `tendsto_one_div_mul_log_mallowsMeasure_heightFun_le`,
  `tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge_real`,
  `tendsto_one_div_mul_log_mallowsMeasure_heightFun_le_real`.
* Corollary 4.7 and `main.tex` line 577:
  `summable_mallowsMeasure_heightFun_deviation`,
  `ae_tendsto_heightFun_div_of_marginal`,
  `mallowsClampedParam`, `mallowsProductMeasure`,
  `isProbabilityMeasure_mallowsProductMeasure`,
  `ae_tendsto_heightFun_div_mallowsProductMeasure`.
* Remark 4.8 (`main.tex` line 585):
  `tendsto_mallowsMeasure_heightFun_deviation_zero`.
* Remark 4.10 (`main.tex` lines 606–610, $q$-Stirling formula):
  `integral_log_one_sub_exp_div`,
  `tendsto_log_qFactorial_div_factorial_scale`,
  `tendsto_log_qFactorial_div_factorial_exp_neg`,
  `paper_qStirling_scale_counterexample`.
* Concrete non-vacuity witness: `ldp_and_slln_nonvacuous`.

## Formalization Notes

In Remark 4.10 (`main.tex`, lines 608–610), the $q$-Stirling asymptotic expansion
$$\ln\!\left(\frac{[N]!_q}{N!}\right) =
N \int_0^1 \ln\!\left(\frac{1 - e^{-\beta x}}{\beta x}\right) dx +
\frac{\beta}{2} + \frac{1}{2}\ln\!\left(\frac{1 - e^{-\beta}}{\beta}\right) + R_N(\beta),
\quad R_N(\beta) \to 0$$
is quoted from Walters `[Wal15]` while stating `"where we use the scaling \eqref{eq:scale}"`
($q = 1 - \beta / N$). That constant term holds under Walters' exponential scaling
$q = e^{-\beta / N}$ (`tendsto_log_qFactorial_div_factorial_exp_neg`), whereas under
`main.tex`'s linear scaling $q = 1 - \beta / N$ the true constant term is
$\frac{\pi^2}{12} - \frac{1}{2}\mathrm{Li}_2(e^{-\beta}) + \frac{\beta}{2}\ln(1 - e^{-\beta}) +
\frac{1}{2}\ln\!\left(\frac{1 - e^{-\beta}}{\beta}\right)$
(`tendsto_log_qFactorial_div_factorial_scale`), so for every $\beta > 0$ the literal remainder
$R_N(\beta)$ converges to a strictly negative limit and fails to vanish
(`paper_qStirling_scale_counterexample`).
-/

public section

namespace Papers.arxiv_2409_10415

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### Pointwise Logarithmic Asymptotics of the Single-Point Height Distribution -/

section PointwiseHeightLimit

private lemma tendsto_floor_mul_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ (Nat.floor (c * N) : ℝ) / N) atTop (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : (Nat.floor (c * N) : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hgt : c * N - 1 < (Nat.floor (c * N) : ℝ) := by linarith [Nat.lt_floor_add_one (c * N)]
  have hnonpos : (Nat.floor (c * N) : ℝ) / N - c ≤ 0 := by
    rw [div_sub' hNpos.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
  dsimp only [Function.comp_apply]
  have h1 : -((Nat.floor (c * N) : ℝ) / N - c) = (c * N - (Nat.floor (c * N) : ℝ)) / N := by
    field_simp [hNpos.ne']; ring
  rw [h1]
  exact (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans_eq (one_div _)

private lemma tendsto_ceil_mul_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ (Nat.ceil (c * N) : ℝ) / N) atTop (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hge : c * N ≤ (Nat.ceil (c * N) : ℝ) := Nat.le_ceil (c * N)
  have hlt : (Nat.ceil (c * N) : ℝ) < c * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnonneg : 0 ≤ (Nat.ceil (c * N) : ℝ) / N - c := by
    rw [div_sub' hNpos.ne']
    exact div_nonneg (by linarith) hNpos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  dsimp only [Function.comp_apply]
  have h1 : (Nat.ceil (c * N) : ℝ) / N - c = ((Nat.ceil (c * N) : ℝ) - c * N) / N := by
    field_simp [hNpos.ne']
  rw [h1]
  exact (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans_eq (one_div _)

private lemma tendsto_mul_log_one_sub_div {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (1 - β / N)) atTop (𝓝 (-β)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hdom : Tendsto (fun N : ℕ ↦ β ^ 2 * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (β ^ 2)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have ht0 : 0 < β / (N : ℝ) := div_pos hβ hNpos
  have ht1 : β / (N : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos two_pos]; linarith
  have hcor := neg_log_one_sub_corollaries ht0 ht1
  have hdiff : (N : ℝ) * Real.log (1 - β / N) - -β =
      -(N : ℝ) * (-Real.log (1 - β / N) - β / N) := by
    field_simp [hNpos.ne']; ring
  rw [Real.norm_eq_abs, hdiff, neg_mul, abs_neg,
    abs_of_nonneg (mul_nonneg hNpos.le hcor.2.2.1)]
  calc
    (N : ℝ) * (-Real.log (1 - β / N) - β / N) ≤ (N : ℝ) * (β / N) ^ 2 :=
      mul_le_mul_of_nonneg_left hcor.2.2.2.1 hNpos.le
    _ = β ^ 2 * (N : ℝ)⁻¹ := by field_simp [hNpos.ne']

private lemma floor_mem_heightSupport {x y δ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Icc (max (x + y - 1) 0) (min x y)) (N : ℕ) :
    Nat.floor (x * N) + Nat.floor (y * N) ≤ N + Nat.floor (δ * N) ∧
      Nat.floor (δ * N) ≤ min (Nat.floor (x * N)) (Nat.floor (y * N)) := by
  have hmin : Nat.floor (δ * N) ≤ min (Nat.floor (x * N)) (Nat.floor (y * N)) := by
    refine le_min ?_ ?_
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (hδ.2.trans (min_le_left _ _))
        (Nat.cast_nonneg N))
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (hδ.2.trans (min_le_right _ _))
        (Nat.cast_nonneg N))
  refine ⟨?_, hmin⟩
  by_cases hle : Nat.floor (x * N) + Nat.floor (y * N) ≤ N
  · omega
  · push Not at hle
    let k : ℕ := Nat.floor (x * N) + Nat.floor (y * N) - N
    have hk_eq : Nat.floor (x * N) + Nat.floor (y * N) = N + k := by omega
    have hxN : (Nat.floor (x * N) : ℝ) ≤ x * N := Nat.floor_le (by positivity [hx.1])
    have hyN : (Nat.floor (y * N) : ℝ) ≤ y * N := Nat.floor_le (by positivity [hy.1])
    have hk_real : (N : ℝ) + (k : ℝ) ≤ x * N + y * N := by
      have hcast : (Nat.floor (x * N) : ℝ) + (Nat.floor (y * N) : ℝ) = (N : ℝ) + (k : ℝ) := by
        exact_mod_cast hk_eq
      linarith [hcast]
    have hk_le_δN : (k : ℝ) ≤ δ * N := by
      have hxy : x + y - 1 ≤ δ := (le_max_left _ _).trans hδ.1
      have hmul : (x + y - 1) * N ≤ δ * N :=
        mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg N)
      linarith
    have hk_fl : k ≤ Nat.floor (δ * N) := Nat.le_floor hk_le_δN
    omega

private lemma mallowsMeasure_real_heightFun_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N L K s : ℕ} (hL : L ≤ N) (hK : K ≤ N) (hsL : s ≤ L) (hsK : s ≤ K)
    (hLK : L + K ≤ N + s) :
    0 < (mallowsMeasure q N).real {w | heightFun L K w = s} := by
  rw [mallowsMeasure_real_heightFun_eq_qPochhammerInf hq0.le hq1 hL hK hsL hsK hLK]
  have hinf_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q ^ (m + 1)) q := fun m ↦
    qPochhammerInf_pos_of_Ico
      ⟨pow_nonneg hq0.le _, pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)⟩ ⟨hq0.le, hq1⟩
  have hinf_q : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_of_Ico ⟨hq0.le, hq1⟩ ⟨hq0.le, hq1⟩
  have hrem : N + s + 1 - K - L = (N + s - K - L) + 1 := by omega
  rw [hrem]
  have h1 := hinf_pos s
  have h2 := hinf_pos N
  have h3 := hinf_pos (K - s)
  have h4 := hinf_pos (L - s)
  have h5 := hinf_pos (N + s - K - L)
  have h6 := hinf_pos K
  have h7 := hinf_pos L
  have h8 := hinf_pos (N - K)
  have h9 := hinf_pos (N - L)
  positivity

/-- Pointwise first-order logarithmic limit for the single-point height distribution under the
Mallows measure $\mathcal{M}_N^{1 - \beta / N}$ across the full admissible interval
$[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq {β x y δ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Icc (max (x + y - 1) 0) (min x y)) {s : ℕ → ℕ}
    (hs_supp : ∀ᶠ N : ℕ in atTop,
      Nat.floor (x * N) + Nat.floor (y * N) ≤ N + s N ∧
        s N ≤ min (Nat.floor (x * N)) (Nat.floor (y * N)))
    (hs_lim : Tendsto (fun N : ℕ ↦ (s N : ℝ) / N) atTop (𝓝 δ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        Real.log ((mallowsMeasure (1 - β / N) N).real
          {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = s N}))
      atTop (𝓝 (-rateFun β x y δ)) := by
  let q : ℕ → ℝ := fun N ↦ 1 - β / N
  let L : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
  let K : ℕ → ℕ := fun N ↦ Nat.floor (y * N)
  have hδ0 : 0 ≤ δ := (le_max_right _ _).trans hδ.1
  have hδx : δ ≤ x := hδ.2.trans (min_le_left _ _)
  have hδy : δ ≤ y := hδ.2.trans (min_le_right _ _)
  have hδc : x + y - 1 ≤ δ := (le_max_left _ _).trans hδ.1
  have hδ1 : δ ≤ 1 := hδx.trans hx.2.le
  have hL_le : ∀ N : ℕ, L N ≤ N := fun N ↦
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2.le)
  have hK_le : ∀ N : ℕ, K N ≤ N := fun N ↦
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hy.2.le)
  have hL_lim : Tendsto (fun N : ℕ ↦ (L N : ℝ) / N) atTop (𝓝 x) :=
    tendsto_floor_mul_div hx.1.le
  have hK_lim : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 y) :=
    tendsto_floor_mul_div hy.1.le
  have hKs_lim : Tendsto (fun N : ℕ ↦ ((K N - s N : ℕ) : ℝ) / N) atTop (𝓝 (y - δ)) := by
    refine (hK_lim.sub hs_lim).congr' ?_
    filter_upwards [hs_supp] with N hN
    have hsK : s N ≤ K N := hN.2.trans (Nat.min_le_right _ _)
    rw [Nat.cast_sub hsK, sub_div]
  have hLs_lim : Tendsto (fun N : ℕ ↦ ((L N - s N : ℕ) : ℝ) / N) atTop (𝓝 (x - δ)) := by
    refine (hL_lim.sub hs_lim).congr' ?_
    filter_upwards [hs_supp] with N hN
    have hsL : s N ≤ L N := hN.2.trans (Nat.min_le_left _ _)
    rw [Nat.cast_sub hsL, sub_div]
  have hrem_lim : Tendsto (fun N : ℕ ↦ ((N + s N - K N - L N : ℕ) : ℝ) / N) atTop
      (𝓝 (1 - x - y + δ)) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (s N : ℝ) / N - (K N : ℝ) / N - (L N : ℝ) / N) atTop
        (𝓝 (1 - x - y + δ)) := by
      convert ((tendsto_const_nhds.add hs_lim).sub hK_lim).sub hL_lim using 2; ring
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hs_supp] with N hN1 hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hcast : ((N + s N - K N - L N : ℕ) : ℝ) = (N : ℝ) + s N - K N - L N := by
      have hLK : L N + K N ≤ N + s N := hN.1
      have hKL : K N + L N ≤ N + s N := by omega
      have heq : N + s N - K N - L N = (N + s N) - (K N + L N) := by omega
      rw [heq, Nat.cast_sub hKL, Nat.cast_add, Nat.cast_add]; ring
    rw [hcast]; field_simp [hNpos.ne']
  have hNK_lim : Tendsto (fun N : ℕ ↦ ((N - K N : ℕ) : ℝ) / N) atTop (𝓝 (1 - y)) := by
    refine (tendsto_const_nhds.sub hK_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [Nat.cast_sub (hK_le N), sub_div, div_self hNpos.ne']
  have hNL_lim : Tendsto (fun N : ℕ ↦ ((N - L N : ℕ) : ℝ) / N) atTop (𝓝 (1 - x)) := by
    refine (tendsto_const_nhds.sub hL_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [Nat.cast_sub (hL_le N), sub_div, div_self hNpos.ne']
  have hN_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) / N) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact (div_self (Nat.cast_pos.mpr hN1).ne').symm
  have ht0 : Tendsto (fun N : ℕ ↦
      (((K N - s N : ℕ) : ℝ) / N) * (((L N - s N : ℕ) : ℝ) / N) * ((N : ℝ) * Real.log (q N)))
      atTop (𝓝 ((y - δ) * (x - δ) * (-β))) :=
    (hKs_lim.mul hLs_lim).mul (tendsto_mul_log_one_sub_div hβ)
  have ht1 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ hδ0 hδ1 hs_lim
  have ht2 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ zero_le_one le_rfl hN_lim
  have ht3 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ
    (sub_nonneg.mpr hδy) (by linarith [hy.2]) hKs_lim
  have ht4 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ
    (sub_nonneg.mpr hδx) (by linarith [hx.2]) hLs_lim
  have ht5 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ
    (by linarith) (by linarith [hy.1]) hrem_lim
  have ht6 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ hy.1.le hy.2.le hK_lim
  have ht7 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ hx.1.le hx.2.le hL_lim
  have ht8 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ
    (by linarith [hy.2]) (by linarith [hy.1]) hNK_lim
  have ht9 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ
    (by linarith [hx.2]) (by linarith [hx.1]) hNL_lim
  have ht10 := tendsto_one_div_mul_log_qPochhammerInf_of_tendsto hβ le_rfl zero_le_one
    (m := fun _ ↦ 0) (by simp)
  have hsum := (((((((((ht0.add ht1).add ht2).add ht3).add ht4).add ht5).sub ht6).sub ht7).sub
    ht8).sub ht9).sub ht10
  have htarget :
      (y - δ) * (x - δ) * (-β) +
        -MultipleZeta.polylog 2 (Real.exp (-β * δ)) / β +
        -MultipleZeta.polylog 2 (Real.exp (-β * 1)) / β +
        -MultipleZeta.polylog 2 (Real.exp (-β * (y - δ))) / β +
        -MultipleZeta.polylog 2 (Real.exp (-β * (x - δ))) / β +
        -MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + δ))) / β -
        -MultipleZeta.polylog 2 (Real.exp (-β * y)) / β -
        -MultipleZeta.polylog 2 (Real.exp (-β * x)) / β -
        -MultipleZeta.polylog 2 (Real.exp (-β * (1 - y))) / β -
        -MultipleZeta.polylog 2 (Real.exp (-β * (1 - x))) / β -
        -MultipleZeta.polylog 2 (Real.exp (-β * 0)) / β = -rateFun β x y δ := by
    rw [mul_one, mul_zero, Real.exp_zero, MultipleZeta.polylog_two_one, rateFun_def]
    field_simp [hβ.ne']
    ring
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hs_supp] with N hN hsupp
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hq0 : 0 < q N := by dsimp only [q]; rw [sub_pos, div_lt_one hNpos]; linarith
  have hq1 : q N < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
  have hsL : s N ≤ L N := hsupp.2.trans (Nat.min_le_left _ _)
  have hsK : s N ≤ K N := hsupp.2.trans (Nat.min_le_right _ _)
  have hLK : L N + K N ≤ N + s N := hsupp.1
  rw [mallowsMeasure_real_heightFun_eq_qPochhammerInf hq0.le hq1 (hL_le N) (hK_le N)
    hsL hsK hLK]
  have hinf_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammerInf (q N ^ (m + 1)) (q N) := fun m ↦
    qPochhammerInf_pos_of_Ico
      ⟨pow_nonneg hq0.le _, pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)⟩ ⟨hq0.le, hq1⟩
  have hinf_q : 0 < TauCeti.qPochhammerInf (q N) (q N) :=
    qPochhammerInf_pos_of_Ico ⟨hq0.le, hq1⟩ ⟨hq0.le, hq1⟩
  have hrem_eq : N + s N + 1 - K N - L N = (N + s N - K N - L N) + 1 := by omega
  rw [hrem_eq]
  have hpow_pos : 0 < q N ^ ((K N - s N) * (L N - s N)) := pow_pos hq0 _
  have hnum_pos : 0 < TauCeti.qPochhammerInf (q N ^ (s N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (K N - s N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (L N - s N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (N + s N - K N - L N + 1)) (q N) := by
    have := hinf_pos (s N); have := hinf_pos N; have := hinf_pos (K N - s N)
    have := hinf_pos (L N - s N); have := hinf_pos (N + s N - K N - L N)
    positivity
  have hden_pos : 0 < TauCeti.qPochhammerInf (q N ^ (K N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (L N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (N - K N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N ^ (N - L N + 1)) (q N) *
      TauCeti.qPochhammerInf (q N) (q N) := by
    have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (N - K N)
    have := hinf_pos (N - L N)
    positivity
  rw [Real.log_div (mul_pos hpow_pos hnum_pos).ne' hden_pos.ne',
    Real.log_mul hpow_pos.ne' hnum_pos.ne', Real.log_pow,
    Real.log_mul (by
      have := hinf_pos (s N); have := hinf_pos N; have := hinf_pos (K N - s N)
      have := hinf_pos (L N - s N); positivity) (hinf_pos _).ne',
    Real.log_mul (by
      have := hinf_pos (s N); have := hinf_pos N; have := hinf_pos (K N - s N); positivity)
      (hinf_pos _).ne',
    Real.log_mul (mul_pos (hinf_pos _) (hinf_pos _)).ne' (hinf_pos _).ne',
    Real.log_mul (hinf_pos _).ne' (hinf_pos _).ne',
    Real.log_mul (by
      have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (N - K N)
      have := hinf_pos (N - L N); positivity) hinf_q.ne',
    Real.log_mul (by
      have := hinf_pos (K N); have := hinf_pos (L N); have := hinf_pos (N - K N); positivity)
      (hinf_pos _).ne',
    Real.log_mul (mul_pos (hinf_pos _) (hinf_pos _)).ne' (hinf_pos _).ne',
    Real.log_mul (hinf_pos _).ne' (hinf_pos _).ne']
  dsimp only [q, L, K]
  simp only [zero_add, pow_one, Nat.cast_mul]
  field_simp [hNpos.ne']
  ring

end PointwiseHeightLimit

/-! ### Upper- and Lower-Tail Large Deviation Principle -/

section LargeDeviationPrinciple

private lemma mallowsMeasure_real_heightFun_Icc_eq_sum {q : ℝ} (hq0 : 0 ≤ q)
    (N L K a b : ℕ) :
    (mallowsMeasure q N).real {w | a ≤ heightFun L K w ∧ heightFun L K w ≤ b} =
      ∑ s ∈ Finset.Icc a b, (mallowsMeasure q N).real {w | heightFun L K w = s} := by
  classical
  let A : Set (Equiv.Perm (Fin N)) := {w | a ≤ heightFun L K w ∧ heightFun L K w ≤ b}
  change (mallowsMeasure q N).real A = _
  rw [mallowsMeasure_real_set hq0 N A]
  have hmaps : ∀ w ∈ Finset.univ.filter (· ∈ A),
      heightFun L K w ∈ Finset.Icc a b := fun w hw ↦
    Finset.mem_Icc.mpr (mem_ofPred_eq.mp (Finset.mem_filter.mp hw).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mallowsMeasure_real_set hq0 N]
  congr 1
  ext w
  simp only [A, Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and]
  have hs' := Finset.mem_Icc.mp hs
  exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨by omega, hw⟩⟩

private lemma tendsto_inv_mul_log_add_one :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (N + 1 : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun N : ℕ ↦ Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) atTop (𝓝 0) :=
    hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) / N)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    field_simp [hNpos.ne']
  have hmul := hcomp.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hNpos.ne', (by positivity : (0 : ℝ) < N + 1).ne']

private lemma eventually_log_mallowsMeasure_heightFun_Icc_lt
    {β x y c₁ c₂ B r : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hc₁ : max (x + y - 1) 0 ≤ c₁) (hc₂ : c₂ ≤ min x y)
    (hB : ∀ γ ∈ Icc c₁ c₂, B ≤ rateFun β x y γ) (hr : -B < r)
    {a b : ℕ → ℕ}
    (hsupp : ∀ᶠ N : ℕ in atTop,
      Nat.floor (x * N) + Nat.floor (y * N) ≤ N + a N ∧ a N ≤ b N ∧
        b N ≤ min (Nat.floor (x * N)) (Nat.floor (y * N)))
    (ha_lim : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, c₁ - ε < (a N : ℝ) / N)
    (hb_lim : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (b N : ℝ) / N < c₂ + ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * Real.log ((mallowsMeasure (1 - β / N) N).real
        {w | a N ≤ heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ∧
          heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ≤ b N}) < r := by
  classical
  let q : ℕ → ℝ := fun N ↦ 1 - β / N
  let L : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
  let K : ℕ → ℕ := fun N ↦ Nat.floor (y * N)
  let p : ℕ → ℕ → ℝ := fun N s ↦
    (mallowsMeasure (q N) N).real {w | heightFun (L N) (K N) w = s}
  let sStar : ℕ → ℕ := fun N ↦
    if hab : a N ≤ b N then
      ((Finset.Icc (a N) (b N)).exists_max_image (p N) (Finset.nonempty_Icc.mpr hab)).choose
    else 0
  have hsStar_spec : ∀ N : ℕ, a N ≤ b N →
      sStar N ∈ Finset.Icc (a N) (b N) ∧ ∀ s ∈ Finset.Icc (a N) (b N), p N s ≤ p N (sStar N) := by
    intro N hab
    dsimp only [sStar]
    simp only [hab, ↓reduceDIte]
    exact ((Finset.Icc (a N) (b N)).exists_max_image (p N)
      (Finset.nonempty_Icc.mpr hab)).choose_spec
  let r' : ℝ := (-B + r) / 2
  have hr'1 : -B < r' := by dsimp only [r']; linarith
  have hr'2 : r' < r := by dsimp only [r']; linarith
  have hmax_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * Real.log (p N (sStar N)) < r' := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ N : ℕ in atTop,
        (1 ≤ N ∧ (L N + K N ≤ N + a N ∧ a N ≤ b N ∧ b N ≤ min (L N) (K N))) ∧
          r' ≤ (N : ℝ)⁻¹ * Real.log (p N (sStar N)) := by
      refine (hnot.and_eventually ((eventually_ge_atTop 1).and hsupp)).mono ?_
      intro N ⟨h1, h2⟩
      exact ⟨h2, not_lt.mp h1⟩
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hu_mem : ∀ k : ℕ, (sStar (φ k) : ℝ) / φ k ∈ Icc (0 : ℝ) 1 := by
      intro k
      rcases (hφ k).1 with ⟨hN1, _, hab, hb_min⟩
      have hNpos : (0 : ℝ) < φ k := Nat.cast_pos.mpr hN1
      have hs_le_b : sStar (φ k) ≤ b (φ k) := (Finset.mem_Icc.mp (hsStar_spec (φ k) hab).1).2
      have hL_le : L (φ k) ≤ φ k :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2.le)
      have hs_le_N : sStar (φ k) ≤ φ k :=
        (hs_le_b.trans (hb_min.trans (Nat.min_le_left _ _))).trans hL_le
      exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast hs_le_N)⟩
    obtain ⟨γ, _, ψ, hψ_mono, hγ_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem
    let τ : ℕ → ℕ := φ ∘ ψ
    have hτ_mono : StrictMono τ := hφ_mono.comp hψ_mono
    have hγ_c₁ : c₁ ≤ γ := by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (c₁ - γ) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hev_a : ∀ᶠ k : ℕ in atTop, c₁ - ε < (a (τ k) : ℝ) / τ k :=
        hτ_mono.tendsto_atTop.eventually (ha_lim ε hε)
      have hev_le : ∀ᶠ k : ℕ in atTop, c₁ - ε ≤ (sStar (τ k) : ℝ) / τ k := by
        filter_upwards [hev_a] with k hk
        rcases (hφ (ψ k)).1 with ⟨hN1, _, hab, _⟩
        have hNpos : (0 : ℝ) < τ k := Nat.cast_pos.mpr hN1
        have ha_le : a (τ k) ≤ sStar (τ k) := (Finset.mem_Icc.mp (hsStar_spec (τ k) hab).1).1
        exact hk.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha_le) hNpos.le)
      have hle_γ : c₁ - ε ≤ γ := ge_of_tendsto hγ_lim hev_le
      dsimp only [ε] at hle_γ
      linarith
    have hγ_c₂ : γ ≤ c₂ := by
      by_contra hgt
      push Not at hgt
      let ε : ℝ := (γ - c₂) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hev_b : ∀ᶠ k : ℕ in atTop, (b (τ k) : ℝ) / τ k < c₂ + ε :=
        hτ_mono.tendsto_atTop.eventually (hb_lim ε hε)
      have hev_le : ∀ᶠ k : ℕ in atTop, (sStar (τ k) : ℝ) / τ k ≤ c₂ + ε := by
        filter_upwards [hev_b] with k hk
        rcases (hφ (ψ k)).1 with ⟨hN1, _, hab, _⟩
        have hNpos : (0 : ℝ) < τ k := Nat.cast_pos.mpr hN1
        have hs_le : sStar (τ k) ≤ b (τ k) := (Finset.mem_Icc.mp (hsStar_spec (τ k) hab).1).2
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hs_le) hNpos.le).trans hk.le
      have hγ_le : γ ≤ c₂ + ε := le_of_tendsto hγ_lim hev_le
      dsimp only [ε] at hγ_le
      linarith
    have hγ_dom : γ ∈ Icc (max (x + y - 1) 0) (min x y) := ⟨hc₁.trans hγ_c₁, hγ_c₂.trans hc₂⟩
    let sTilde : ℕ → ℕ := fun N ↦ if N ∈ range τ then sStar N else Nat.floor (γ * N)
    have hsTilde_supp : ∀ N : ℕ,
        L N + K N ≤ N + sTilde N ∧ sTilde N ≤ min (L N) (K N) := by
      intro N
      dsimp only [sTilde]
      split_ifs with hmem
      · rcases hmem with ⟨k, rfl⟩
        rcases (hφ (ψ k)).1 with ⟨_, hLK, hab, hb_min⟩
        have hIcc := Finset.mem_Icc.mp (hsStar_spec (φ (ψ k)) hab).1
        dsimp only [τ, Function.comp_apply] at hIcc ⊢
        exact ⟨by omega, hIcc.2.trans hb_min⟩
      · exact floor_mem_heightSupport hx hy hγ_dom N
    have hsTilde_lim : Tendsto (fun N : ℕ ↦ (sTilde N : ℝ) / N) atTop (𝓝 γ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hγ_lim ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
        (tendsto_floor_mul_div ((le_max_right _ _).trans hγ_dom.1)) ε hε
      refine ⟨max (τ K₀ + 1) N₁, fun N hN ↦ ?_⟩
      dsimp only [sTilde]
      split_ifs with hmem
      · rcases hmem with ⟨k, rfl⟩
        have hlt_τ : τ K₀ < τ k := by
          have := (le_max_left _ _).trans hN
          omega
        exact hK₀ k (hτ_mono.lt_iff_lt.mp hlt_τ).le
      · exact hN₁ N ((le_max_right _ _).trans hN)
    have hpt := (tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq hβ hx hy hγ_dom
      (Filter.Eventually.of_forall hsTilde_supp) hsTilde_lim).comp hτ_mono.tendsto_atTop
    have hpt_eq : Tendsto (fun k : ℕ ↦ (τ k : ℝ)⁻¹ * Real.log (p (τ k) (sStar (τ k))))
        atTop (𝓝 (-rateFun β x y γ)) := by
      refine hpt.congr fun k ↦ ?_
      dsimp only [Function.comp_apply, sTilde, p, q, L, K]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨k, rfl⟩).elim]
    have hr'_le : r' ≤ -rateFun β x y γ :=
      ge_of_tendsto' hpt_eq fun k ↦ (hφ (ψ k)).2
    have hB_le : B ≤ rateFun β x y γ := hB γ ⟨hγ_c₁, hγ_c₂⟩
    linarith
  have hlogN : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * Real.log (N + 1 : ℝ) < r - r' :=
    tendsto_inv_mul_log_add_one.eventually (Iio_mem_nhds (sub_pos.mpr hr'2))
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hsupp, hmax_ev, hlogN]
    with N hN hsuppN hmaxN hlogNN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hq0 : 0 < q N := by dsimp only [q]; rw [sub_pos, div_lt_one hNpos]; linarith
  have hq1 : q N < 1 := by dsimp only [q]; rw [sub_lt_self_iff]; positivity
  rcases hsuppN with ⟨hLK_a, hab, hb_min⟩
  obtain ⟨hs_mem, hs_max⟩ := hsStar_spec N hab
  have hs_Icc := Finset.mem_Icc.mp hs_mem
  have hL_le : L N ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2.le)
  have hK_le : K N ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hy.2.le)
  have hLK_a' : L N + K N ≤ N + a N := hLK_a
  have hp_pos : 0 < p N (sStar N) :=
    mallowsMeasure_real_heightFun_pos hq0 hq1 hL_le hK_le
      ((hs_Icc.2.trans hb_min).trans (Nat.min_le_left _ _))
      ((hs_Icc.2.trans hb_min).trans (Nat.min_le_right _ _)) (by linarith [hs_Icc.1])
  rw [mallowsMeasure_real_heightFun_Icc_eq_sum hq0.le N (L N) (K N) (a N) (b N)]
  have hsum_pos : 0 < ∑ s ∈ Finset.Icc (a N) (b N), p N s :=
    lt_of_lt_of_le hp_pos (Finset.single_le_sum (f := p N)
      (fun s _ ↦ measureReal_nonneg) hs_mem)
  have hcard_le : ((Finset.Icc (a N) (b N)).card : ℝ) ≤ (N + 1 : ℝ) := by
    have hb_le_N : b N ≤ N := (hb_min.trans (Nat.min_le_left _ _)).trans hL_le
    have hcard_nat : (Finset.Icc (a N) (b N)).card ≤ N + 1 := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast hcard_nat
  have hsum_le : (∑ s ∈ Finset.Icc (a N) (b N), p N s) ≤ (N + 1 : ℝ) * p N (sStar N) := by
    calc
      (∑ s ∈ Finset.Icc (a N) (b N), p N s)
          ≤ ∑ s ∈ Finset.Icc (a N) (b N), p N (sStar N) := Finset.sum_le_sum hs_max
      _ = ((Finset.Icc (a N) (b N)).card : ℝ) * p N (sStar N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N + 1 : ℝ) * p N (sStar N) :=
          mul_le_mul_of_nonneg_right hcard_le hp_pos.le
  have hlog_le : Real.log (∑ s ∈ Finset.Icc (a N) (b N), p N s) ≤
      Real.log (N + 1 : ℝ) + Real.log (p N (sStar N)) :=
    (Real.log_le_log hsum_pos hsum_le).trans_eq
      (Real.log_mul (by positivity) hp_pos.ne')
  have hmul_le : (N : ℝ)⁻¹ * Real.log (∑ s ∈ Finset.Icc (a N) (b N), p N s) ≤
      (N : ℝ)⁻¹ * Real.log (N + 1 : ℝ) + (N : ℝ)⁻¹ * Real.log (p N (sStar N)) :=
    (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hNpos.le)).trans_eq (mul_add _ _ _)
  linarith

private lemma mallowsScale_bounds {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : max 1 (Nat.ceil (2 * β)) ≤ N) :
    (0 : ℝ) < N ∧ 0 < 1 - β / (N : ℝ) ∧ 1 - β / (N : ℝ) < 1 ∧
      IsProbabilityMeasure (mallowsMeasure (1 - β / N) N) := by
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hq0 : 0 < 1 - β / (N : ℝ) := by rw [sub_pos, div_lt_one hNpos]; linarith
  have hq1 : 1 - β / (N : ℝ) < 1 := by rw [sub_lt_self_iff]; positivity
  exact ⟨hNpos, hq0, hq1, isProbabilityMeasure_mallowsMeasure hq0.le hq1 N⟩

private lemma log_mallowsMeasure_heightFun_eq_le_of_subset {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) {N s : ℕ}
    (hN : max 1 (Nat.ceil (2 * β)) ≤ N)
    (hsupp : Nat.floor (x * N) + Nat.floor (y * N) ≤ N + s ∧
      s ≤ min (Nat.floor (x * N)) (Nat.floor (y * N)))
    {S : Set (Equiv.Perm (Fin N))}
    (hsub : {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = s} ⊆ S) :
    0 < (mallowsMeasure (1 - β / N) N).real S ∧
      (N : ℝ)⁻¹ * Real.log ((mallowsMeasure (1 - β / N) N).real
        {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = s}) ≤
        (N : ℝ)⁻¹ * Real.log ((mallowsMeasure (1 - β / N) N).real S) := by
  obtain ⟨hNpos, hq0, hq1, hprob⟩ := mallowsScale_bounds hβ hN
  have hL_le : Nat.floor (x * N) ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2.le)
  have hK_le : Nat.floor (y * N) ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hy.2.le)
  have hp_pos : 0 < (mallowsMeasure (1 - β / N) N).real
      {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w = s} :=
    mallowsMeasure_real_heightFun_pos hq0 hq1 hL_le hK_le
      (hsupp.2.trans (Nat.min_le_left _ _))
      (hsupp.2.trans (Nat.min_le_right _ _)) hsupp.1
  have hmono := measureReal_mono (μ := mallowsMeasure (1 - β / N) N) hsub
  exact ⟨hp_pos.trans_le hmono,
    mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hmono) (inv_nonneg.mpr hNpos.le)⟩

/-- Upper-tail large deviation principle for the single-point height function under
$\mathcal{M}_N^{1 - \beta / N}$ on the full half-closed interval $(h_\beta(x, y), \min(x, y)]$:
$$\lim_{N \to \infty} \frac{1}{N} \log \mathcal{M}_N^{1 - \beta / N}\bigl(\lfloor \delta N \rfloor
\le H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega)\bigr) = -a_\beta(x, y; \delta).$$ -/
theorem tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge {β x y δ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioc (heightLimit β x y) (min x y)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        Real.log ((mallowsMeasure (1 - β / N) N).real
          {w | Nat.floor (δ * N) ≤ heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w}))
      atTop (𝓝 (-rateFun β x y δ)) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hδ_dom : δ ∈ Icc (max (x + y - 1) 0) (min x y) := ⟨(hh.1.trans hδ.1).le, hδ.2⟩
  let s₀ : ℕ → ℕ := fun N ↦ Nat.floor (δ * N)
  let L : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
  let K : ℕ → ℕ := fun N ↦ Nat.floor (y * N)
  have hs₀_supp : ∀ N : ℕ, L N + K N ≤ N + s₀ N ∧ s₀ N ≤ min (L N) (K N) :=
    floor_mem_heightSupport hx hy hδ_dom
  have hpt := tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq hβ hx hy hδ_dom
    (Filter.Eventually.of_forall hs₀_supp)
    (tendsto_floor_mul_div ((le_max_right _ _).trans hδ_dom.1))
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))),
      hpt.eventually (Ioi_mem_nhds hr)] with N hN hgt
    exact hgt.trans_le (log_mallowsMeasure_heightFun_eq_le_of_subset hβ hx hy hN (hs₀_supp N)
      fun _ hw ↦ le_of_eq (mem_ofPred_eq.mp hw).symm).2
  · have hset_eq : ∀ N : ℕ,
        ({w : Equiv.Perm (Fin N) |
            Nat.floor (δ * N) ≤ heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w} : Set _) =
          {w | s₀ N ≤ heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ∧
            heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ≤ min (L N) (K N)} := by
      intro N; ext w
      simp only [s₀, L, K, mem_ofPred_eq]
      exact ⟨fun hw ↦ ⟨hw, le_min (heightFun_le_left _ _ w)
        (heightFun_le_right _ _ w)⟩, fun hw ↦ hw.1⟩
    simp_rw [hset_eq]
    refine eventually_log_mallowsMeasure_heightFun_Icc_lt hβ hx hy hδ_dom.1 le_rfl
      (fun γ hγ ↦ (strictMonoOn_rateFun_right hβ hx hy).monotoneOn
        ⟨hδ.1.le, hδ.2⟩ ⟨hδ.1.le.trans hγ.1, hγ.2⟩ hγ.1) hr
      (Filter.Eventually.of_forall fun N ↦ ⟨(hs₀_supp N).1, (hs₀_supp N).2, le_rfl⟩)
      (fun ε hε ↦ (tendsto_floor_mul_div ((le_max_right _ _).trans hδ_dom.1)).eventually
        (Ioi_mem_nhds (by linarith)))
      (fun ε hε ↦ ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hmin_le : ((min (L N) (K N) : ℕ) : ℝ) ≤ min x y * N := by
      rw [Nat.cast_min, min_mul_of_nonneg _ _ (Nat.cast_nonneg N)]
      exact min_le_min (Nat.floor_le (by positivity [hx.1]))
        (Nat.floor_le (by positivity [hy.1]))
    exact ((div_le_iff₀ hNpos).mpr hmin_le).trans_lt (by linarith)

/-- Lower-tail large deviation principle for the single-point height function under
$\mathcal{M}_N^{1 - \beta / N}$ on the full half-closed interval
$[\max(x + y - 1, 0), h_\beta(x, y))$:
$$\lim_{N \to \infty} \frac{1}{N} \log \mathcal{M}_N^{1 - \beta / N}
\bigl(H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega) \le \lfloor \delta N \rfloor\bigr)
= -a_\beta(x, y; \delta).$$ -/
theorem tendsto_one_div_mul_log_mallowsMeasure_heightFun_le {β x y δ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ico (max (x + y - 1) 0) (heightLimit β x y)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        Real.log ((mallowsMeasure (1 - β / N) N).real
          {w | heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ≤ Nat.floor (δ * N)}))
      atTop (𝓝 (-rateFun β x y δ)) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hδ_dom : δ ∈ Icc (max (x + y - 1) 0) (min x y) := ⟨hδ.1, (hδ.2.trans hh.2).le⟩
  let s₀ : ℕ → ℕ := fun N ↦ Nat.floor (δ * N)
  let L : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
  let K : ℕ → ℕ := fun N ↦ Nat.floor (y * N)
  have hs₀_supp : ∀ N : ℕ, L N + K N ≤ N + s₀ N ∧ s₀ N ≤ min (L N) (K N) :=
    floor_mem_heightSupport hx hy hδ_dom
  have hpt := tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq hβ hx hy hδ_dom
    (Filter.Eventually.of_forall hs₀_supp)
    (tendsto_floor_mul_div ((le_max_right _ _).trans hδ_dom.1))
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))),
      hpt.eventually (Ioi_mem_nhds hr)] with N hN hgt
    exact hgt.trans_le (log_mallowsMeasure_heightFun_eq_le_of_subset hβ hx hy hN (hs₀_supp N)
      fun _ hw ↦ le_of_eq (mem_ofPred_eq.mp hw)).2
  · have hset_eq : ∀ N : ℕ,
        ({w : Equiv.Perm (Fin N) |
            heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ≤ Nat.floor (δ * N)} : Set _) =
          {w | L N + K N - N ≤ heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ∧
            heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w ≤ s₀ N} := by
      intro N; ext w
      have hL_le : L N ≤ N :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2.le)
      have hK_le : K N ≤ N :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) hy.2.le)
      simp only [s₀, mem_ofPred_eq]
      exact ⟨fun hw ↦ ⟨le_heightFun hL_le hK_le w, hw⟩, fun hw ↦ hw.2⟩
    simp_rw [hset_eq]
    refine eventually_log_mallowsMeasure_heightFun_Icc_lt hβ hx hy le_rfl hδ_dom.2
      (fun γ hγ ↦ (strictAntiOn_rateFun_left hβ hx hy).antitoneOn
        ⟨hγ.1, hγ.2.trans hδ.2.le⟩ ⟨hδ.1, hδ.2.le⟩ hγ.2) hr
      (Filter.Eventually.of_forall fun N ↦ by
        have hs := hs₀_supp N
        dsimp only [L, K] at hs ⊢
        exact ⟨by omega, by omega, hs.2⟩)
      (fun ε hε ↦ ?_)
      (fun ε hε ↦ ?_)
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (3 / ε)))] with N hN
      have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
      have hεN : 3 / ε ≤ (N : ℝ) :=
        (Nat.le_ceil (3 / ε)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hnonneg : 0 ≤ ((L N + K N - N : ℕ) : ℝ) / N :=
        div_nonneg (Nat.cast_nonneg _) hNpos.le
      have h2_lt : 2 / (N : ℝ) < ε := by
        rw [div_lt_iff₀ hNpos]
        have : 3 ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hεN
        linarith
      have hxy_lt : x + y - 1 - ε < ((L N + K N - N : ℕ) : ℝ) / N := by
        have h1 : (L N : ℝ) + (K N : ℝ) ≤ (N : ℝ) + ((L N + K N - N : ℕ) : ℝ) := by
          exact_mod_cast (show L N + K N ≤ N + (L N + K N - N) by omega)
        have hxN : x * N - 1 < (L N : ℝ) := by linarith [Nat.lt_floor_add_one (x * N)]
        have hyN : y * N - 1 < (K N : ℝ) := by linarith [Nat.lt_floor_add_one (y * N)]
        have hnum : (x + y - 1) * N - 2 < ((L N + K N - N : ℕ) : ℝ) := by linarith
        have hdiv : x + y - 1 - 2 / N < ((L N + K N - N : ℕ) : ℝ) / N := by
          calc
            x + y - 1 - 2 / N = ((x + y - 1) * N - 2) / N := by field_simp [hNpos.ne']
            _ < ((L N + K N - N : ℕ) : ℝ) / N := div_lt_div_of_pos_right hnum hNpos
        linarith
      rcases le_total (x + y - 1) 0 with hle | hge
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hge]; exact hxy_lt
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hfl : (s₀ N : ℝ) ≤ δ * N :=
        Nat.floor_le (mul_nonneg ((le_max_right _ _).trans hδ.1) hNpos.le)
      exact ((div_le_iff₀ hNpos).mpr hfl).trans_lt (by linarith)

/-- Unfloored real-threshold upper-tail large deviation principle on the open interval
$(h_\beta(x, y), \min(x, y))$:
$$\lim_{N \to \infty} \frac{1}{N} \log \mathcal{M}_N^{1 - \beta / N}\bigl(\delta N
\le H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega)\bigr) = -a_\beta(x, y; \delta).$$ -/
theorem tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge_real {β x y δ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (heightLimit β x y) (min x y)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        Real.log ((mallowsMeasure (1 - β / N) N).real
          {w | δ * N ≤ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ)}))
      atTop (𝓝 (-rateFun β x y δ)) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hδ_dom : δ ∈ Icc (max (x + y - 1) 0) (min x y) := ⟨(hh.1.trans hδ.1).le, hδ.2.le⟩
  have hδ0 : 0 ≤ δ := (le_max_right _ _).trans hδ_dom.1
  let sCeil : ℕ → ℕ := fun N ↦ Nat.ceil (δ * N)
  let L : ℕ → ℕ := fun N ↦ Nat.floor (x * N)
  let K : ℕ → ℕ := fun N ↦ Nat.floor (y * N)
  have hgap : 0 < min x y - δ := sub_pos.mpr hδ.2
  have hsCeil_supp : ∀ᶠ N : ℕ in atTop,
      L N + K N ≤ N + sCeil N ∧ sCeil N ≤ min (L N) (K N) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (3 / (min x y - δ)))] with N hN
    have hfl_supp := floor_mem_heightSupport hx hy hδ_dom N
    have hfl_le_ceil : Nat.floor (δ * N) ≤ sCeil N :=
      Nat.floor_le_ceil (δ * N)
    have hgapN : 3 / (min x y - δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h3 : 3 ≤ (N : ℝ) * (min x y - δ) := (div_le_iff₀ hgap).mp hgapN
    have hceil_lt : (sCeil N : ℝ) < δ * N + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx_gt : x * N - 1 < (L N : ℝ) := by linarith [Nat.lt_floor_add_one (x * N)]
    have hy_gt : y * N - 1 < (K N : ℝ) := by linarith [Nat.lt_floor_add_one (y * N)]
    have hL_lt : (sCeil N : ℝ) < (L N : ℝ) + 1 := by
      have : min x y * N ≤ x * N :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
      linarith
    have hK_lt : (sCeil N : ℝ) < (K N : ℝ) + 1 := by
      have : min x y * N ≤ y * N :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)
      linarith
    have hsL : sCeil N < L N + 1 := by exact_mod_cast hL_lt
    have hsK : sCeil N < K N + 1 := by exact_mod_cast hK_lt
    dsimp only [L, K] at hsL hsK ⊢
    exact ⟨le_trans hfl_supp.1 (Nat.add_le_add_left hfl_le_ceil N), le_min (by omega) (by omega)⟩
  have hlow := tendsto_one_div_mul_log_mallowsMeasure_heightFun_eq hβ hx hy hδ_dom hsCeil_supp
    (tendsto_ceil_mul_div hδ0)
  have hhigh := tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge hβ hx hy ⟨hδ.1, hδ.2.le⟩
  have hsub_ceil : ∀ N : ℕ,
      ({w : Equiv.Perm (Fin N) | heightFun (L N) (K N) w = sCeil N} : Set _) ⊆
        {w | δ * N ≤ (heightFun (L N) (K N) w : ℝ)} := fun N w hw ↦ by
    have heq : (Nat.ceil (δ * N) : ℝ) = (heightFun (L N) (K N) w : ℝ) := by
      exact_mod_cast (mem_ofPred_eq.mp hw).symm
    exact (Nat.le_ceil (δ * N)).trans_eq heq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hsCeil_supp]
      with N hN hsupp
    exact (log_mallowsMeasure_heightFun_eq_le_of_subset hβ hx hy hN hsupp (hsub_ceil N)).2
  · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β))), hsCeil_supp]
      with N hN hsupp
    obtain ⟨hNpos, _, _, hprob⟩ := mallowsScale_bounds hβ hN
    have hpos_mid :=
      (log_mallowsMeasure_heightFun_eq_le_of_subset hβ hx hy hN hsupp (hsub_ceil N)).1
    have hmono : (mallowsMeasure (1 - β / N) N).real
        {w | δ * N ≤ (heightFun (L N) (K N) w : ℝ)} ≤
        (mallowsMeasure (1 - β / N) N).real
        {w | Nat.floor (δ * N) ≤ heightFun (L N) (K N) w} :=
      measureReal_mono fun _ hw ↦ Nat.floor_le_of_le (mem_ofPred_eq.mp hw)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_mid hmono) (inv_nonneg.mpr hNpos.le)

/-- Unfloored real-threshold lower-tail large deviation principle on the open interval
$(\max(x + y - 1, 0), h_\beta(x, y))$:
$$\lim_{N \to \infty} \frac{1}{N} \log \mathcal{M}_N^{1 - \beta / N}
\bigl(H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega) \le \delta N\bigr)
= -a_\beta(x, y; \delta).$$ -/
theorem tendsto_one_div_mul_log_mallowsMeasure_heightFun_le_real {β x y δ : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (heightLimit β x y)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        Real.log ((mallowsMeasure (1 - β / N) N).real
          {w | (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) ≤ δ * N}))
      atTop (𝓝 (-rateFun β x y δ)) := by
  have hδ0 : 0 ≤ δ := (le_max_right _ _).trans hδ.1.le
  refine (tendsto_one_div_mul_log_mallowsMeasure_heightFun_le hβ hx hy ⟨hδ.1.le, hδ.2⟩).congr
    fun N ↦ ?_
  congr 3
  ext w
  simp only [mem_ofPred_eq]
  exact Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N))

end LargeDeviationPrinciple

/-! ### Deviation Summability, Weak Law, and Strong Law of Large Numbers -/

section LawOfLargeNumbers

private lemma summable_of_eventually_nonneg_of_tendsto_log_neg {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hnonneg : ∀ᶠ N in atTop, 0 ≤ u N)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (u N)) atTop (𝓝 (-c))) :
    Summable u := by
  have hr_pos : 0 < Real.exp (-(c / 2)) := Real.exp_pos _
  have hr_lt1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun N : ℕ ↦ (Real.exp (-(c / 2))) ^ N) :=
    summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hev_lt : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * Real.log (u N) < -(c / 2) :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  have hev_le : ∀ᶠ N : ℕ in atTop, 0 ≤ u N ∧ u N ≤ (Real.exp (-(c / 2))) ^ N := by
    filter_upwards [eventually_ge_atTop 1, hnonneg, hev_lt] with N hN1 hu0 hlt
    refine ⟨hu0, ?_⟩
    rcases eq_or_lt_of_le hu0 with h0 | hu_pos
    · rw [← h0]; positivity
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hlog : Real.log (u N) < -(c / 2) * N := by
        have := mul_lt_mul_of_pos_left hlt hNpos
        rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_comm (N : ℝ)] at this
      calc
        u N = Real.exp (Real.log (u N)) := (Real.exp_log hu_pos).symm
        _ ≤ Real.exp (-(c / 2) * N) := Real.exp_le_exp.mpr hlog.le
        _ = (Real.exp (-(c / 2))) ^ N := by rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_le
  rw [← summable_nat_add_iff N₀]
  exact Summable.of_nonneg_of_le (fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1)
    (fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2)
    ((summable_nat_add_iff N₀).mpr hgeom)

/-- Summability over $N \in \mathbb{N}$ of the macroscopic deviation probabilities
$\mathcal{M}_N^{1 - \beta / N}\bigl(|H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega) / N
- h_\beta(x, y)| \ge \varepsilon\bigr)$ for every $\varepsilon > 0$. -/
theorem summable_mallowsMeasure_heightFun_deviation {β x y ε : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    Summable (fun N : ℕ ↦ (mallowsMeasure (1 - β / N) N).real
      {w | ε ≤ |(heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N -
        heightLimit β x y|}) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  let h : ℝ := heightLimit β x y
  let ε' : ℝ := min (ε / 2) (min ((min x y - h) / 2) ((h - max (x + y - 1) 0) / 2))
  have hε'_pos : 0 < ε' := by
    have h1 : 0 < (min x y - h) / 2 := by dsimp only [h]; linarith [hh.2]
    have h2 : 0 < (h - max (x + y - 1) 0) / 2 := by dsimp only [h]; linarith [hh.1]
    exact lt_min (half_pos hε) (lt_min h1 h2)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  let δp : ℝ := h + ε'
  let δm : ℝ := h - ε'
  have hδp_mem : δp ∈ Ioo h (min x y) := by
    have hle : ε' ≤ (min x y - h) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by dsimp only [δp]; linarith, by dsimp only [δp]; linarith [hh.2]⟩
  have hδm_mem : δm ∈ Ioo (max (x + y - 1) 0) h := by
    have hle : ε' ≤ (h - max (x + y - 1) 0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by dsimp only [δm]; linarith [hh.1], by dsimp only [δm]; linarith⟩
  have hcp : 0 < rateFun β x y δp :=
    rateFun_pos_of_ne hβ hx hy ⟨(hh.1.trans hδp_mem.1).le, hδp_mem.2.le⟩ hδp_mem.1.ne'
  have hcm : 0 < rateFun β x y δm :=
    rateFun_pos_of_ne hβ hx hy ⟨hδm_mem.1.le, (hδm_mem.2.trans hh.2).le⟩ hδm_mem.2.ne
  have hsump : Summable (fun N : ℕ ↦ (mallowsMeasure (1 - β / N) N).real
      {w | δp * N ≤ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ)}) :=
    summable_of_eventually_nonneg_of_tendsto_log_neg hcp
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge_real hβ hx hy hδp_mem)
  have hsumm : Summable (fun N : ℕ ↦ (mallowsMeasure (1 - β / N) N).real
      {w | (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) ≤ δm * N}) :=
    summable_of_eventually_nonneg_of_tendsto_log_neg hcm
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (tendsto_one_div_mul_log_mallowsMeasure_heightFun_le_real hβ hx hy hδm_mem)
  have hdom := hsump.add hsumm
  let N₀ : ℕ := max 1 (Nat.ceil (2 * β))
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    ((summable_nat_add_iff N₀).mpr hdom)
  let N : ℕ := k + N₀
  obtain ⟨hNpos, _, _, hprob⟩ := mallowsScale_bounds hβ (Nat.le_add_left N₀ k)
  have hsub :
      ({w : Equiv.Perm (Fin N) |
          ε ≤ |(heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N - h|} : Set _) ⊆
        {w | δp * N ≤ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ)} ∪
          {w | (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) ≤ δm * N} := by
    intro w hw
    simp only [mem_ofPred_eq, mem_union] at hw ⊢
    have hw' : ε' ≤ |(heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N - h| :=
      hε'_le.trans hw
    rcases le_abs.mp hw' with h1 | h2
    · left
      have : δp ≤ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N := by
        dsimp only [δp]; linarith
      exact (le_div_iff₀ hNpos).mp this
    · right
      have : (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N ≤ δm := by
        dsimp only [δm]; linarith
      exact (div_le_iff₀ hNpos).mp this
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Weak law of large numbers for the single-point height function under
$\mathcal{M}_N^{1 - \beta / N}$: for every $\varepsilon > 0$,
$$\lim_{N \to \infty} \mathcal{M}_N^{1 - \beta / N}\bigl(
|H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega) / N - h_\beta(x, y)| > \varepsilon
\bigr) = 0.$$ -/
theorem tendsto_mallowsMeasure_heightFun_deviation_zero {β x y ε : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (mallowsMeasure (1 - β / N) N).real
        {w | ε < |(heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N -
          heightLimit β x y|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (summable_mallowsMeasure_heightFun_deviation hβ hx hy hε).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  obtain ⟨_, _, _, hprob⟩ := mallowsScale_bounds hβ hN
  exact measureReal_mono fun _ hw ↦ le_of_lt (mem_ofPred_eq.mp hw)

/-- Strong law of large numbers for the single-point height function on any probability space
$(\Omega, P)$ carrying measurable random permutations $\omega_N : \Omega \to S_N$ whose marginal
laws eventually equal $\mathcal{M}_N^{1 - \beta / N}$:
$$\frac{H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega_N)}{N} \xrightarrow{\text{a.s.}}
h_\beta(x, y) \qquad (N \to \infty).$$ -/
theorem ae_tendsto_heightFun_div_of_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (ω : ∀ N : ℕ, Ω → Equiv.Perm (Fin N))
    (hω_meas : ∀ N : ℕ, Measurable (ω N))
    (hω_law : ∀ᶠ N : ℕ in atTop, Measure.map (ω N) P = mallowsMeasure (1 - β / N) N) :
    ∀ᵐ z ∂P, Tendsto
      (fun N : ℕ ↦ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) (ω N z) : ℝ) / N)
      atTop (𝓝 (heightLimit β x y)) := by
  let S : ℕ → ∀ N : ℕ, Set (Equiv.Perm (Fin N)) := fun m N ↦
    {w | (m + 1 : ℝ)⁻¹ ≤
      |(heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) w : ℝ) / N - heightLimit β x y|}
  let E : ℕ → ℕ → Set Ω := fun m N ↦ ω N ⁻¹' S m N
  have hnull : ∀ m : ℕ, P (limsup (E m) atTop) = 0 := by
    intro m
    have hεm : 0 < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hsum_mallows := summable_mallowsMeasure_heightFun_deviation hβ hx hy hεm
    have hev_eq : ∀ᶠ N : ℕ in atTop,
        P.real (E m N) = (mallowsMeasure (1 - β / N) N).real (S m N) := by
      filter_upwards [hω_law] with N hlaw
      have hmeasS : MeasurableSet (S m N) := trivial
      rw [Measure.real, Measure.real, ← hlaw, Measure.map_apply (hω_meas N) hmeasS]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_eq
    have hsumE : Summable (fun N : ℕ ↦ P.real (E m N)) := by
      rw [← summable_nat_add_iff N₀]
      exact ((summable_nat_add_iff N₀).mpr hsum_mallows).congr fun k ↦
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).symm
    exact measure_limsup_eq_zero_of_summable_measureReal hsumE
  have hunion_null : P (⋃ m : ℕ, limsup (E m) atTop) = 0 := measure_iUnion_null hnull
  have hae : ∀ᵐ z ∂P, z ∉ ⋃ m : ℕ, limsup (E m) atTop :=
    compl_mem_ae_iff.mpr hunion_null
  filter_upwards [hae] with z hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hm
  have hz_m : z ∉ limsup (E m) atTop := fun hmem ↦ hz (mem_iUnion.mpr ⟨m, hmem⟩)
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hz_m
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hz_m
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hnotE : z ∉ E m N := hN₀ N hN
  simp only [E, S, mem_preimage, mem_ofPred_eq, not_le] at hnotE
  rw [Real.dist_eq]
  exact hnotE.trans hm

/-- Clamped Mallows parameter $q_N(\beta) = \max(0, 1 - \beta / N)$ for $N \ge 1$ (and $0$ at
$N = 0$), lying in $[0, 1)$ for all $N \in \mathbb{N}$ when $\beta > 0$ and coinciding with
$1 - \beta / N$ for all $N \ge \beta$. -/
noncomputable def mallowsClampedParam (β : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else max 0 (1 - β / N)

/-- Unapplied definitional equation for `mallowsClampedParam`. -/
theorem mallowsClampedParam_def (β : ℝ) :
    mallowsClampedParam β = fun N : ℕ ↦ if N = 0 then 0 else max 0 (1 - β / N) := by
  rfl

/-- Pointwise formula for `mallowsClampedParam`. -/
@[simp, grind =]
theorem mallowsClampedParam_apply (β : ℝ) (N : ℕ) :
    mallowsClampedParam β N = if N = 0 then 0 else max 0 (1 - β / N) := by
  rfl

/-- Nonnegativity of `mallowsClampedParam β N` for all $\beta \in \mathbb{R}$ and
$N \in \mathbb{N}$. -/
theorem mallowsClampedParam_nonneg (β : ℝ) (N : ℕ) : 0 ≤ mallowsClampedParam β N := by
  rw [mallowsClampedParam_apply]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- Strict upper bound `mallowsClampedParam β N < 1` for $\beta > 0$ and all $N \in \mathbb{N}$. -/
theorem mallowsClampedParam_lt_one {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    mallowsClampedParam β N < 1 := by
  rw [mallowsClampedParam_apply]
  split_ifs with hN
  · exact zero_lt_one
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    exact max_lt zero_lt_one (sub_lt_self 1 (div_pos hβ hNpos))

/-- Agreement `mallowsClampedParam β N = 1 - β / N` whenever $1 \le N$ and $\beta \le N$. -/
theorem mallowsClampedParam_eq_of_le {β : ℝ} {N : ℕ} (hN : 1 ≤ N) (hβN : β ≤ (N : ℝ)) :
    mallowsClampedParam β N = 1 - β / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mallowsClampedParam_apply, ite_eq_right_iff.mpr fun h0 ↦ by omega]
  exact max_eq_right (sub_nonneg.mpr ((div_le_one hNpos).mpr hβN))

/-- Canonical infinite product probability measure $\bigotimes_{N \in \mathbb{N}}
\mathcal{M}_N^{q_N(\beta)}$ on $\prod_{N \in \mathbb{N}} S_N$ with independent Mallows
coordinates. -/
noncomputable def mallowsProductMeasure (β : ℝ) : Measure (∀ N : ℕ, Equiv.Perm (Fin N)) :=
  Measure.infinitePi (fun N : ℕ ↦ mallowsMeasure (mallowsClampedParam β N) N)

/-- Definitional equation for `mallowsProductMeasure`. -/
theorem mallowsProductMeasure_def (β : ℝ) :
    mallowsProductMeasure β =
      Measure.infinitePi (fun N : ℕ ↦ mallowsMeasure (mallowsClampedParam β N) N) := by
  rfl

/-- For $\beta > 0$, `mallowsProductMeasure β` is a probability measure on
$\prod_{N \in \mathbb{N}} S_N$. -/
theorem isProbabilityMeasure_mallowsProductMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (mallowsProductMeasure β) := by
  have hprob : ∀ N : ℕ, IsProbabilityMeasure (mallowsMeasure (mallowsClampedParam β N) N) :=
    fun N ↦ isProbabilityMeasure_mallowsMeasure (mallowsClampedParam_nonneg β N)
      (mallowsClampedParam_lt_one hβ N) N
  rw [mallowsProductMeasure_def]
  infer_instance

/-- Strong law of large numbers for the single-point height function on the canonical Mallows
product probability space $\prod_{N \in \mathbb{N}} S_N$: for $\beta > 0$ and $x, y \in (0, 1)$,
$$\frac{H^{(N)}_{\lfloor x N \rfloor, \lfloor y N \rfloor}(\omega_N)}{N} \xrightarrow{\text{a.s.}}
h_\beta(x, y) \qquad (N \to \infty).$$ -/
theorem ae_tendsto_heightFun_div_mallowsProductMeasure {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂mallowsProductMeasure β, Tendsto
      (fun N : ℕ ↦ (heightFun (Nat.floor (x * N)) (Nat.floor (y * N)) (ω N) : ℝ) / N)
      atTop (𝓝 (heightLimit β x y)) := by
  have hprobP : IsProbabilityMeasure (mallowsProductMeasure β) :=
    isProbabilityMeasure_mallowsProductMeasure hβ
  have hprob : ∀ N : ℕ, IsProbabilityMeasure (mallowsMeasure (mallowsClampedParam β N) N) :=
    fun N ↦ isProbabilityMeasure_mallowsMeasure (mallowsClampedParam_nonneg β N)
      (mallowsClampedParam_lt_one hβ N) N
  refine ae_tendsto_heightFun_div_of_marginal (mallowsProductMeasure β) hβ hx hy
    (fun N ω ↦ ω N) (fun N ↦ measurable_pi_apply N) ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil β))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : β ≤ (N : ℝ) :=
    (Nat.le_ceil β).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  rw [mallowsProductMeasure_def,
    Measure.infinitePi_map_eval (μ := fun n ↦ mallowsMeasure (mallowsClampedParam β n) n) N,
    mallowsClampedParam_eq_of_le hN1 hβN]

/-- Concrete intended-domain non-vacuity witness for Theorem 4.4 and Corollary 4.7 at
$\beta = 1$, $x = 1 / 2$, $y = 1 / 2$, and midpoint threshold
$\delta = (h_1(1/2, 1/2) + 1/2) / 2 \in (h_1(1/2, 1/2), 1/2)$: `mallowsProductMeasure 1` is a
probability measure on which $H^{(N)}_{\lfloor N / 2 \rfloor, \lfloor N / 2 \rfloor}(\omega_N) / N
\to h_1(1/2, 1/2)$ almost surely, $a_1(1/2, 1/2; \delta) > 0$, and the upper-tail large deviation
limit holds at $\delta$. -/
theorem ldp_and_slln_nonvacuous :
    let h := heightLimit 1 (1 / 2) (1 / 2)
    let δ := (h + 1 / 2) / 2
    IsProbabilityMeasure (mallowsProductMeasure 1) ∧
      h < δ ∧ δ < 1 / 2 ∧ 0 < rateFun 1 (1 / 2) (1 / 2) δ ∧
      (∀ᵐ ω ∂mallowsProductMeasure 1, Tendsto
        (fun N : ℕ ↦ (heightFun (Nat.floor ((1 / 2 : ℝ) * N))
          (Nat.floor ((1 / 2 : ℝ) * N)) (ω N) : ℝ) / N)
        atTop (𝓝 h)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log
        ((mallowsMeasure (1 - 1 / (N : ℝ)) N).real
          {w | δ * N ≤
            (heightFun (Nat.floor ((1 / 2 : ℝ) * N)) (Nat.floor ((1 / 2 : ℝ) * N)) w : ℝ)}))
        atTop (𝓝 (-rateFun 1 (1 / 2) (1 / 2) δ)) := by
  intro h δ
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh := heightLimit_mem_Ioo hβ hx hx
  have hmin : min (1 / 2 : ℝ) (1 / 2) = 1 / 2 := min_self _
  have hh_lt_half : h < 1 / 2 := by
    dsimp only [h]
    linarith [hh.2, hmin]
  have hh_lt_δ : h < δ := by
    dsimp only [δ]
    linarith
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]
    linarith
  have hδ_Ioo : δ ∈ Ioo h (min (1 / 2 : ℝ) (1 / 2)) := by
    rw [hmin]
    exact ⟨hh_lt_δ, hδ_lt_half⟩
  have hδ_dom : δ ∈ Icc (max ((1 / 2 : ℝ) + 1 / 2 - 1) 0) (min (1 / 2 : ℝ) (1 / 2)) :=
    ⟨(hh.1.trans hh_lt_δ).le, hδ_Ioo.2.le⟩
  have hrate_pos : 0 < rateFun 1 (1 / 2) (1 / 2) δ :=
    rateFun_pos_of_ne hβ hx hx hδ_dom hh_lt_δ.ne'
  refine ⟨isProbabilityMeasure_mallowsProductMeasure hβ, hh_lt_δ, hδ_lt_half, hrate_pos,
    ae_tendsto_heightFun_div_mallowsProductMeasure hβ hx hx, ?_⟩
  simpa only [one_div] using tendsto_one_div_mul_log_mallowsMeasure_heightFun_ge_real hβ hx hx
    hδ_Ioo

end LawOfLargeNumbers

/-! ### Remark 4.10: $q$-Stirling Formula under Linear Scaling -/

section QStirlingRemark

/-- Repaired Remark 4.10 $q$-Stirling formula under `main.tex`'s linear scaling
$q_N = 1 - \beta / N$ (`\eqref{eq:scale}`): for every $\beta > 0$,
$$\ln\!\left(\frac{[N]!_{1 - \beta / N}}{N!}\right) -
N \int_0^1 \ln\!\left(\frac{1 - e^{-\beta x}}{\beta x}\right) dx \longrightarrow
\frac{\pi^2}{12} - \frac{1}{2}\mathrm{Li}_2(e^{-\beta}) + \frac{\beta}{2}\ln(1 - e^{-\beta}) +
\frac{1}{2}\ln\!\left(\frac{1 - e^{-\beta}}{\beta}\right).$$ -/
theorem tendsto_log_qFactorial_div_factorial_scale {β : ℝ} (hβ : 0 < β) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log ((1 - Real.exp (-β * x)) / (β * x))
    Tendsto
      (fun N : ℕ ↦ Real.log (QAnalogue.qFactorial (q N) N / (N.factorial : ℝ)) - (N : ℝ) * I)
      atTop
      (𝓝 (Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
        (β / 2) * Real.log (1 - Real.exp (-β)) +
        (1 / 2) * Real.log ((1 - Real.exp (-β)) / β))) := by
  intro q I
  have h1e : 0 < 1 - Real.exp (-β) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hself : Tendsto (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (q N) (q N)) -
        (-(Real.pi ^ 2 / (6 * β)) * N + Real.pi ^ 2 / 12 -
          (1 / 2) * Real.log (β / (2 * Real.pi * N)))) atTop (𝓝 0) :=
    (log_qPochhammerInf_self_asymptotics hβ).trans_tendsto
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hpowN : Tendsto (fun N : ℕ ↦
      Real.log (TauCeti.qPochhammerInf (q N ^ ((1 : ℝ) * N + 1)) (q N)) -
        (-(MultipleZeta.polylog 2 (Real.exp (-β * 1)) / β) * N +
          (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β * 1)) -
          (1 + β * 1) / 2 * Real.log (1 - Real.exp (-β * 1)))) atTop (𝓝 0) :=
    (log_qPochhammerInf_realPow_asymptotics hβ one_pos).trans_tendsto
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hst := tendsto_log_stirlingSeq
  have hcomb := ((hself.sub hpowN).sub hst).add_const
    (Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
      (1 + β) / 2 * Real.log (1 - Real.exp (-β)) - (1 / 2) * Real.log β +
      (1 / 2) * Real.log Real.pi)
  have hlim_eq :
      ((0 - 0) - (1 / 2 : ℝ) * Real.log Real.pi) +
        (Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
          (1 + β) / 2 * Real.log (1 - Real.exp (-β)) - (1 / 2) * Real.log β +
          (1 / 2) * Real.log Real.pi) =
      Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
        (β / 2) * Real.log (1 - Real.exp (-β)) +
        (1 / 2) * Real.log ((1 - Real.exp (-β)) / β) := by
    rw [Real.log_div h1e.ne' hβ.ne']
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * β)))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hβN : 2 * β ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hq0 : 0 < q N := by
    dsimp only [q]
    have : β / N < 1 := (div_lt_one hNpos).mpr (by linarith)
    linarith
  have hq1 : q N < 1 := by
    dsimp only [q]
    linarith [div_pos hβ hNpos]
  have hI : I = -Real.pi ^ 2 / (6 * β) + MultipleZeta.polylog 2 (Real.exp (-β)) / β -
      Real.log β + 1 := integral_log_one_sub_exp_div hβ
  have h1q_log : Real.log (1 - q N) = Real.log β - Real.log N := by
    have h1q_eq : 1 - q N = β / N := by
      dsimp only [q]
      ring
    rw [h1q_eq, Real.log_div hβ.ne' hNpos.ne']
  have hlog_2pi : Real.log (β / (2 * Real.pi * N)) =
      Real.log β - Real.log (2 * N) - Real.log Real.pi := by
    rw [show β / (2 * Real.pi * N) = β / ((2 * N) * Real.pi) by ring,
      Real.log_div hβ.ne' (by positivity), Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  have hpow_eq : q N ^ ((1 : ℝ) * N + 1) = q N ^ (N + 1) := by
    rw [one_mul, ← Nat.cast_add_one, Real.rpow_natCast]
  rw [log_qFactorial_div_factorial_eq hq0 hq1 hN1, hI, h1q_log, hlog_2pi, hpow_eq]
  simp only [mul_one]
  ring

/-- Shared-carrier counterexample to the literal Remark 4.10 $q$-Stirling formula under
`main.tex`'s linear scaling $q_N = 1 - \beta / N$ (`\eqref{eq:scale}`, `main.tex` lines 608–610):
for every $\beta > 0$, the remainder $R_N(\beta)$ converges to the strictly negative constant
$\frac{\pi^2}{12} - \frac{1}{2}\mathrm{Li}_2(e^{-\beta}) + \frac{\beta}{2}\ln(1 - e^{-\beta}) -
\frac{\beta}{2} < 0$, so $R_N(\beta) \not\to 0$. -/
theorem paper_qStirling_scale_counterexample {β : ℝ} (hβ : 0 < β) :
    let q : ℕ → ℝ := fun N ↦ 1 - β / N
    let I : ℝ := ∫ x in (0 : ℝ)..1, Real.log ((1 - Real.exp (-β * x)) / (β * x))
    let R : ℕ → ℝ := fun N ↦
      Real.log (QAnalogue.qFactorial (q N) N / (N.factorial : ℝ)) -
        ((N : ℝ) * I + β / 2 + (1 / 2) * Real.log ((1 - Real.exp (-β)) / β))
    let Δ_const : ℝ :=
      Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
        (β / 2) * Real.log (1 - Real.exp (-β)) - β / 2
    Δ_const < 0 ∧ Tendsto R atTop (𝓝 Δ_const) ∧ ¬ Tendsto R atTop (𝓝 0) := by
  intro q I R Δ_const
  have htend : Tendsto R atTop (𝓝 Δ_const) := by
    have hbase := (tendsto_log_qFactorial_div_factorial_scale hβ).sub_const
      (β / 2 + (1 / 2) * Real.log ((1 - Real.exp (-β)) / β))
    have hlim_eq :
        (Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-β)) +
          (β / 2) * Real.log (1 - Real.exp (-β)) +
          (1 / 2) * Real.log ((1 - Real.exp (-β)) / β)) -
        (β / 2 + (1 / 2) * Real.log ((1 - Real.exp (-β)) / β)) = Δ_const := by
      dsimp only [Δ_const]
      ring
    rw [hlim_eq] at hbase
    exact hbase.congr fun N ↦ by
      dsimp only [R]
      ring
  have hneg : Δ_const < 0 := by
    let Φ : ℝ → ℝ := fun t ↦
      Real.pi ^ 2 / 12 - (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-t)) +
        (t / 2) * Real.log (1 - Real.exp (-t)) - t / 2
    have hΦ_cont : ContinuousOn Φ (Icc 0 β) := by
      have hexp_maps : MapsTo (fun t : ℝ ↦ Real.exp (-t)) (Icc 0 β) (Icc (-1) 1) := fun t ht ↦
        ⟨by linarith [Real.exp_pos (-t)], Real.exp_le_one_iff.mpr (by linarith [ht.1])⟩
      have hpoly : ContinuousOn (fun t : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-t))) (Icc 0 β) :=
        (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp
          (continuous_neg.rexp).continuousOn hexp_maps
      have htlog : ContinuousOn (fun t : ℝ ↦ t * Real.log (1 - Real.exp (-t))) (Icc 0 β) := by
        have hcomp : ContinuousOn
            (fun t : ℝ ↦ t * Real.log ((1 - Real.exp (-β * (t / β))) / (β * (t / β))) +
              t * Real.log t) (Icc 0 β) := by
          have hdiv_maps : MapsTo (fun t : ℝ ↦ t / β) (Icc 0 β) (Icc 0 1) := fun t ht ↦
            ⟨div_nonneg ht.1 hβ.le, (div_le_one hβ).mpr ht.2⟩
          have hc1 : ContinuousOn
              (fun t : ℝ ↦ Real.log ((1 - Real.exp (-β * (t / β))) / (β * (t / β)))) (Icc 0 β) :=
            (continuousOn_log_one_sub_exp_div hβ).comp
              (continuous_id.div_const β).continuousOn hdiv_maps
          exact (continuousOn_id.mul hc1).add Real.continuous_mul_log.continuousOn
        refine hcomp.congr fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp
        · have h1t : 0 < 1 - Real.exp (-t) := by
            rw [sub_pos, Real.exp_lt_one_iff]
            linarith
          have hb_mul : β * (t / β) = t := mul_div_cancel₀ t hβ.ne'
          have hmb_mul : -β * (t / β) = -t := by
            rw [neg_mul, hb_mul]
          dsimp only
          rw [hb_mul, hmb_mul, Real.log_div h1t.ne' ht_pos.ne']
          ring
      have hterm_t : ContinuousOn (fun t : ℝ ↦ (t / 2) * Real.log (1 - Real.exp (-t))) (Icc 0 β) :=
        (htlog.const_mul (1 / 2)).congr fun t _ ↦ by ring
      exact (((continuousOn_const.sub (continuousOn_const.mul hpoly)).add hterm_t).sub
        (continuous_id.div_const 2).continuousOn)
    have hΦ_anti : StrictAntiOn Φ (Icc 0 β) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 β) hΦ_cont ?_
      intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - Real.exp (-t) := by
        rw [sub_pos, Real.exp_lt_one_iff]
        linarith [ht.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * MultipleZeta.polylog 2 (Real.exp (-u)))
          ((1 / 2) * Real.log (1 - Real.exp (-t))) t :=
        (hasDerivAt_polylog_two_exp_neg ht.1).const_mul (1 / 2)
      have hlin : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u / 2) * Real.log (1 - Real.exp (-u)))
          ((1 / 2) * Real.log (1 - Real.exp (-t)) +
            t * Real.exp (-t) / (2 * (1 - Real.exp (-t)))) t := by
        have h1sub : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
          refine (((hasDerivAt_neg t).exp).const_sub 1).congr_deriv ?_
          ring
        refine (hlin.mul (h1sub.log h1t.ne')).congr_deriv ?_
        rw [div_mul_div_comm]
      have hdΦ : HasDerivAt Φ (((1 + t) * Real.exp (-t) - 1) / (2 * (1 - Real.exp (-t)))) t := by
        refine ((((hasDerivAt_const t (Real.pi ^ 2 / 12)).fun_sub hd1).fun_add hd2).fun_sub
          hlin).congr_deriv ?_
        have h2d : 2 * (1 - Real.exp (-t)) ≠ 0 := mul_ne_zero two_ne_zero h1t.ne'
        rw [eq_div_iff h2d]
        have hcancel : t * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * (2 * (1 - Real.exp (-t))) =
            t * Real.exp (-t) := div_mul_cancel₀ _ h2d
        linear_combination hcancel
      rw [hdΦ.deriv]
      have hexp_gt : 1 + t < Real.exp t := by
        linarith [Real.add_one_lt_exp ht.1.ne']
      have hprod_lt : (1 + t) * Real.exp (-t) < 1 := by
        have hm := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-t))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hΦ0 : Φ 0 = 0 := by
      simp only [Φ, neg_zero, Real.exp_zero, MultipleZeta.polylog_two_one, zero_div, zero_mul]
      ring
    have hlt := hΦ_anti ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hβ
    rw [hΦ0] at hlt
    exact hlt
  have hnot0 : ¬ Tendsto R atTop (𝓝 0) := fun h0 ↦
    hneg.ne (tendsto_nhds_unique htend h0)
  exact ⟨hneg, htend, hnot0⟩

end QStirlingRemark

end Papers.arxiv_2409_10415
