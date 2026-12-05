module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Phuong Tran, Thanh-Nhan Nguyen,
   Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
   Trung-Hieu Huynh, "A new approach to convergence analysis of iterative models with
   optimal error bounds", arXiv:2401.02093 (v1), https://arxiv.org/abs/2401.02093v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02093.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series Equivalence and Infinite-Product Asymptotics for Optimal Error Bounds

This module formalizes the preparatory series lemma (`\label{lem:seri}`) and reusable
infinite-product / logarithmic estimate lemmas from Sections 2–4 of Minh-Phuong Tran et al.,
*"A new approach to convergence analysis of iterative models with optimal error bounds"*
(`arXiv:2401.02093v1`).

## Main declarations

- `summable_div_one_sub_mul_iff`, `seriesEquiv_div_one_sub_mul`,
  `tendsto_sum_div_one_sub_mul_atTop_iff`: full-generality proof of `\label{lem:seri}`
  establishing $\sum_{k=0}^\infty \frac{a_k}{1 - u_k a_k} \sim \sum_{k=0}^\infty a_k$ for any
  $(a_k) \subseteq [0, 1]$ and bounded $(u_k)$ with $1 - a_k u_k > 0$ (without assuming
  $u_k \ge 0$).
- `tendsto_prod_range_one_sub_zero_of_not_summable`,
  `not_tendsto_prod_range_one_sub_zero_of_summable`, `tendsto_prod_range_one_sub_zero_iff`,
  `tendsto_prod_range_one_sub_zero_iff_mem_Icc`: characterization of
  $\lim_{n \to \infty} \prod_{k=0}^n (1 - d_k) = 0$ for sequences $(d_k)$ in $[0, 1)$ and
  $[0, 1]$.
- `sum_one_sub_le_neg_log_prod_range`, `neg_log_prod_range_le_sum_div`: two-sided logarithmic
  bounds for finite products of positive factors.

## Source correspondence

- `\label{lem:seri}` (`\label{seri-sim}`): `summable_div_one_sub_mul_iff`,
  `seriesEquiv_div_one_sub_mul`, `tendsto_sum_div_one_sub_mul_atTop_iff`.
- `\label{ln-ineq}`: applied in `sum_one_sub_le_neg_log_prod_range`,
  `neg_log_prod_range_le_sum_div`.

## Formalization notes

The statement of Lemma 2.7 holds verbatim for every bounded sequence $(u_k)$, though its
informal proof step $\frac{a_k}{1 - a_k u_k} \ge a_k$ fails when $u_k < 0$ and $a_k > 0$;
our proof instead uses $1 - a_k u_k \le 1 + M$ and $a_k \to 0$ when $\sum a_k < \infty$. See
`ExamplesAndErrata` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

open Filter Topology

section SeriesLemma

/-- Technical series equivalence (`\label{lem:seri}`): if $a_k \in [0, 1]$, $|u_k| \le M$, and
$1 - a_k u_k > 0$ for all $k$, then $\sum_{k=0}^\infty \frac{a_k}{1 - u_k a_k}$ converges if and
only if $\sum_{k=0}^\infty a_k$ converges. -/
theorem summable_div_one_sub_mul_iff {a u : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∃ M : ℝ, ∀ k : ℕ, |u k| ≤ M)
    (hpos : ∀ k : ℕ, 0 < 1 - a k * u k) :
    Summable (fun k ↦ a k / (1 - u k * a k)) ↔ Summable a := by
  rcases hu with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg (u 0)).trans (hM 0)
  have hden_pos : ∀ k : ℕ, 0 < 1 - u k * a k := fun k ↦ by simpa [mul_comm] using hpos k
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun k ↦ (ha k).1) (fun k ↦ ?_) (hsum.mul_left (1 + M))
    have hden_le : 1 - u k * a k ≤ 1 + M := by
      have h1 : -M ≤ u k := (abs_le.mp (hM k)).1
      have h2 : -(u k * a k) ≤ M * a k := by nlinarith [(ha k).1]
      have h3 : M * a k ≤ M := mul_le_of_le_one_right hM_nonneg (ha k).2
      linarith
    have hterm_nonneg : 0 ≤ a k / (1 - u k * a k) := div_nonneg (ha k).1 (hden_pos k).le
    calc a k = (1 - u k * a k) * (a k / (1 - u k * a k)) :=
          (mul_div_cancel₀ (a k) (hden_pos k).ne').symm
      _ ≤ (1 + M) * (a k / (1 - u k * a k)) := by gcongr
  · intro ha_sum
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hu_le : ∀ k : ℕ, |u k| ≤ M' := fun k ↦ (hM k).trans (le_max_left M 1)
    have htend : Tendsto a atTop (𝓝 0) := ha_sum.tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, a k < 1 / (2 * M') :=
      htend.eventually (gt_mem_nhds (by positivity))
    rw [eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (ha (k + N)).1 (hden_pos (k + N)).le)
      (fun k ↦ ?_) (((summable_nat_add_iff N).mpr ha_sum).mul_left 2)
    have ha_lt : a (k + N) < 1 / (2 * M') := hN (k + N) (Nat.le_add_left N k)
    have hprod_le : u (k + N) * a (k + N) ≤ 1 / 2 := by
      calc u (k + N) * a (k + N)
          ≤ |u (k + N)| * a (k + N) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (ha (k + N)).1
        _ ≤ M' * (1 / (2 * M')) :=
            mul_le_mul (hu_le (k + N)) ha_lt.le (ha (k + N)).1 hM'_pos.le
        _ = 1 / 2 := by field_simp [hM'_pos.ne']
    have hhalf : (1 / 2 : ℝ) ≤ 1 - u (k + N) * a (k + N) := by linarith
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    calc a (k + N) / (1 - u (k + N) * a (k + N))
        ≤ a (k + N) / (1 / 2) := by
          gcongr
          exact (ha (k + N)).1
      _ = 2 * a (k + N) := by ring

/-- Reformulation of `\label{lem:seri}` in terms of `SeriesEquiv`. -/
theorem seriesEquiv_div_one_sub_mul {a u : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∃ M : ℝ, ∀ k : ℕ, |u k| ≤ M)
    (hpos : ∀ k : ℕ, 0 < 1 - a k * u k) :
    SeriesEquiv (fun k ↦ a k / (1 - u k * a k)) a :=
  summable_div_one_sub_mul_iff ha hu hpos

/-- Partial-sum divergence formulation of `\label{lem:seri}`: under the hypotheses of
`summable_div_one_sub_mul_iff`, the partial sums tend to $+\infty$ simultaneously. -/
theorem tendsto_sum_div_one_sub_mul_atTop_iff {a u : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∃ M : ℝ, ∀ k : ℕ, |u k| ≤ M)
    (hpos : ∀ k : ℕ, 0 < 1 - a k * u k) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k / (1 - u k * a k)) atTop atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop := by
  have h1 := not_summable_iff_tendsto_nat_atTop_of_nonneg (f := fun k ↦ a k / (1 - u k * a k))
    (fun k ↦ div_nonneg (ha k).1 (by simpa [mul_comm] using (hpos k).le))
  have h2 := not_summable_iff_tendsto_nat_atTop_of_nonneg (f := a) (fun k ↦ (ha k).1)
  rw [← h1, ← h2]
  exact not_congr (summable_div_one_sub_mul_iff ha hu hpos)

end SeriesLemma

section ProductAsymptotics

/-- If $d_k \in [0, 1]$ for all $k$ and $\sum_{k=0}^\infty d_k = +\infty$, then
$\prod_{k=0}^n (1 - d_k) \to 0$ as $n \to \infty$. -/
theorem tendsto_prod_range_one_sub_zero_of_not_summable {d : ℕ → ℝ}
    (hd : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1) (hsum : ¬ Summable d) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop (𝓝 0) := by
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), d k) atTop atTop := by
    have h0 := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (hd k).1)).mp hsum
    exact h0.comp (tendsto_add_atTop_nat 1)
  have hexp_tend :
      Tendsto (fun n ↦ Real.exp (- ∑ k ∈ Finset.range (n + 1), d k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_tend)
  refine squeeze_zero (fun n ↦ Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hd k).2)
    (fun n ↦ ?_) hexp_tend
  calc ∏ k ∈ Finset.range (n + 1), (1 - d k)
      ≤ ∏ k ∈ Finset.range (n + 1), Real.exp (-d k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (hd k).2)
          fun k _ ↦ by linarith [Real.add_one_le_exp (-d k)]
    _ = Real.exp (- ∑ k ∈ Finset.range (n + 1), d k) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- If $d_k \in [0, 1)$ for all $k$ and $\sum_{k=0}^\infty d_k < +\infty$, then
$\prod_{k=0}^n (1 - d_k)$ converges to a nonzero limit and therefore does not tend to $0$. -/
theorem not_tendsto_prod_range_one_sub_zero_of_summable {d : ℕ → ℝ}
    (hd : ∀ k : ℕ, d k ∈ Set.Ico (0 : ℝ) 1) (hsum : Summable d) :
    ¬ Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop (𝓝 0) := by
  have hnorm : Summable (fun k ↦ ‖-d k‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hd _).1] using hsum
  have hne_zero : ∀ k : ℕ, 1 + (-d k) ≠ 0 := fun k ↦ by linarith [(hd k).2]
  have hmulti : Multipliable (fun k ↦ 1 + (-d k)) := multipliable_one_add_of_summable hnorm
  have htprod_ne : (∏' k : ℕ, (1 + (-d k))) ≠ 0 := tprod_one_add_ne_zero_of_summable hne_zero hnorm
  have htend_tprod :
      Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop
        (𝓝 (∏' k : ℕ, (1 + (-d k)))) := by
    have hcomp := hmulti.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, sub_eq_add_neg] using hcomp
  intro htend_zero
  exact htprod_ne (tendsto_nhds_unique htend_tprod htend_zero)

/-- Complete characterization of $\lim_{n \to \infty} \prod_{k=0}^n (1 - d_k) = 0$ for
$(d_k) \subseteq [0, 1)$. -/
theorem tendsto_prod_range_one_sub_zero_iff {d : ℕ → ℝ}
    (hd : ∀ k : ℕ, d k ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop (𝓝 0) ↔ ¬ Summable d :=
  ⟨fun htend hsum ↦ not_tendsto_prod_range_one_sub_zero_of_summable hd hsum htend,
    fun hnsum ↦ tendsto_prod_range_one_sub_zero_of_not_summable
      (fun k ↦ ⟨(hd k).1, (hd k).2.le⟩) hnsum⟩

/-- Complete characterization of $\lim_{n \to \infty} \prod_{k=0}^n (1 - d_k) = 0$ for
$(d_k) \subseteq [0, 1]$, accounting for vanishing factors $d_k = 1$. -/
theorem tendsto_prod_range_one_sub_zero_iff_mem_Icc {d : ℕ → ℝ}
    (hd : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop (𝓝 0) ↔
      (∃ k : ℕ, d k = 1) ∨ ¬ Summable d := by
  by_cases hvan : ∃ k : ℕ, d k = 1
  · rcases hvan with ⟨k₀, hk₀⟩
    constructor
    · intro _; exact Or.inl ⟨k₀, hk₀⟩
    · intro _
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
      refine Finset.prod_eq_zero (i := k₀) (Finset.mem_range.mpr (by omega)) ?_
      linarith
  · push Not at hvan
    have hd_Ico : ∀ k : ℕ, d k ∈ Set.Ico (0 : ℝ) 1 :=
      fun k ↦ ⟨(hd k).1, lt_of_le_of_ne (hd k).2 (hvan k)⟩
    rw [tendsto_prod_range_one_sub_zero_iff hd_Ico]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ absurd hk (hvan k)) id⟩

/-- Lower logarithmic estimate for positive-factor products:
$\sum_{k=0}^n (1 - f_k) \le -\log \prod_{k=0}^n f_k$ whenever $f_k > 0$ for all $k$. -/
theorem sum_one_sub_le_neg_log_prod_range {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 < f k) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 - f k) ≤ - Real.log (∏ k ∈ Finset.range (n + 1), f k) := by
  rw [Real.log_prod (fun k _ ↦ (hf k).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  linarith [Real.log_le_sub_one_of_pos (hf k)]

/-- Upper logarithmic estimate for positive-factor products:
$-\log \prod_{k=0}^n f_k \le \sum_{k=0}^n \frac{1 - f_k}{f_k}$ whenever $f_k > 0$ for all $k$. -/
theorem neg_log_prod_range_le_sum_div {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 < f k) (n : ℕ) :
    - Real.log (∏ k ∈ Finset.range (n + 1), f k) ≤
      ∑ k ∈ Finset.range (n + 1), (1 - f k) / f k := by
  rw [Real.log_prod (fun k _ ↦ (hf k).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : 1 - (f k)⁻¹ ≤ Real.log (f k) := Real.one_sub_inv_le_log_of_pos (hf k)
  have h2 : (1 - f k) / f k = -(1 - (f k)⁻¹) := by
    field_simp [(hf k).ne']
    ring
  linarith

end ProductAsymptotics

end Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds
