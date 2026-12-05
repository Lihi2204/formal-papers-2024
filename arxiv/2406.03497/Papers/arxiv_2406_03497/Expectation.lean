module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03497.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Estimates: Expectation and Second Moment for Normalized Divisor Ratios

Probabilistic estimates for the empirical mean and second moment of the normalized generalized
divisor function $f_s(n) = \sigma_s(n) / n^s$ over $1 \le n \le N$:

* `cesaroDivisorRatio`: empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_s(n)$, with
  exact divisor-switching identity
  $\sum_{n=1}^N f_s(n) = \sum_{d=1}^N \lfloor N / d \rfloor d^{-s}$.
* Expectation limit for $s > 0$: $\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N f_s(n) =
  \sum_{d=1}^\infty d^{-(s+1)} = \mathrm{Re}\,\zeta(s + 1)$, with specializations
  $s = 1 \mapsto \pi^2 / 6$, $s = 2 \mapsto \mathrm{Re}\,\zeta(3)$, and $s = 3 \mapsto \pi^4 / 90$.
* Divergence at $s = 0$: $\frac{1}{N} \sum_{n=1}^N f_0(n) \to +\infty$ as $N \to \infty$.
* `cesaroDivisorRatioSq` and `cesaroDivisorRatioVar`: empirical second moment
  $\frac{1}{N} \sum_{n=1}^N f_s(n)^2$ and empirical variance, bounded above for $s > 0$ by
  $\mathrm{Re}\,\zeta(2s + 1)\,(\mathrm{Re}\,\zeta(s + 1))^2$ and diverging to $+\infty$ at
  $s = 0$.

## Main declarations

- `Papers.arxiv_2406_03497.cesaroDivisorRatio`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatio_def`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatio_zero`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatio_one`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatio_nonneg`.
- `Papers.arxiv_2406_03497.cesaroDivisorRatioSq`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioSq_def`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioSq_zero`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioSq_nonneg`.
- `Papers.arxiv_2406_03497.cesaroDivisorRatioVar`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioVar_def`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioVar_zero`,
  `Papers.arxiv_2406_03497.cesaroDivisorRatioVar_nonneg`.
- `Papers.arxiv_2406_03497.sum_Icc_divisorRatio_eq`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_tsum`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_tsum_ite`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_riemannZeta`.
- `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_one`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_two`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_three`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatio_zero_atTop`.
- `Papers.arxiv_2406_03497.cesaroDivisorRatioSq_le`,
  `Papers.arxiv_2406_03497.bddAbove_range_cesaroDivisorRatioSq`,
  `Papers.arxiv_2406_03497.bddAbove_range_cesaroDivisorRatioVar`,
  `Papers.arxiv_2406_03497.tendsto_cesaroDivisorRatioSq_zero_atTop`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`), Section 5 (Probabilistic
  estimates: Expectation and Variance, Theorem 7 `\label{thmE}`, equations at lines 688 and 698,
  and Section 6 summary):
  - Empirical expectation and divisor-switching identity: `cesaroDivisorRatio`,
    `sum_Icc_divisorRatio_eq`.
  - Expectation limit $\zeta(s + 1)$ for $s > 0$: `tendsto_cesaroDivisorRatio_tsum`,
    `tendsto_cesaroDivisorRatio_tsum_ite`, `tendsto_cesaroDivisorRatio_riemannZeta`.
  - Specializations $s = 1, 2, 3$ and divergence at $s = 0$: `tendsto_cesaroDivisorRatio_one`,
    `tendsto_cesaroDivisorRatio_two`, `tendsto_cesaroDivisorRatio_three`,
    `tendsto_cesaroDivisorRatio_zero_atTop`.
  - Second moment and variance boundedness for $s > 0$ vs divergence at $s = 0$:
    `cesaroDivisorRatioSq`, `cesaroDivisorRatioVar`, `cesaroDivisorRatioSq_le`,
    `bddAbove_range_cesaroDivisorRatioSq`, `bddAbove_range_cesaroDivisorRatioVar`,
    `tendsto_cesaroDivisorRatioSq_zero_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

open Filter
open scoped Topology

section Definitions

/-- The empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_s(n)$ of the normalized divisor
function `divisorRatio s` over $1 \le n \le N$ (vanishing at $N = 0$). -/
noncomputable def cesaroDivisorRatio (s : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, divisorRatio s n) / (N : ℝ)

/-- Definitional unfolding of `cesaroDivisorRatio`. -/
theorem cesaroDivisorRatio_def (s : ℝ) (N : ℕ) :
    cesaroDivisorRatio s N = (∑ n ∈ Finset.Icc 1 N, divisorRatio s n) / (N : ℝ) :=
  rfl

/-- At $N = 0$, `cesaroDivisorRatio` vanishes for every real exponent $s$. -/
@[simp, grind =]
theorem cesaroDivisorRatio_zero (s : ℝ) : cesaroDivisorRatio s 0 = 0 := by
  simp [cesaroDivisorRatio]

/-- At $N = 1$, `cesaroDivisorRatio` equals $1$ for every real exponent $s$. -/
@[simp, grind =]
theorem cesaroDivisorRatio_one (s : ℝ) : cesaroDivisorRatio s 1 = 1 := by
  simp [cesaroDivisorRatio]

/-- For every real exponent $s$ and natural number $N$, `cesaroDivisorRatio s N` is
nonnegative. -/
theorem cesaroDivisorRatio_nonneg (s : ℝ) (N : ℕ) : 0 ≤ cesaroDivisorRatio s N :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ divisorRatio_nonneg s n) (Nat.cast_nonneg N)

/-- The empirical second moment $\frac{1}{N} \sum_{n=1}^N f_s(n)^2$ of the normalized divisor
function `divisorRatio s` over $1 \le n \le N$ (vanishing at $N = 0$). -/
noncomputable def cesaroDivisorRatioSq (s : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, (divisorRatio s n) ^ 2) / (N : ℝ)

/-- Definitional unfolding of `cesaroDivisorRatioSq`. -/
theorem cesaroDivisorRatioSq_def (s : ℝ) (N : ℕ) :
    cesaroDivisorRatioSq s N = (∑ n ∈ Finset.Icc 1 N, (divisorRatio s n) ^ 2) / (N : ℝ) :=
  rfl

/-- At $N = 0$, `cesaroDivisorRatioSq` vanishes for every real exponent $s$. -/
@[simp, grind =]
theorem cesaroDivisorRatioSq_zero (s : ℝ) : cesaroDivisorRatioSq s 0 = 0 := by
  simp [cesaroDivisorRatioSq]

/-- For every real exponent $s$ and natural number $N$, `cesaroDivisorRatioSq s N` is
nonnegative. -/
theorem cesaroDivisorRatioSq_nonneg (s : ℝ) (N : ℕ) : 0 ≤ cesaroDivisorRatioSq s N :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- The empirical variance $\frac{1}{N} \sum_{n=1}^N f_s(n)^2 -
\bigl(\frac{1}{N} \sum_{n=1}^N f_s(n)\bigr)^2$ of `divisorRatio s` over $1 \le n \le N$. -/
noncomputable def cesaroDivisorRatioVar (s : ℝ) (N : ℕ) : ℝ :=
  cesaroDivisorRatioSq s N - (cesaroDivisorRatio s N) ^ 2

/-- Definitional unfolding of `cesaroDivisorRatioVar`. -/
theorem cesaroDivisorRatioVar_def (s : ℝ) (N : ℕ) :
    cesaroDivisorRatioVar s N = cesaroDivisorRatioSq s N - (cesaroDivisorRatio s N) ^ 2 :=
  rfl

/-- At $N = 0$, `cesaroDivisorRatioVar` vanishes for every real exponent $s$. -/
@[simp, grind =]
theorem cesaroDivisorRatioVar_zero (s : ℝ) : cesaroDivisorRatioVar s 0 = 0 := by
  simp [cesaroDivisorRatioVar]

/-- By Cauchy--Schwarz, `cesaroDivisorRatioVar s N` is nonnegative for every $s$ and $N$. -/
theorem cesaroDivisorRatioVar_nonneg (s : ℝ) (N : ℕ) : 0 ≤ cesaroDivisorRatioVar s N := by
  rw [cesaroDivisorRatioVar_def, sub_nonneg]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [cesaroDivisorRatio_def, cesaroDivisorRatioSq_def]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := divisorRatio s)
    have hcard : (Finset.Icc 1 N).card = N := by simp
    rw [hcard] at hcs
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
    calc
      (∑ x ∈ Finset.Icc 1 N, divisorRatio s x) ^ 2 * (N : ℝ)
        ≤ (N : ℝ) * (∑ x ∈ Finset.Icc 1 N, divisorRatio s x ^ 2) * (N : ℝ) := by
          gcongr
      _ = (∑ x ∈ Finset.Icc 1 N, divisorRatio s x ^ 2) * (N : ℝ) ^ 2 := by ring

end Definitions

section DivisorSwitching

private lemma card_Icc_filter_dvd {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ((Finset.Icc 1 N).filter (k ∣ ·)).card = N / k := by
  have himg : (Finset.Icc 1 N).filter (k ∣ ·) = (Finset.Icc 1 (N / k)).image (k * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, m, rfl⟩
      refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hk).mpr (mul_comm k m ▸ hnN)⟩, rfl⟩
      by_contra hm0
      have hm_eq : m = 0 := by omega
      simp [hm_eq] at hn1
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      have hmul1 : 1 ≤ k * m := Nat.mul_pos hk hm1
      have hmulN : k * m ≤ N := mul_comm m k ▸ (Nat.le_div_iff_mul_le hk).mp hmN
      exact ⟨⟨hmul1, hmulN⟩, dvd_mul_right k m⟩
  have hinj : Function.Injective (k * ·) := fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hk hab
  rw [himg, Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]

private lemma divisors_eq_Icc_filter {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.divisors = (Finset.Icc 1 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnN⟩, hd⟩
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, by omega⟩

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Exact divisor-switching identity for finite sums of `divisorRatio`:
$\sum_{n=1}^N f_s(n) = \sum_{d=1}^N \lfloor N / d \rfloor d^{-s}$. -/
theorem sum_Icc_divisorRatio_eq (s : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, divisorRatio s n =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) / (d : ℝ) ^ s := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divisorRatio s n = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then 1 / (d : ℝ) ^ s else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [divisorRatio_eq_sum_one_div_rpow (by omega),
      divisors_eq_Icc_filter hn.1 hn.2, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, card_Icc_filter_dvd hd.1 N, nsmul_eq_mul,
    mul_one_div]

end DivisorSwitching

section ZetaSeriesHelpers

private lemma summable_one_div_nat_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ p := by
  have hcongr : (fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ p) =
      fun d : ℕ ↦ 1 / |(d : ℝ) + 1| ^ p := by
    ext d
    rw [abs_of_pos (by positivity), Nat.cast_add_one]
  rw [hcongr]
  exact (Real.summable_one_div_nat_add_rpow 1 p).mpr hp

private lemma tsum_one_div_nat_add_one_rpow_eq_re_zeta {p : ℝ} (hp : 1 < p) :
    (∑' d : ℕ, 1 / ((d + 1 : ℕ) : ℝ) ^ p) = (riemannZeta (p : ℂ)).re := by
  have hre : 1 < ((p : ℂ)).re := by simpa using hp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (p : ℂ)) =
      fun n : ℕ ↦ ((1 / ((n + 1 : ℕ) : ℝ) ^ p : ℝ) : ℂ) := by
    ext n
    have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow (Nat.cast_nonneg (n + 1))]
    push_cast
    rfl
  rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Equivalence between the shifted $p$-series $\sum_{d=0}^\infty (d+1)^{-p}$ and the zero-padded
series over $\mathbb{N}$ for $p > 1$. -/
theorem tsum_one_div_nat_add_one_rpow_eq_ite {p : ℝ} (hp : 1 < p) :
    (∑' d : ℕ, 1 / ((d + 1 : ℕ) : ℝ) ^ p) =
      ∑' d : ℕ, if d = 0 then (0 : ℝ) else 1 / (d : ℝ) ^ p := by
  let g : ℕ → ℝ := fun d ↦ if d = 0 then (0 : ℝ) else 1 / (d : ℝ) ^ p
  have hg_shift : (fun d : ℕ ↦ g (d + 1)) = fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ p := by
    ext d
    simp [g]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1, hg_shift]
    exact summable_one_div_nat_add_one_rpow hp
  rw [hg_sum.tsum_eq_zero_add, hg_shift]
  simp [g]

end ZetaSeriesHelpers

section ExpectationLimit

private lemma tendsto_cesaro_inv_rpow {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ d ∈ Finset.range N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 / ε) ^ (1 / s))
  have hD_lt : (2 / ε) ^ (1 / s) < ((D + 1 : ℕ) : ℝ) := by
    have : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hD.trans this
  have hpow : 2 / ε < ((D + 1 : ℕ) : ℝ) ^ s := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hD_lt hs
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at h1
  have hD_inv : 1 / ((D + 1 : ℕ) : ℝ) ^ s < ε / 2 := by
    have hpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) ^ s := by positivity
    rw [div_lt_iff₀ hpos]
    calc
      (1 : ℝ) = (ε / 2) * (2 / ε) := by field_simp
      _ < (ε / 2) * ((D + 1 : ℕ) : ℝ) ^ s := by gcongr
  refine ⟨max (D + 1) (Nat.ceil (2 * (D : ℝ) / ε) + 1), fun N hN ↦ ?_⟩
  have hDN : D ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun d ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ s) hDN).symm
  have hhead : ∑ d ∈ Finset.range D, 1 / ((d + 1 : ℕ) : ℝ) ^ s ≤ (D : ℝ) := by
    calc
      ∑ d ∈ Finset.range D, 1 / ((d + 1 : ℕ) : ℝ) ^ s
        ≤ ∑ _d ∈ Finset.range D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact div_le_one_of_le₀ (Real.one_le_rpow hd1 hs.le) (by positivity)
      _ = (D : ℝ) := by simp
  have htail : ∑ d ∈ Finset.Ico D N, 1 / ((d + 1 : ℕ) : ℝ) ^ s ≤ (N : ℝ) * (ε / 2) := by
    calc
      ∑ d ∈ Finset.Ico D N, 1 / ((d + 1 : ℕ) : ℝ) ^ s
        ≤ ∑ _d ∈ Finset.Ico D N, (ε / 2) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hDd : ((D + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
            have := (Finset.mem_Ico.mp hd).1
            exact Nat.cast_le.mpr (Nat.succ_le_succ this)
          have hrpow : ((D + 1 : ℕ) : ℝ) ^ s ≤ ((d + 1 : ℕ) : ℝ) ^ s :=
            Real.rpow_le_rpow (by positivity) hDd hs.le
          have hle : 1 / ((d + 1 : ℕ) : ℝ) ^ s ≤ 1 / ((D + 1 : ℕ) : ℝ) ^ s :=
            one_div_le_one_div_of_le (by positivity) hrpow
          exact hle.trans hD_inv.le
      _ = ((N - D : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ (N : ℝ) * (ε / 2) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le N D)
  have hDN_small : (D : ℝ) / (N : ℝ) < ε / 2 := by
    have hceil : Nat.ceil (2 * (D : ℝ) / ε) < N := by omega
    have hlt : 2 * (D : ℝ) / ε < (N : ℝ) := Nat.lt_of_ceil_lt hceil
    rw [div_lt_iff₀ hN_pos]
    calc
      (D : ℝ) = (ε / 2) * (2 * (D : ℝ) / ε) := by field_simp
      _ < (ε / 2) * (N : ℝ) := by gcongr
  have hnonneg : 0 ≤ (∑ d ∈ Finset.range N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsplit]
  calc
    (∑ d ∈ Finset.range D, 1 / ((d + 1 : ℕ) : ℝ) ^ s +
        ∑ d ∈ Finset.Ico D N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ)
      ≤ ((D : ℝ) + (N : ℝ) * (ε / 2)) / (N : ℝ) := by gcongr
    _ = (D : ℝ) / (N : ℝ) + ε / 2 := by field_simp
    _ < ε / 2 + ε / 2 := by gcongr
    _ = ε := add_halves ε

private lemma cesaroDivisorRatio_sub_bounds {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (∑' d : ℕ, 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1)) - cesaroDivisorRatio s N ∧
      (∑' d : ℕ, 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1)) - cesaroDivisorRatio s N ≤
        (∑ d ∈ Finset.range N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) +
          ∑' k : ℕ, 1 / ((k + N + 1 : ℕ) : ℝ) ^ (s + 1) := by
  let f : ℕ → ℝ := fun d ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1)
  have hf_sum : Summable f := summable_one_div_nat_add_one_rpow (by linarith)
  have hsplit : (∑' d : ℕ, f d) =
      (∑ d ∈ Finset.range N, f d) + ∑' k : ℕ, f (k + N) :=
    (hf_sum.sum_add_tsum_nat_add N).symm
  have hces : cesaroDivisorRatio s N =
      ∑ d ∈ Finset.range N,
        (((N / (d + 1) : ℕ) : ℝ) / (N : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ s := by
    rw [cesaroDivisorRatio_def, sum_Icc_divisorRatio_eq, sum_Icc_one_eq_sum_range,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_right_comm]
  have hf_rew : ∀ d : ℕ,
      f d = (1 / ((d + 1 : ℕ) : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ s := by
    intro d
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    rw [show f d = 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1) from rfl,
      Real.rpow_add_one hd_pos.ne' s]
    field_simp
  have hpref : (∑ d ∈ Finset.range N, f d) - cesaroDivisorRatio s N =
      ∑ d ∈ Finset.range N,
        (1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ)) /
          ((d + 1 : ℕ) : ℝ) ^ s := by
    rw [hces, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hf_rew d, ← sub_div]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ d : ℕ,
      0 ≤ (1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ)) /
          ((d + 1 : ℕ) : ℝ) ^ s ∧
        (1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ)) /
          ((d + 1 : ℕ) : ℝ) ^ s ≤ (1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) := by
    intro d
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hdiv : (((d + 1 : ℕ) : ℝ) * ((N / (d + 1) : ℕ) : ℝ) +
        ((N % (d + 1) : ℕ) : ℝ)) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N (d + 1)
    have hdiff : 1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ) =
        ((N % (d + 1) : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * (N : ℝ)) := by
      field_simp
      linarith
    have hmod_le : ((N % (d + 1) : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mod_lt N (Nat.succ_pos d)).le
    have hdiff_nonneg :
        0 ≤ 1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ) := by
      rw [hdiff]
      positivity
    have hdiff_le :
        1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [hdiff]
      calc
        ((N % (d + 1) : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * (N : ℝ))
          ≤ ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * (N : ℝ)) := by gcongr
        _ = 1 / (N : ℝ) := by field_simp
    refine ⟨div_nonneg hdiff_nonneg (by positivity), ?_⟩
    calc
      (1 / ((d + 1 : ℕ) : ℝ) - ((N / (d + 1) : ℕ) : ℝ) / (N : ℝ)) /
          ((d + 1 : ℕ) : ℝ) ^ s
        ≤ (1 / (N : ℝ)) / ((d + 1 : ℕ) : ℝ) ^ s := by gcongr
      _ = (1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) := by rw [div_right_comm]
  have hpref_nonneg : 0 ≤ (∑ d ∈ Finset.range N, f d) - cesaroDivisorRatio s N := by
    rw [hpref]
    exact Finset.sum_nonneg fun d _ ↦ (hterm d).1
  have hpref_le : (∑ d ∈ Finset.range N, f d) - cesaroDivisorRatio s N ≤
      (∑ d ∈ Finset.range N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) := by
    rw [hpref, Finset.sum_div]
    exact Finset.sum_le_sum fun d _ ↦ (hterm d).2
  have htail_eq : (∑' k : ℕ, f (k + N)) =
      ∑' k : ℕ, 1 / ((k + N + 1 : ℕ) : ℝ) ^ (s + 1) := rfl
  have htail_nonneg : 0 ≤ ∑' k : ℕ, f (k + N) := tsum_nonneg fun _ ↦ by positivity
  have hsub_eq : (∑' d : ℕ, f d) - cesaroDivisorRatio s N =
      ((∑ d ∈ Finset.range N, f d) - cesaroDivisorRatio s N) + ∑' k : ℕ, f (k + N) := by
    linarith [hsplit]
  rw [hsub_eq, htail_eq]
  exact ⟨add_nonneg hpref_nonneg htail_nonneg, add_le_add hpref_le le_rfl⟩

/-- For $s > 0$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_s(n)$ converges
to $\sum_{d=0}^\infty (d + 1)^{-(s + 1)}$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_tsum {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (cesaroDivisorRatio s) Filter.atTop
      (nhds (∑' d : ℕ, 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1))) := by
  let f : ℕ → ℝ := fun d ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ (s + 1)
  let Z : ℝ := ∑' d : ℕ, f d
  let err : ℕ → ℝ := fun N ↦
    (∑ d ∈ Finset.range N, 1 / ((d + 1 : ℕ) : ℝ) ^ s) / (N : ℝ) + ∑' k : ℕ, f (k + N)
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    simpa [err, f] using (tendsto_cesaro_inv_rpow hs).add (tendsto_sum_nat_add f)
  have hlower : Filter.Tendsto (fun N ↦ Z - err N) Filter.atTop (nhds Z) := by
    simpa using tendsto_const_nhds.sub herr_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    linarith [(cesaroDivisorRatio_sub_bounds hs hN).2]
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    linarith [(cesaroDivisorRatio_sub_bounds hs hN).1]

/-- For $s > 0$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_s(n)$ converges
to $\sum_{d=1}^\infty d^{-(s + 1)}$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_tsum_ite {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (cesaroDivisorRatio s) Filter.atTop
      (nhds (∑' d : ℕ, if d = 0 then (0 : ℝ) else 1 / (d : ℝ) ^ (s + 1))) := by
  rw [← tsum_one_div_nat_add_one_rpow_eq_ite (by linarith)]
  exact tendsto_cesaroDivisorRatio_tsum hs

/-- For $s > 0$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_s(n)$ converges
to $\mathrm{Re}\,\zeta(s + 1)$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_riemannZeta {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (cesaroDivisorRatio s) Filter.atTop
      (nhds (riemannZeta ((s + 1 : ℝ) : ℂ)).re) := by
  rw [← tsum_one_div_nat_add_one_rpow_eq_re_zeta (by linarith)]
  exact tendsto_cesaroDivisorRatio_tsum hs

end ExpectationLimit

section SpecializationsAndZeroDivergence

/-- At $s = 1$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_1(n)$ converges
to $\pi^2 / 6$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_one :
    Filter.Tendsto (cesaroDivisorRatio 1) Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
  have h := tendsto_cesaroDivisorRatio_riemannZeta (s := 1) zero_lt_one
  have hcast : ((1 + 1 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hval : (riemannZeta ((1 + 1 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [hcast, riemannZeta_two]
    simp [← Complex.ofReal_pow]
  rwa [hval] at h

/-- At $s = 2$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_2(n)$ converges
to $\mathrm{Re}\,\zeta(3)$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_two :
    Filter.Tendsto (cesaroDivisorRatio 2) Filter.atTop (nhds (riemannZeta 3).re) := by
  have h := tendsto_cesaroDivisorRatio_riemannZeta (s := 2) (by positivity)
  have hcast : ((2 + 1 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  rwa [hcast] at h

/-- At $s = 3$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_3(n)$ converges
to $\pi^4 / 90$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_three :
    Filter.Tendsto (cesaroDivisorRatio 3) Filter.atTop (nhds (Real.pi ^ 4 / 90)) := by
  have h := tendsto_cesaroDivisorRatio_riemannZeta (s := 3) (by positivity)
  have hcast : ((3 + 1 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  have hval : (riemannZeta ((3 + 1 : ℝ) : ℂ)).re = Real.pi ^ 4 / 90 := by
    rw [hcast, riemannZeta_four]
    simp [← Complex.ofReal_pow]
  rwa [hval] at h

/-- At $s = 0$, the empirical Cesàro expectation $\frac{1}{N} \sum_{n=1}^N f_0(n)$ diverges
to $+\infty$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatio_zero_atTop :
    Filter.Tendsto (cesaroDivisorRatio 0) Filter.atTop Filter.atTop := by
  have hharm : Filter.Tendsto
      (fun N : ℕ ↦ (∑ d ∈ Finset.range N, (1 / (d + 1) : ℝ)) - 1)
      Filter.atTop Filter.atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hharm
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hces : cesaroDivisorRatio 0 N =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) / (N : ℝ) := by
    rw [cesaroDivisorRatio_def, sum_Icc_divisorRatio_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Real.rpow_zero, div_one]
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      1 / (d : ℝ) - 1 / (N : ℝ) ≤ ((N / d : ℕ) : ℝ) / (N : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hlt : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + (d : ℝ) := by
      have hnat : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd_pos
      have hnat' : N < d * (N / d) + d := by simpa [mul_add] using hnat
      exact_mod_cast hnat'
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd_real hN_pos]
    nlinarith
  have hsum_le : ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ) - 1 / (N : ℝ)) ≤ cesaroDivisorRatio 0 N := by
    rw [hces]
    exact Finset.sum_le_sum hterm
  have hsub : ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ) - 1 / (N : ℝ)) =
      (∑ d ∈ Finset.range N, (1 / (d + 1) : ℝ)) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      sum_Icc_one_eq_sum_range, mul_one_div_cancel hN_pos.ne']
    simp_rw [Nat.cast_add, Nat.cast_one]
  linarith

end SpecializationsAndZeroDivergence

section SecondMoment

private lemma sum_Icc_divisorRatio_sq_eq (s : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (divisorRatio s n) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
        ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (divisorRatio s n) ^ 2 =
        ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N,
          if Nat.lcm d₁ d₂ ∣ n then 1 / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv : divisorRatio s n =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then 1 / (d : ℝ) ^ s else 0 := by
      rw [divisorRatio_eq_sum_one_div_rpow (by omega),
        divisors_eq_Icc_filter hn.1 hn.2, Finset.sum_filter]
    rw [sq, hdiv, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases hd₁ : d₁ ∣ n <;> by_cases hd₂ : d₂ ∣ n
    · have hlcm : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
      simp [hd₁, hd₂, hlcm, mul_comm]
    · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h ↦ hd₂ ((Nat.dvd_lcm_right d₁ d₂).trans h)
      simp [hd₁, hd₂, hlcm]
    · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h ↦ hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h)
      simp [hd₁, hd₂, hlcm]
    · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h ↦ hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h)
      simp [hd₁, hd₂, hlcm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
    Nat.lcm_pos (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
  rw [← Finset.sum_filter, Finset.sum_const, card_Icc_filter_dvd hlcm_pos N, nsmul_eq_mul,
    mul_one_div]

private lemma gcd_decomp_inj :
    Function.Injective
      (fun p : ℕ × ℕ ↦ (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hg, hu, hv⟩
  have ha : a₁ = a₂ := calc
    a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
    _ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := congrArg₂ (· * ·) hg hu
    _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
  have hb : b₁ = b₂ := calc
    b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
    _ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := congrArg₂ (· * ·) hg hv
    _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
  exact Prod.ext ha hb

private lemma sq_term_le_gcd_decomp {s : ℝ} {d₁ d₂ N : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hN : 0 < N) :
    ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) / (N : ℝ) ≤
      (1 / ((Nat.gcd d₁ d₂ : ℕ) : ℝ) ^ (2 * s + 1)) *
        (1 / ((d₁ / Nat.gcd d₁ d₂ : ℕ) : ℝ) ^ (s + 1)) *
        (1 / ((d₂ / Nat.gcd d₁ d₂ : ℕ) : ℝ) ^ (s + 1)) := by
  set g := Nat.gcd d₁ d₂
  set u := d₁ / g
  set v := d₂ / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left d₂ hd₁) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right d₁ hd₂) hg
  have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁ hd₂
  have hd₁_eq : d₁ = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hd₂_eq : d₂ = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have hlcm_eq : Nat.lcm d₁ d₂ = g * u * v := by
    have hgl : g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hgl' : g * Nat.lcm d₁ d₂ = g * (g * u * v) := by
      calc
        g * Nat.lcm d₁ d₂ = d₁ * d₂ := hgl
        _ = (g * u) * (g * v) := by rw [hd₁_eq, hd₂_eq]
        _ = g * (g * u * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg hgl'
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlcm_real : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := Nat.cast_pos.mpr hlcm_pos
  have hg_real : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hu_real : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hv_real : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hdiv_le : ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (Nat.lcm d₁ d₂ : ℝ) := by
    have hmul : (Nat.lcm d₁ d₂ : ℝ) * ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.mul_div_le N (Nat.lcm d₁ d₂)
    rw [div_le_div_iff₀ hN_pos hlcm_real]
    linarith
  have hdenom : (Nat.lcm d₁ d₂ : ℝ) * (d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s =
      (g : ℝ) ^ (2 * s + 1) * (u : ℝ) ^ (s + 1) * (v : ℝ) ^ (s + 1) := by
    have hd₁_r : (d₁ : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hd₁_eq
    have hd₂_r : (d₂ : ℝ) = (g : ℝ) * (v : ℝ) := by exact_mod_cast hd₂_eq
    have hlcm_r : (Nat.lcm d₁ d₂ : ℝ) = (g : ℝ) * (u : ℝ) * (v : ℝ) := by
      exact_mod_cast hlcm_eq
    rw [hlcm_r, hd₁_r, hd₂_r,
      Real.mul_rpow hg_real.le hu_real.le, Real.mul_rpow hg_real.le hv_real.le,
      show 2 * s + 1 = s + s + 1 by ring,
      Real.rpow_add_one hg_real.ne' (s + s), Real.rpow_add hg_real s s,
      Real.rpow_add_one hu_real.ne' s, Real.rpow_add_one hv_real.ne' s]
    ring
  calc
    ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) / (N : ℝ)
      = (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) / (N : ℝ)) / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) := by
          rw [div_right_comm]
    _ ≤ (1 / (Nat.lcm d₁ d₂ : ℝ)) / ((d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) := by gcongr
    _ = 1 / ((Nat.lcm d₁ d₂ : ℝ) * (d₁ : ℝ) ^ s * (d₂ : ℝ) ^ s) := by
          rw [div_div, mul_assoc]
    _ = 1 / ((g : ℝ) ^ (2 * s + 1) * (u : ℝ) ^ (s + 1) * (v : ℝ) ^ (s + 1)) := by
          rw [hdenom]
    _ = (1 / (g : ℝ) ^ (2 * s + 1)) * (1 / (u : ℝ) ^ (s + 1)) *
          (1 / (v : ℝ) ^ (s + 1)) := by
          field_simp

/-- For $s > 0$ and $N > 0$, the empirical second moment $\frac{1}{N} \sum_{n=1}^N f_s(n)^2$
is bounded above by $\mathrm{Re}\,\zeta(2s + 1)\,(\mathrm{Re}\,\zeta(s + 1))^2$. -/
theorem cesaroDivisorRatioSq_le {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) :
    cesaroDivisorRatioSq s N ≤
      (riemannZeta ((2 * s + 1 : ℝ) : ℂ)).re *
        ((riemannZeta ((s + 1 : ℝ) : ℂ)).re) ^ 2 := by
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p ↦
    (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
  let w : ℕ × (ℕ × ℕ) → ℝ := fun q ↦
    (1 / (q.1 : ℝ) ^ (2 * s + 1)) *
      (1 / (q.2.1 : ℝ) ^ (s + 1)) * (1 / (q.2.2 : ℝ) ^ (s + 1))
  let S := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let T := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  have hces : cesaroDivisorRatioSq s N =
      ∑ p ∈ S, ((N / Nat.lcm p.1 p.2 : ℕ) : ℝ) /
        ((p.1 : ℝ) ^ s * (p.2 : ℝ) ^ s) / (N : ℝ) := by
    rw [cesaroDivisorRatioSq_def, sum_Icc_divisorRatio_sq_eq, ← Finset.sum_product']
    rw [Finset.sum_div]
  have hsub : S.image φ ⊆ T := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨d₁, d₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
    rcases Finset.mem_Icc.mp hd₁ with ⟨hd₁1, hd₁N⟩
    rcases Finset.mem_Icc.mp hd₂ with ⟨hd₂1, hd₂N⟩
    have hg : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁1
    simp only [T, Finset.mem_product, Finset.mem_Icc, φ]
    refine ⟨⟨hg, (Nat.gcd_le_left d₂ hd₁1).trans hd₁N⟩,
      ⟨Nat.div_pos (Nat.gcd_le_left d₂ hd₁1) hg, (Nat.div_le_self d₁ _).trans hd₁N⟩,
      ⟨Nat.div_pos (Nat.gcd_le_right d₁ hd₂1) hg, (Nat.div_le_self d₂ _).trans hd₂N⟩⟩
  have hfin_le : cesaroDivisorRatioSq s N ≤ ∑ q ∈ T, w q := by
    rw [hces]
    calc
      ∑ p ∈ S, ((N / Nat.lcm p.1 p.2 : ℕ) : ℝ) /
          ((p.1 : ℝ) ^ s * (p.2 : ℝ) ^ s) / (N : ℝ)
        ≤ ∑ p ∈ S, w (φ p) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
          exact sq_term_le_gcd_decomp
            (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1 hN
      _ = ∑ q ∈ S.image φ, w q :=
          (Finset.sum_image (fun p₁ _ p₂ _ h ↦ gcd_decomp_inj h)).symm
      _ ≤ ∑ q ∈ T, w q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ by positivity
  have hT_eq : ∑ q ∈ T, w q =
      (∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ (2 * s + 1)) *
        (∑ u ∈ Finset.Icc 1 N, 1 / (u : ℝ) ^ (s + 1)) ^ 2 := by
    simp only [T, w, Finset.sum_product]
    have hinner : ∀ g : ℕ,
        (∑ u ∈ Finset.Icc 1 N, ∑ v ∈ Finset.Icc 1 N,
          (1 / (g : ℝ) ^ (2 * s + 1)) *
            (1 / (u : ℝ) ^ (s + 1)) * (1 / (v : ℝ) ^ (s + 1))) =
        (1 / (g : ℝ) ^ (2 * s + 1)) *
          (∑ u ∈ Finset.Icc 1 N, 1 / (u : ℝ) ^ (s + 1)) ^ 2 := by
      intro g
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    simp_rw [hinner, ← Finset.sum_mul]
  have hpartial : ∀ p : ℝ, 1 < p →
      ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ p ≤ (riemannZeta (p : ℂ)).re := by
    intro p hp
    rw [sum_Icc_one_eq_sum_range, ← tsum_one_div_nat_add_one_rpow_eq_re_zeta hp]
    exact (summable_one_div_nat_add_one_rpow hp).sum_le_tsum (Finset.range N)
      fun _ _ ↦ by positivity
  have h1 : ∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ (2 * s + 1) ≤
      (riemannZeta ((2 * s + 1 : ℝ) : ℂ)).re := hpartial (2 * s + 1) (by linarith)
  have h2 : ∑ u ∈ Finset.Icc 1 N, 1 / (u : ℝ) ^ (s + 1) ≤
      (riemannZeta ((s + 1 : ℝ) : ℂ)).re := hpartial (s + 1) (by linarith)
  have h1_nonneg : 0 ≤ ∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ (2 * s + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2_nonneg : 0 ≤ ∑ u ∈ Finset.Icc 1 N, 1 / (u : ℝ) ^ (s + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hz1_nonneg : 0 ≤ (riemannZeta ((2 * s + 1 : ℝ) : ℂ)).re := h1_nonneg.trans h1
  have hz2_nonneg : 0 ≤ (riemannZeta ((s + 1 : ℝ) : ℂ)).re := h2_nonneg.trans h2
  refine hfin_le.trans ?_
  rw [hT_eq]
  exact mul_le_mul h1 (pow_le_pow_left₀ h2_nonneg h2 2) (sq_nonneg _) hz1_nonneg

/-- For $s > 0$, the sequence of empirical second moments
$N \mapsto \frac{1}{N} \sum_{n=1}^N f_s(n)^2$ is bounded above. -/
theorem bddAbove_range_cesaroDivisorRatioSq {s : ℝ} (hs : 0 < s) :
    BddAbove (Set.range (cesaroDivisorRatioSq s)) := by
  refine ⟨(riemannZeta ((2 * s + 1 : ℝ) : ℂ)).re *
      ((riemannZeta ((s + 1 : ℝ) : ℂ)).re) ^ 2, ?_⟩
  rintro _ ⟨N, rfl⟩
  rcases eq_or_ne N 0 with rfl | hN
  · rw [cesaroDivisorRatioSq_zero]
    have h1 : 0 ≤ (riemannZeta ((2 * s + 1 : ℝ) : ℂ)).re := by
      rw [← tsum_one_div_nat_add_one_rpow_eq_re_zeta (by linarith)]
      exact tsum_nonneg fun _ ↦ by positivity
    exact mul_nonneg h1 (sq_nonneg _)
  · exact cesaroDivisorRatioSq_le hs (Nat.pos_of_ne_zero hN)

/-- For $s > 0$, the sequence of empirical variances
$N \mapsto \frac{1}{N} \sum_{n=1}^N f_s(n)^2 - \bigl(\frac{1}{N} \sum_{n=1}^N f_s(n)\bigr)^2$
is bounded above. -/
theorem bddAbove_range_cesaroDivisorRatioVar {s : ℝ} (hs : 0 < s) :
    BddAbove (Set.range (cesaroDivisorRatioVar s)) := by
  obtain ⟨M, hM⟩ := bddAbove_range_cesaroDivisorRatioSq hs
  refine ⟨M, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hle : cesaroDivisorRatioVar s N ≤ cesaroDivisorRatioSq s N := by
    rw [cesaroDivisorRatioVar_def]
    exact sub_le_self _ (sq_nonneg _)
  exact hle.trans (hM ⟨N, rfl⟩)

/-- At $s = 0$, the empirical second moment $\frac{1}{N} \sum_{n=1}^N f_0(n)^2$ diverges
to $+\infty$ as $N \to \infty$. -/
theorem tendsto_cesaroDivisorRatioSq_zero_atTop :
    Filter.Tendsto (cesaroDivisorRatioSq 0) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) tendsto_cesaroDivisorRatio_zero_atTop
  rw [cesaroDivisorRatio_def, cesaroDivisorRatioSq_def]
  gcongr with n hn
  have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hge : 1 ≤ divisorRatio 0 n := one_le_divisorRatio hn1
  nlinarith

end SecondMoment

end Papers.arxiv_2406_03497
