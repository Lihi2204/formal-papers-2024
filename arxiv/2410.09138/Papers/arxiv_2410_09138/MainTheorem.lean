module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of an Erd\H{o}s'
   problem on least common multiples", arXiv:2410.09138 (v1), https://arxiv.org/abs/2410.09138.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
public import Papers.arxiv_2410_09138.CrtApproximation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolution of Erdős' Problem on Least Common Multiples of Consecutive Integers

This module proves Theorem 1 and the affirmative answer to Erdős' 1979
question (`\label{sec:intro}`, lines 120–130) from Stijn Cambie, *"Resolution of an Erd\H{o}s'
problem on least common multiples"*, `arXiv:2410.09138v1`.

## Main declarations

- `Papers.arxiv_2410_09138.tendsto_primeCounting_floor_mul_div`,
  `Papers.arxiv_2410_09138.tendsto_card_primes_Ioc_mul_div`: Prime Number Theorem asymptotics for
  $\pi(\lfloor c k \rfloor)$ and prime counts in $(\lfloor a k \rfloor, \lfloor b k \rfloor]$.
- `Papers.arxiv_2410_09138.eventually_exists_two_primes_half`,
  `Papers.arxiv_2410_09138.eventually_exists_three_primes_top`: eventual existence of two primes
  in $(k/2, (41/80)k]$ and three primes in $((39/40)k, (79/80)k]$.
- `Papers.arxiv_2410_09138.resolution_erdos_consecutive_lcm`: Theorem 1.
- `Papers.arxiv_2410_09138.infinitely_many_consecutive_lcm_reversals`: affirmative resolution of
  Erdős' 1979 question (`\label{sec:intro}`, lines 120–122).

## Source correspondence

- `main.tex` (Section 2, lines 200–214):
  `tendsto_card_primes_Ioc_mul_div`, `eventually_exists_two_primes_half`,
  `eventually_exists_three_primes_top`.
- `main.tex` (`\label{thr:main}`, lines 126–130, 238–243):
  `resolution_erdos_consecutive_lcm`.
- `main.tex` (`\label{sec:intro}`, lines 120–122):
  `infinitely_many_consecutive_lcm_reversals`.

## Formalization Notes

None in Theorem 1 (using the sharp repaired Claim 3 from `CrtApproximation.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_09138

open Filter Finset
open scoped Topology

/-! ### Short-Interval Prime Existence via the Rational Prime Number Theorem -/

private lemma tendsto_log_div_log_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.log u / Real.log (c * u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun u : ℝ ↦ Real.log c * (Real.log u)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with u hu
  have hu2 : 2 ≤ u := (le_max_left 2 (2 / c)).trans hu
  have huc : 2 / c ≤ u := (le_max_right 2 (2 / c)).trans hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hcu2 : 2 ≤ c * u := (div_le_iff₀' hc).mp huc
  have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hu0.ne']
  field_simp [hlogu]

/-- Prime Number Theorem scaling: for every $c > 0$,
$\pi(\lfloor c k \rfloor) / (k / \log k) \to c$ as $k \to \infty$. -/
theorem tendsto_primeCounting_floor_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ (Nat.primeCounting ⌊c * (k : ℝ)⌋₊ : ℝ) / ((k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 c) := by
  have hPNT_real :
      Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊c * u⌋₊ : ℝ) / (u / Real.log u))
        atTop (𝓝 c) := by
    have h1 := Nat.tendsto_primeCounting_floor_div_div_log.comp
      (tendsto_id.const_mul_atTop hc)
    have hprod := (h1.mul (tendsto_log_div_log_const_mul hc)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with u hu
    have hu2 : 2 ≤ u := (le_max_left 2 (2 / c)).trans hu
    have huc : 2 / c ≤ u := (le_max_right 2 (2 / c)).trans hu
    have hu0 : u ≠ 0 := by linarith
    have hcu2 : 2 ≤ c * u := (div_le_iff₀' hc).mp huc
    have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcu : Real.log (c * u) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only [Function.comp_apply, id_eq]
    field_simp [hc.ne', hu0, hlogu, hlogcu]
  exact hPNT_real.comp tendsto_natCast_atTop_atTop

/-- Prime-count density in linear intervals $(\lfloor a k \rfloor, \lfloor b k \rfloor]$ for
$0 < a < b$: the ratio to $k / \log k$ converges to $b - a$. -/
theorem tendsto_card_primes_Ioc_mul_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ ↦
        (((Finset.Ioc ⌊a * (k : ℝ)⌋₊ ⌊b * (k : ℝ)⌋₊).filter Nat.Prime).card : ℝ) /
          ((k : ℝ) / Real.log (k : ℝ)))
      atTop (𝓝 (b - a)) := by
  have hsub := (tendsto_primeCounting_floor_mul_div (ha.trans hab)).sub
    (tendsto_primeCounting_floor_mul_div ha)
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_nn : 0 ≤ (b - a) * (k : ℝ) := mul_nonneg (sub_nonneg.mpr hab.le) hk_pos.le
  have hrew : b * (k : ℝ) = a * (k : ℝ) + (b - a) * (k : ℝ) := by ring
  rw [hrew, Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub (a * (k : ℝ)) hy_nn, sub_div]

private lemma tendsto_nat_div_log_atTop :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / Real.log (k : ℝ)) atTop atTop := by
  have hlog_lt : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ))
    have h2 : Real.log ((k : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log (k : ℝ) :=
      Real.log_rpow hk_pos (1 / 2 : ℝ)
    linarith
  have hrpow_tendsto : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hrpow_tendsto
  filter_upwards [eventually_ge_atTop 3, hlog_lt] with k hk hlog
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hsq : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  rw [le_div_iff₀ hlog_pos]
  calc ((1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) * Real.log (k : ℝ)
      ≤ ((1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) * (2 * (k : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ = (k : ℝ) := hsq

/-- For all sufficiently large $k$, there exist two distinct primes $p_1, p_2$ with
$k / 2 < p_i$ and $80 p_i \le 41 k$. -/
theorem eventually_exists_two_primes_half :
    ∀ᶠ k : ℕ in atTop, ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      k / 2 < p₁ ∧ 80 * p₁ ≤ 41 * k ∧ k / 2 < p₂ ∧ 80 * p₂ ≤ 41 * k := by
  have htend := tendsto_card_primes_Ioc_mul_div
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 41 / 80)
  have hdist := (Metric.tendsto_nhds.mp htend) (1 / 160) (by norm_num)
  have hbig := tendsto_nat_div_log_atTop.eventually (eventually_gt_atTop (400 : ℝ))
  filter_upwards [eventually_ge_atTop 4, hdist, hbig] with k hk hd hb
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hquot_pos : 0 < (k : ℝ) / Real.log (k : ℝ) := div_pos (by linarith) hlog_pos
  rw [Real.dist_eq] at hd
  have hlo : (1 / 160 : ℝ) ≤
      (((Finset.Ioc ⌊(1 / 2 : ℝ) * k⌋₊ ⌊(41 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) /
        ((k : ℝ) / Real.log (k : ℝ)) := by
    linarith [(abs_lt.mp hd).1]
  have hcard_gt : (2 : ℝ) <
      (((Finset.Ioc ⌊(1 / 2 : ℝ) * k⌋₊ ⌊(41 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) := by
    have hmul : (1 / 160 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) ≤
        (((Finset.Ioc ⌊(1 / 2 : ℝ) * k⌋₊ ⌊(41 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) :=
      (le_div_iff₀ hquot_pos).mp hlo
    linarith
  have hcard_lt :
      1 < ((Finset.Ioc ⌊(1 / 2 : ℝ) * k⌋₊ ⌊(41 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card :=
    Nat.cast_lt.mp (by linarith : ((1 : ℕ) : ℝ) < _)
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := Finset.one_lt_card.mp hcard_lt
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
  have hfloor_half : ⌊(1 / 2 : ℝ) * (k : ℝ)⌋₊ = k / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 : (k : ℝ) < ((2 * (k / 2 + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hbnd : ∀ p : ℕ, p ≤ ⌊(41 / 80 : ℝ) * (k : ℝ)⌋₊ → 80 * p ≤ 41 * k := by
    intro p hp
    have hle : (p : ℝ) ≤ (41 / 80 : ℝ) * (k : ℝ) :=
      (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
    exact_mod_cast (by linarith : (80 : ℝ) * (p : ℝ) ≤ (41 : ℝ) * (k : ℝ))
  refine ⟨p₁, p₂, hp₁.2, hp₂.2, hp_ne, ?_, hbnd p₁ hp₁.1.2, ?_, hbnd p₂ hp₂.1.2⟩
  · omega
  · omega

/-- For all sufficiently large $k$, there exist three pairwise distinct primes $q_1, q_2, q_3$ with
$39 k < 40 q_i$ and $80 q_i \le 79 k$. -/
theorem eventually_exists_three_primes_top :
    ∀ᶠ k : ℕ in atTop, ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      39 * k < 40 * q₁ ∧ 80 * q₁ ≤ 79 * k ∧
      39 * k < 40 * q₂ ∧ 80 * q₂ ≤ 79 * k ∧
      39 * k < 40 * q₃ ∧ 80 * q₃ ≤ 79 * k := by
  have htend := tendsto_card_primes_Ioc_mul_div
    (by norm_num : (0 : ℝ) < 39 / 40) (by norm_num : (39 / 40 : ℝ) < 79 / 80)
  have hdist := (Metric.tendsto_nhds.mp htend) (1 / 160) (by norm_num)
  have hbig := tendsto_nat_div_log_atTop.eventually (eventually_gt_atTop (600 : ℝ))
  filter_upwards [eventually_ge_atTop 4, hdist, hbig] with k hk hd hb
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hquot_pos : 0 < (k : ℝ) / Real.log (k : ℝ) := div_pos (by linarith) hlog_pos
  rw [Real.dist_eq] at hd
  have hlo : (1 / 160 : ℝ) ≤
      (((Finset.Ioc ⌊(39 / 40 : ℝ) * k⌋₊ ⌊(79 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) /
        ((k : ℝ) / Real.log (k : ℝ)) := by
    linarith [(abs_lt.mp hd).1]
  have hcard_gt : (3 : ℝ) <
      (((Finset.Ioc ⌊(39 / 40 : ℝ) * k⌋₊ ⌊(79 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) := by
    have hmul : (1 / 160 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) ≤
        (((Finset.Ioc ⌊(39 / 40 : ℝ) * k⌋₊ ⌊(79 / 80 : ℝ) * k⌋₊).filter Nat.Prime).card : ℝ) :=
      (le_div_iff₀ hquot_pos).mp hlo
    linarith
  set S := (Finset.Ioc ⌊(39 / 40 : ℝ) * k⌋₊ ⌊(79 / 80 : ℝ) * k⌋₊).filter Nat.Prime
  have hcard3 : 3 ≤ S.card := by
    have : (2 : ℝ) < (S.card : ℝ) := by linarith
    have : 2 < S.card := by exact_mod_cast this
    omega
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard2 : 2 ≤ (S.erase q₁).card := by
    rw [Finset.card_erase_of_mem hq₁]; omega
  obtain ⟨q₂, hq₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase q₁).card)
  obtain ⟨hq₂₁, hq₂⟩ := Finset.mem_erase.mp hq₂_er
  have hcard1 : 1 ≤ ((S.erase q₁).erase q₂).card := by
    rw [Finset.card_erase_of_mem hq₂_er]; omega
  obtain ⟨q₃, hq₃_er⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase q₁).erase q₂).card)
  obtain ⟨hq₃₂, hq₃_er₁⟩ := Finset.mem_erase.mp hq₃_er
  obtain ⟨hq₃₁, hq₃⟩ := Finset.mem_erase.mp hq₃_er₁
  have hprop : ∀ q ∈ S, q.Prime ∧ 39 * k < 40 * q ∧ 80 * q ≤ 79 * k := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hgt : (39 / 40 : ℝ) * (k : ℝ) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq.1.1
    have hle : (q : ℝ) ≤ (79 / 80 : ℝ) * (k : ℝ) :=
      (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (by positivity))
    refine ⟨hq.2, ?_, ?_⟩
    · exact_mod_cast (by linarith : (39 : ℝ) * (k : ℝ) < (40 : ℝ) * (q : ℝ))
    · exact_mod_cast (by linarith : (80 : ℝ) * (q : ℝ) ≤ (79 : ℝ) * (k : ℝ))
  obtain ⟨hp₁, hlo₁, hhi₁⟩ := hprop q₁ hq₁
  obtain ⟨hp₂, hlo₂, hhi₂⟩ := hprop q₂ hq₂
  obtain ⟨hp₃, hlo₃, hhi₃⟩ := hprop q₃ hq₃
  exact ⟨q₁, q₂, q₃, hp₁, hp₂, hp₃, hq₂₁.symm, hq₃₁.symm, hq₃₂.symm,
    hlo₁, hhi₁, hlo₂, hhi₂, hlo₃, hhi₃⟩

/-! ### Elementary Exponential & Product Ratio Bounds -/

private lemma one_fourth_le_div_add_one_pow {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hexp_one : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_half
      linarith
    calc Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul h1 h1 (Real.exp_nonneg _) zero_le_two
      _ = 4 := by norm_num
  have hbase_pos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  have hpow_le : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ 4 := by
    have hstep : ((k : ℝ) + 1) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hrew : ((k : ℝ) + 1) / (k : ℝ) = 1 / (k : ℝ) + 1 := by
        field_simp [hk_ne]
        ring
      rw [hrew]
      exact Real.add_one_le_exp (1 / (k : ℝ))
    calc (((k : ℝ) + 1) / (k : ℝ)) ^ k
        ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ hbase_pos.le hstep k
      _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
      _ ≤ 4 := hexp_one
  have hinv_pow : ((((k : ℝ) + 1) / (k : ℝ)) ^ k)⁻¹ = ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
    rw [← inv_pow, inv_div]
  rw [← hinv_pow]
  have hanti := inv_anti₀ (pow_pos hbase_pos k) hpow_le
  linarith

private lemma sq_add_two_lt_two_pow {m : ℕ} (hm : 7 ≤ m) : (m + 2) ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    nlinarith

private lemma mod_eq_sub_of_half_lt {k p : ℕ} (hph : k / 2 < p) (hpk : p ≤ k) :
    k % p = k - p := by
  have hdiv1 : k / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have heq := Nat.div_add_mod k p
  rw [hdiv1, mul_one] at heq
  omega

private lemma sqrt_lt_half {k : ℕ} (hk : 1000 ≤ k) : k.sqrt < k / 2 := by
  rw [Nat.sqrt_lt]
  have hhalf : 500 ≤ k / 2 := by omega
  have hk2 : k ≤ 2 * (k / 2) + 1 := by omega
  nlinarith

private lemma add_lt_of_mod_eq_one_and_zero {x y k m : ℕ}
    (hk : k + 4 < m) (hx : x % m = 1) (hy : y % m = 0) (hxy : x < y) :
    x + k < y := by
  have hx_div := Nat.div_add_mod x m
  have hy_div := Nat.div_add_mod y m
  rw [hx] at hx_div
  rw [hy, add_zero] at hy_div
  have hquot : x / m < y / m := by nlinarith
  nlinarith

private lemma exists_upper_target_y {C k p₁ p₂ : ℕ} (hC : 1 ≤ C) (hk1000 : 1000 ≤ k)
    (hkC : 1000 * C ≤ k) (hM_big : 400 * C * k < Nat.lcmUpto k)
    (hp₁_prime : p₁.Prime) (hp₂_prime : p₂.Prime) (hp_ne : p₁ ≠ p₂)
    (hp₁_half : k / 2 < p₁) (hp₁_top : 80 * p₁ ≤ 41 * k)
    (hp₂_half : k / 2 < p₂) (hp₂_top : 80 * p₂ ≤ 41 * k) :
    ∃ y : ℕ, Nat.lcmUpto k / (5 * C) + Nat.lcmUpto k / (5 * C * k) + 1 ≤ y ∧
      y + k < Nat.lcmUpto k / (4 * C) ∧
      y % smallPrimePowProd k = 0 ∧
      ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → y % p = 0 ∨ p - k % p ≤ y % p := by
  have hp₁_lo : k.sqrt < p₁ := (sqrt_lt_half hk1000).trans hp₁_half
  have hp₂_lo : k.sqrt < p₂ := (sqrt_lt_half hk1000).trans hp₂_half
  have hp₁_hi : p₁ ≤ k := by omega
  have hp₂_hi : p₂ ≤ k := by omega
  have hB₁_size : (1 - (1 / 20 : ℝ)) * (p₁ : ℝ) ≤ ((p₁ - (p₁ - k % p₁) + 1 : ℕ) : ℝ) := by
    rw [mod_eq_sub_of_half_lt hp₁_half hp₁_hi]
    have hcast : ((k - p₁ + 1 : ℕ) : ℝ) ≤ ((p₁ - (p₁ - (k - p₁)) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hk_sub : (k : ℝ) - (p₁ : ℝ) + 1 ≤ ((k - p₁ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hp₁_hi, Nat.cast_one]
    have hp1_real : (80 : ℝ) * (p₁ : ℝ) ≤ (41 : ℝ) * (k : ℝ) := by exact_mod_cast hp₁_top
    linarith
  have hB₂_size : (1 - (1 / 20 : ℝ)) * (p₂ : ℝ) ≤ ((p₂ - (p₂ - k % p₂) + 1 : ℕ) : ℝ) := by
    rw [mod_eq_sub_of_half_lt hp₂_half hp₂_hi]
    have hcast : ((k - p₂ + 1 : ℕ) : ℝ) ≤ ((p₂ - (p₂ - (k - p₂)) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hk_sub : (k : ℝ) - (p₂ : ℝ) + 1 ≤ ((k - p₂ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hp₂_hi, Nat.cast_one]
    have hp2_real : (80 : ℝ) * (p₂ : ℝ) ≤ (41 : ℝ) * (k : ℝ) := by exact_mod_cast hp₂_top
    linarith
  let ny := k / 16
  let L₀y := Nat.lcmUpto k / (5 * C) + Nat.lcmUpto k / (5 * C * k) + 1
  have hny_gt : (1 / 20 : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) < (ny : ℝ) := by
    have hp1_r : (80 : ℝ) * (p₁ : ℝ) ≤ (41 : ℝ) * (k : ℝ) := by exact_mod_cast hp₁_top
    have hp2_r : (80 : ℝ) * (p₂ : ℝ) ≤ (41 : ℝ) * (k : ℝ) := by exact_mod_cast hp₂_top
    have hny_r : (k : ℝ) ≤ ((16 * ny + 15 : ℕ) : ℝ) := by
      dsimp only [ny]
      exact Nat.cast_le.mpr (by omega)
    push_cast at hny_r
    have hk_r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
    linarith
  have hnyQ_le : ny * (Nat.lcmUpto k / (p₁ * p₂)) ≤ Nat.lcmUpto k / (4 * k) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)]
    have hk_lt_2p1 : k < 2 * p₁ := by omega
    have hk_lt_2p2 : k < 2 * p₂ := by omega
    have h16 : 16 * (ny * (Nat.lcmUpto k / (p₁ * p₂)) * (4 * k)) ≤ 16 * Nat.lcmUpto k := by
      calc 16 * (ny * (Nat.lcmUpto k / (p₁ * p₂)) * (4 * k))
          = (16 * ny) * (4 * k) * (Nat.lcmUpto k / (p₁ * p₂)) := by ring
        _ ≤ k * (4 * k) * (Nat.lcmUpto k / (p₁ * p₂)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_div_le k 16))
        _ = (2 * k) * (2 * k) * (Nat.lcmUpto k / (p₁ * p₂)) := by ring
        _ ≤ (4 * p₁) * (4 * p₂) * (Nat.lcmUpto k / (p₁ * p₂)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = 16 * ((p₁ * p₂) * (Nat.lcmUpto k / (p₁ * p₂))) := by ring
        _ ≤ 16 * Nat.lcmUpto k :=
            Nat.mul_le_mul_left 16 (Nat.mul_div_le (Nat.lcmUpto k) (p₁ * p₂))
    exact Nat.le_of_mul_le_mul_left h16 (by omega)
  have hL₀y_hi : L₀y + ny * (Nat.lcmUpto k / (p₁ * p₂)) + k < Nat.lcmUpto k / (4 * C) := by
    rw [Nat.lt_div_iff_mul_lt (by omega : 0 < 4 * C)]
    have hd1 : 5 * (Nat.lcmUpto k / (5 * C) * (4 * C)) ≤ 4 * Nat.lcmUpto k := by
      calc 5 * (Nat.lcmUpto k / (5 * C) * (4 * C))
          = 4 * ((5 * C) * (Nat.lcmUpto k / (5 * C))) := by ring
        _ ≤ 4 * Nat.lcmUpto k := Nat.mul_le_mul_left 4 (Nat.mul_div_le (Nat.lcmUpto k) (5 * C))
    have h5Ck_ge : 80 * C ≤ 5 * C * k := by nlinarith
    have hd2 : 20 * (Nat.lcmUpto k / (5 * C * k) * (4 * C)) ≤ Nat.lcmUpto k := by
      calc 20 * (Nat.lcmUpto k / (5 * C * k) * (4 * C))
          = 80 * C * (Nat.lcmUpto k / (5 * C * k)) := by ring
        _ ≤ (5 * C * k) * (Nat.lcmUpto k / (5 * C * k)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ Nat.lcmUpto k := Nat.mul_div_le (Nat.lcmUpto k) (5 * C * k)
    have h4k_ge : 80 * C ≤ 4 * k := by omega
    have hd3 : 20 * (ny * (Nat.lcmUpto k / (p₁ * p₂)) * (4 * C)) ≤ Nat.lcmUpto k := by
      calc 20 * (ny * (Nat.lcmUpto k / (p₁ * p₂)) * (4 * C))
          = 80 * C * (ny * (Nat.lcmUpto k / (p₁ * p₂))) := by ring
        _ ≤ (4 * k) * (Nat.lcmUpto k / (4 * k)) :=
            Nat.mul_le_mul (by omega) hnyQ_le
        _ ≤ Nat.lcmUpto k := Nat.mul_div_le (Nat.lcmUpto k) (4 * k)
    have hd4 : 20 * ((1 + k + 1) * (4 * C)) ≤ Nat.lcmUpto k := by
      have hk2_le : 80 * C * (k + 2) ≤ 400 * C * k := by nlinarith
      calc 20 * ((1 + k + 1) * (4 * C))
          = 80 * C * (k + 2) := by ring
        _ ≤ 400 * C * k := hk2_le
        _ ≤ Nat.lcmUpto k := hM_big.le
    have hd1_20 : 20 * (Nat.lcmUpto k / (5 * C) * (4 * C)) ≤ 16 * Nat.lcmUpto k := by
      calc 20 * (Nat.lcmUpto k / (5 * C) * (4 * C))
          = 16 * ((5 * C) * (Nat.lcmUpto k / (5 * C))) := by ring
        _ ≤ 16 * Nat.lcmUpto k := Nat.mul_le_mul_left 16 (Nat.mul_div_le (Nat.lcmUpto k) (5 * C))
    have h20 : 20 * ((L₀y + ny * (Nat.lcmUpto k / (p₁ * p₂)) + k) * (4 * C) + 4 * C) ≤
        20 * Nat.lcmUpto k := by
      dsimp only [L₀y]
      linarith
    have h1 : (L₀y + ny * (Nat.lcmUpto k / (p₁ * p₂)) + k) * (4 * C) + 4 * C ≤ Nat.lcmUpto k :=
      Nat.le_of_mul_le_mul_left h20 (by omega)
    have h4C_le : 4 * C ≤ Nat.lcmUpto k := by nlinarith
    omega
  have hhi_y : L₀y + ny * (Nat.lcmUpto k / (p₁ * p₂)) ≤ Nat.lcmUpto k := by
    have hdiv_le : Nat.lcmUpto k / (4 * C) ≤ Nat.lcmUpto k := Nat.div_le_self _ (4 * C)
    omega
  obtain ⟨y, hy_lo, hy_hi, hym, hyp⟩ := exists_crt_upper_in_interval (by omega)
    hp₁_prime hp₂_prime hp_ne hp₁_lo hp₁_hi hp₂_lo hp₂_hi hB₁_size hB₂_size
    hny_gt (by dsimp only [ny]; omega) (by dsimp only [ny]; omega) hhi_y
  exact ⟨y, hy_lo, by omega, hym, hyp⟩

private lemma exists_lower_target_x {C k y q₁ q₂ q₃ : ℕ} (hC : 1 ≤ C) (hk1000 : 1000 ≤ k)
    (hkC : 1000 * C ≤ k)
    (hy_lo : Nat.lcmUpto k / (5 * C) + Nat.lcmUpto k / (5 * C * k) + 1 ≤ y)
    (hy_hi : y ≤ Nat.lcmUpto k)
    (hq₁_prime : q₁.Prime) (hq₂_prime : q₂.Prime) (hq₃_prime : q₃.Prime)
    (hq₁₂ : q₁ ≠ q₂) (hq₁₃ : q₁ ≠ q₃) (hq₂₃ : q₂ ≠ q₃)
    (hq₁_bot : 39 * k < 40 * q₁) (hq₁_top : 80 * q₁ ≤ 79 * k)
    (hq₂_bot : 39 * k < 40 * q₂) (hq₂_top : 80 * q₂ ≤ 79 * k)
    (hq₃_bot : 39 * k < 40 * q₃) (hq₃_top : 80 * q₃ ≤ 79 * k) :
    ∃ x : ℕ, y - Nat.lcmUpto k / (5 * C * k) ≤ x ∧ x < y ∧
      x % smallPrimePowProd k = 1 % smallPrimePowProd k ∧
      ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → 1 ≤ x % p ∧ x % p ≤ p - k % p := by
  have hq₁_half : k / 2 < q₁ := by omega
  have hq₂_half : k / 2 < q₂ := by omega
  have hq₃_half : k / 2 < q₃ := by omega
  have hq₁_lo : k.sqrt < q₁ := (sqrt_lt_half hk1000).trans hq₁_half
  have hq₂_lo : k.sqrt < q₂ := (sqrt_lt_half hk1000).trans hq₂_half
  have hq₃_lo : k.sqrt < q₃ := (sqrt_lt_half hk1000).trans hq₃_half
  have hq₁_hi : q₁ < k := by omega
  have hq₂_hi : q₂ < k := by omega
  have hq₃_hi : q₃ < k := by omega
  have hA_size : ∀ q : ℕ, 39 * k < 40 * q → q < k →
      (1 - (1 / 20 : ℝ)) * (q : ℝ) ≤ ((q - k % q : ℕ) : ℝ) := by
    intro q hbot htop
    rw [mod_eq_sub_of_half_lt (by omega) htop.le]
    have hcast : ((2 * q - k : ℕ) : ℝ) ≤ ((q - (k - q) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hsub : (2 : ℝ) * (q : ℝ) - (k : ℝ) ≤ ((2 * q - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hbot_r : (39 : ℝ) * (k : ℝ) < (40 : ℝ) * (q : ℝ) := by exact_mod_cast hbot
    linarith
  let nx := k / 6
  let Qx := Nat.lcmUpto k / (q₁ * q₂ * q₃)
  have hnx_gt : (1 / 20 : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ) + (q₃ : ℝ)) < (nx : ℝ) := by
    have hq1_r : (q₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hq₁_hi.le
    have hq2_r : (q₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hq₂_hi.le
    have hq3_r : (q₃ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hq₃_hi.le
    have hnx_r : (k : ℝ) ≤ ((6 * nx + 5 : ℕ) : ℝ) := by
      dsimp only [nx]
      exact Nat.cast_le.mpr (by omega)
    push_cast at hnx_r
    have hk_r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
    linarith
  have hnxQx_le : nx * Qx ≤ Nat.lcmUpto k / (5 * C * k) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 5 * C * k)]
    have hq123 : k ^ 3 ≤ 2 * (q₁ * q₂ * q₃) := by
      have h12 : (39 * k) * (39 * k) ≤ (40 * q₁) * (40 * q₂) :=
        Nat.mul_le_mul hq₁_bot.le hq₂_bot.le
      have h123 : ((39 * k) * (39 * k)) * (39 * k) ≤ ((40 * q₁) * (40 * q₂)) * (40 * q₃) :=
        Nat.mul_le_mul h12 hq₃_bot.le
      nlinarith
    have h6 : 6 * (nx * Qx * (5 * C * k)) ≤ 6 * Nat.lcmUpto k := by
      calc 6 * (nx * Qx * (5 * C * k))
          = (6 * nx) * (5 * C * k) * Qx := by ring
        _ ≤ k * (k ^ 2) * Qx :=
            Nat.mul_le_mul_right Qx (Nat.mul_le_mul (Nat.mul_div_le k 6) (by nlinarith))
        _ = (k ^ 3) * Qx := by ring
        _ ≤ (2 * (q₁ * q₂ * q₃)) * Qx := Nat.mul_le_mul_right Qx hq123
        _ = 2 * ((q₁ * q₂ * q₃) * Qx) := by ring
        _ ≤ 2 * Nat.lcmUpto k := Nat.mul_le_mul_left 2 (Nat.mul_div_le (Nat.lcmUpto k) _)
        _ ≤ 6 * Nat.lcmUpto k := by omega
    exact Nat.le_of_mul_le_mul_left h6 (by omega)
  let L₀x := y - nx * Qx
  have hy_gt_nxQx : nx * Qx < y := by
    have hdiv_le : Nat.lcmUpto k / (5 * C * k) ≤ Nat.lcmUpto k / (5 * C) :=
      Nat.div_le_div_left (by nlinarith : 5 * C ≤ 5 * C * k) (by omega : 0 < 5 * C)
    omega
  have hL₀x_pos : 1 ≤ L₀x := by dsimp only [L₀x]; omega
  have hhi_x : L₀x + nx * (Nat.lcmUpto k / (q₁ * q₂ * q₃)) ≤ Nat.lcmUpto k := by
    have heq_y : L₀x + nx * Qx = y := Nat.sub_add_cancel hy_gt_nxQx.le
    change L₀x + nx * Qx ≤ Nat.lcmUpto k
    omega
  have hnx_le₁ : nx ≤ q₁ := by dsimp only [nx]; omega
  have hnx_le₂ : nx ≤ q₂ := by dsimp only [nx]; omega
  have hnx_le₃ : nx ≤ q₃ := by dsimp only [nx]; omega
  obtain ⟨x, hx_lo, hx_hi, hxm, hxp⟩ := exists_crt_lower_in_interval (by omega) hL₀x_pos
    hq₁_prime hq₂_prime hq₃_prime hq₁₂ hq₁₃ hq₂₃ hq₁_lo hq₁_half hq₁_hi
    hq₂_lo hq₂_half hq₂_hi hq₃_lo hq₃_half hq₃_hi
    (hA_size q₁ hq₁_bot hq₁_hi) (hA_size q₂ hq₂_bot hq₂_hi) (hA_size q₃ hq₃_bot hq₃_hi)
    hnx_gt hnx_le₁ hnx_le₂ hnx_le₃ hhi_x
  have heq_y : L₀x + nx * Qx = y := Nat.sub_add_cancel hy_gt_nxQx.le
  change x < L₀x + nx * Qx at hx_hi
  exact ⟨x, by dsimp only [L₀x] at hx_lo; omega, by omega, hxm, hxp⟩

private lemma consecLcm_gt_of_bounds {C k x y : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hx_pos : 0 < x) (hxy : x < y)
    (hx_lower : Nat.lcmUpto k / (5 * C) ≤ x)
    (hy_sub_x : y - x ≤ Nat.lcmUpto k / (5 * C * k))
    (hyk_lt : y + k < Nat.lcmUpto k / (4 * C))
    (hid : consecLcm x k * ∏ i ∈ Finset.range (k + 1), (y + i) =
      Nat.lcmUpto k * consecLcm y (k + 1) * ∏ i ∈ Finset.range k, (x + i)) :
    consecLcm x k > C * consecLcm y (k + 1) := by
  set M := Nat.lcmUpto k
  have hpy_split : ∏ i ∈ Finset.range (k + 1), (y + i) =
      (∏ i ∈ Finset.range k, (y + i)) * (y + k) :=
    Finset.prod_range_succ (fun i ↦ y + i) k
  rw [hpy_split] at hid
  set px_k := ∏ i ∈ Finset.range k, (x + i)
  set py_k := ∏ i ∈ Finset.range k, (y + i)
  have hpy_pos : 0 < py_k := Finset.prod_pos fun _ _ ↦ by omega
  have hly_pos : 0 < consecLcm y (k + 1) := consecLcm_pos (by omega)
  have hratio_xy : (k : ℝ) / ((k : ℝ) + 1) ≤ (x : ℝ) / (y : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))]
    have hmul_gap : k * (y - x) ≤ x := by
      have h1 : k * (M / (5 * C * k)) ≤ M / (5 * C) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 5 * C)]
        have h2 : (5 * C * k) * (M / (5 * C * k)) ≤ M := Nat.mul_div_le M _
        nlinarith
      nlinarith
    have hnat_ineq : k * y ≤ x * (k + 1) := by
      have : y = x + (y - x) := (Nat.add_sub_cancel' hxy.le).symm
      nlinarith
    exact_mod_cast hnat_ineq
  have hprod_nat : x ^ k * py_k ≤ px_k * y ^ k := by
    have hmul_lhs : x ^ k * py_k = ∏ i ∈ Finset.range k, (x * (y + i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hmul_rhs : px_k * y ^ k = ∏ i ∈ Finset.range k, ((x + i) * y) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hmul_lhs, hmul_rhs]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    nlinarith
  have hprod_ratio : ((k : ℝ) / ((k : ℝ) + 1)) ^ k ≤ (px_k : ℝ) / (py_k : ℝ) := by
    have hpow_le : ((x : ℝ) / (y : ℝ)) ^ k ≤ (px_k : ℝ) / (py_k : ℝ) := by
      rw [div_pow,
        div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega : 0 < y)) k)
          (Nat.cast_pos.mpr hpy_pos)]
      exact_mod_cast hprod_nat
    exact (pow_le_pow_left₀ (by positivity) hratio_xy k).trans hpow_le
  have hpy_le_4px : (py_k : ℝ) ≤ 4 * (px_k : ℝ) := by
    have h14 : (1 / 4 : ℝ) ≤ (px_k : ℝ) / (py_k : ℝ) :=
      (one_fourth_le_div_add_one_pow hk).trans hprod_ratio
    rw [div_le_div_iff₀ zero_lt_four (Nat.cast_pos.mpr hpy_pos)] at h14
    linarith
  have hM_gt_4C : 4 * C * (y + k) < M := by
    have h1 := (Nat.lt_div_iff_mul_lt (by omega : 0 < 4 * C)).mp hyk_lt
    rw [mul_comm (4 * C)]
    omega
  have hM_gt_4C_r : (4 : ℝ) * (C : ℝ) * ((y : ℝ) + (k : ℝ)) < (M : ℝ) := by
    exact_mod_cast hM_gt_4C
  have hid_r : (consecLcm x k : ℝ) * ((py_k : ℝ) * ((y : ℝ) + (k : ℝ))) =
      (M : ℝ) * (consecLcm y (k + 1) : ℝ) * (px_k : ℝ) := by
    exact_mod_cast hid
  have hfinal_r : ((C * consecLcm y (k + 1) : ℕ) : ℝ) * ((py_k : ℝ) * ((y : ℝ) + (k : ℝ))) <
      (consecLcm x k : ℝ) * ((py_k : ℝ) * ((y : ℝ) + (k : ℝ))) := by
    rw [hid_r, Nat.cast_mul]
    have hcy_nn : (0 : ℝ) ≤ (C : ℝ) * ((y : ℝ) + (k : ℝ)) := by positivity
    have hstep1 : (C : ℝ) * (consecLcm y (k + 1) : ℝ) * ((py_k : ℝ) * ((y : ℝ) + (k : ℝ))) ≤
        ((4 : ℝ) * (C : ℝ) * ((y : ℝ) + (k : ℝ))) * (consecLcm y (k + 1) : ℝ) * (px_k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hpy_le_4px hcy_nn
      have hly_nn : (0 : ℝ) ≤ (consecLcm y (k + 1) : ℝ) := Nat.cast_nonneg _
      have hmul2 := mul_le_mul_of_nonneg_right hmul hly_nn
      linarith
    have hpx_pos_r : (0 : ℝ) < (px_k : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ by omega)
    have hly_pos_r : (0 : ℝ) < (consecLcm y (k + 1) : ℝ) := Nat.cast_pos.mpr hly_pos
    have hstep2 :
        ((4 : ℝ) * (C : ℝ) * ((y : ℝ) + (k : ℝ))) * (consecLcm y (k + 1) : ℝ) * (px_k : ℝ) <
          (M : ℝ) * (consecLcm y (k + 1) : ℝ) * (px_k : ℝ) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hM_gt_4C_r hly_pos_r) hpx_pos_r
    linarith
  have hden_pos : (0 : ℝ) < (py_k : ℝ) * ((y : ℝ) + (k : ℝ)) := by positivity
  have hlt_r : ((C * consecLcm y (k + 1) : ℕ) : ℝ) < (consecLcm x k : ℝ) :=
    lt_of_mul_lt_mul_right hfinal_r hden_pos.le
  exact Nat.cast_lt.mp hlt_r

/-! ### Theorem 1 and Erdős' Question -/

/-- Theorem 1 (`\label{thr:main}`, `main.tex` lines 126–130): for every integer constant $C \ge 1$
and every sufficiently large $k$, there exist positive integers $0 < x < y$ with $y > x + k$ such
that
$$\mathrm{lcm}\{x, x + 1, \dots, x + k - 1\} > C \cdot \mathrm{lcm}\{y, y + 1, \dots, y + k\}.$$ -/
theorem resolution_erdos_consecutive_lcm {C : ℕ} (hC : 1 ≤ C) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + k < y ∧
        consecLcm x k > C * consecLcm y (k + 1) := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp eventually_exists_two_primes_half
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp eventually_exists_three_primes_top
  refine ⟨max (max K₁ K₂) (max 1000 (1000 * C)), fun k hk ↦ ?_⟩
  have hk₁ : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_left _ _)).trans hk
  have hk₂ : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_left _ _)).trans hk
  have hk1000 : 1000 ≤ k := ((le_max_left 1000 (1000 * C)).trans (le_max_right _ _)).trans hk
  have hkC : 1000 * C ≤ k := ((le_max_right 1000 (1000 * C)).trans (le_max_right _ _)).trans hk
  obtain ⟨p₁, p₂, hp₁_prime, hp₂_prime, hp_ne, hp₁_half, hp₁_top, hp₂_half, hp₂_top⟩ := hK₁ k hk₁
  obtain ⟨q₁, q₂, q₃, hq₁_prime, hq₂_prime, hq₃_prime, hq₁₂, hq₁₃, hq₂₃,
    hq₁_bot, hq₁_top, hq₂_bot, hq₂_top, hq₃_bot, hq₃_top⟩ := hK₂ k hk₂
  have hsqrt_ge : 31 ≤ k.sqrt := (Nat.le_sqrt).mpr (by omega)
  have hk_lt_sqrt_sq : k < (k.sqrt + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt k
    nlinarith
  have hm_gt : k + 4 < smallPrimePowProd k := by
    have hpow_le : 2 ^ k.sqrt ≤ Nat.lcmUpto k.sqrt :=
      Chebyshev.two_pow_le_lcmUpto (by omega)
    have hsq_lt : (k.sqrt + 2) ^ 2 < 2 ^ k.sqrt := sq_add_two_lt_two_pow (by omega)
    have hm_ge := lcmUpto_sqrt_le_smallPrimePowProd k
    nlinarith
  have hM_big : 400 * C * k < Nat.lcmUpto k := by
    have hsq : k ^ 2 < 2 ^ (k - 2) := by
      have := sq_add_two_lt_two_pow (m := k - 2) (by omega)
      have heq : k - 2 + 2 = k := by omega
      rwa [heq] at this
    have hpow : 2 ^ (k - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h2k : 2 ^ k ≤ Nat.lcmUpto k := Chebyshev.two_pow_le_lcmUpto (by omega)
    nlinarith
  obtain ⟨y, hy_lo, hyk_lt, hym, hyp⟩ := exists_upper_target_y hC hk1000 hkC hM_big
    hp₁_prime hp₂_prime hp_ne hp₁_half hp₁_top hp₂_half hp₂_top
  have hy_le_M : y ≤ Nat.lcmUpto k := by
    have hdiv_le : Nat.lcmUpto k / (4 * C) ≤ Nat.lcmUpto k := Nat.div_le_self _ (4 * C)
    omega
  obtain ⟨x, hx_lo, hxy, hxm, hxp⟩ := exists_lower_target_x hC hk1000 hkC hy_lo hy_le_M
    hq₁_prime hq₂_prime hq₃_prime hq₁₂ hq₁₃ hq₂₃
    hq₁_bot hq₁_top hq₂_bot hq₂_top hq₃_bot hq₃_top
  have hx_pos : 0 < x := by
    have hdiv_le : Nat.lcmUpto k / (5 * C * k) ≤ Nat.lcmUpto k / (5 * C) :=
      Nat.div_le_div_left (by nlinarith : 5 * C ≤ 5 * C * k) (by omega : 0 < 5 * C)
    omega
  have hm1 : 1 % smallPrimePowProd k = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hm1] at hxm
  have hxy_gap : x + k < y := add_lt_of_mod_eq_one_and_zero hm_gt hxm hym hxy
  have hid := prod_consecLcm_identity (by omega : 1 ≤ k) hx_pos (by omega : 0 < y)
    (by omega) hym hxp hyp
  exact ⟨x, y, hx_pos, hxy, hxy_gap,
    consecLcm_gt_of_bounds hC (by omega) hx_pos hxy (by omega) (by omega) hyk_lt hid⟩

/-- Affirmative resolution of Erdős' 1979 question (`\label{sec:intro}`, lines 120–122):
there exist infinitely many triples $(k, x, y)$ with $0 < x < y$ and $y > x + k$ such that
$\mathrm{lcm}\{x, \dots, x + k - 1\} > \mathrm{lcm}\{y, \dots, y + k\}$. -/
theorem infinitely_many_consecutive_lcm_reversals (N : ℕ) :
    ∃ k x y : ℕ, N ≤ k ∧ 1 ≤ k ∧ 0 < x ∧ x < y ∧ x + k < y ∧
      consecLcm x k > consecLcm y (k + 1) := by
  obtain ⟨K₀, hK₀⟩ := resolution_erdos_consecutive_lcm (C := 1) le_rfl
  let k := max (max N 1) K₀
  obtain ⟨x, y, hx, hxy, hgap, hlcm⟩ := hK₀ k (le_max_right _ _)
  exact ⟨k, x, y, (le_max_left N 1).trans (le_max_left _ _),
    (le_max_right N 1).trans (le_max_left _ _), hx, hxy, hgap, by simpa using hlcm⟩

end Papers.arxiv_2410_09138
