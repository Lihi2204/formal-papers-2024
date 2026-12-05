module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales-Ponce, "Linear Search for an Escaping Target with
   Unknown Speed", arXiv:2404.14300, https://arxiv.org/abs/2404.14300. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_14300.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_14300.FiniteDiff

/-!
# Known-Distance Upper Bound (Algorithm 1 and Theorem 2)

This module formalizes Section 2.2 of
J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce,
*Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Main definitions

- `alg1Evas`: the evasiveness sequence `u_i = 2^{3 * 2^i * √(i + 1) - 1}` of Algorithm 1
  (`alg:no_speed:upper:sqrt_for_upbound`, `main.tex:416-432`).
- `alg1Zigzag` and `alg1Strategy`: Algorithm 1 as a `ZigzagStrategy` and as a concrete
  unit-speed `Strategy` for any known starting distance `d > 0`.
- `alg1UpperBound`: the upper-bound function `F(u) = 56.18 * u^{4 - (log_2 log_2 u)^{-2}}`.

## Main results

- `ZigzagStrategy.competitiveRatio_le_of_key_pts`: Lemma 6 (`lem:no_speed:upper:only_key_pts`),
  reducing `CR_A(u) ≤ F(u)` for all `u > u_k` to the key-point inequalities
  `1 + (2 / d) * s_{i+1} ≤ F(u_i)` for `i ≥ k`.
- `ZigzagStrategy.cumDist_le_pow_mul_prod`: Lemma 7 (`lem:sum_leq_prod`),
  `s_i ≤ 2^{i+1} * d * ∏_{j=0}^i u_j` for all `i ≥ 0`.
- `alg1_competitiveRatio_eq_nine`, `alg1_competitiveRatio_le`, and `theorem_nospeed_upbound`:
  Theorem 2 (`thm:nospeed_upbound`), proving `CR_{A_1}(u) = 9` for `1 ≤ u ≤ 4` and
  `CR_{A_1}(u) ≤ 56.18 * u^{4 - (log_2 log_2 u)^{-2}}` for `u > 4`.
-/

public section

namespace Papers.arxiv_2404_14300

open Filter
open scoped NNReal

/-! ### Lemmas 6 and 7 -/

namespace ZigzagStrategy

/-- **Lemma 6** (`lem:no_speed:upper:only_key_pts`, `main.tex:468-502`):
for a zigzag strategy whose evasiveness sequence `(u_i)` is strictly increasing, a round `k`,
and a function `F` increasing on `[u_k, ∞)`, if `1 + (2 / d) * s_{i+1} ≤ F(u_i)` for all
`i ≥ k`, then `CR_A(u) ≤ F(u)` for all `u > u_k`. -/
theorem competitiveRatio_le_of_key_pts (Z : ZigzagStrategy) (hstrict : StrictMono Z.evas)
    (k : ℕ) {F : ℝ → ℝ} (hF : MonotoneOn F (Set.Ici (Z.evas k)))
    (hkey : ∀ i ≥ k, 1 + 2 / Z.d * Z.cumDist (i + 2) ≤ F (Z.evas i))
    {u : ℝ} (hu : Z.evas k < u) :
    competitiveRatio Z.toStrategy u Z.d ≤ F u := by
  have hu1 : 1 ≤ u := le_trans (Z.one_le_evas k) (le_of_lt hu)
  refine competitiveRatio_le_of_sides fun σ ↦ ?_
  rw [Z.competitiveRatioSide_eq σ hu1]
  set r := Z.catchRound σ u
  have hr_spec : r % 2 = (σ : ℕ) ∧ u ≤ Z.evas r := Z.catchRound_spec σ u
  have hk_lt_r : k < r := by
    by_contra hle
    push Not at hle
    have := hstrict.monotone hle
    linarith [hr_spec.2]
  by_cases hr_eq : r = k + 1
  · rw [hr_eq]
    have hs_mono : Z.cumDist (k + 1) ≤ Z.cumDist (k + 2) := Z.cumDist_mono (by omega)
    have h1 : 1 + 2 / Z.d * Z.cumDist (k + 1) ≤ 1 + 2 / Z.d * Z.cumDist (k + 2) := by
      have hpos : 0 ≤ 2 / Z.d := le_of_lt (div_pos two_pos Z.d_pos)
      nlinarith
    have h2 : F (Z.evas k) ≤ F u := hF le_rfl (le_of_lt hu) (le_of_lt hu)
    exact le_trans h1 (le_trans (hkey k le_rfl) h2)
  · have hr_ge : k + 2 ≤ r := by omega
    set i : ℕ := r - 2
    have hi_ge : k ≤ i := by omega
    have hi_add : i + 2 = r := by omega
    have hi_par : i % 2 = (σ : ℕ) := by
      have : (i + 2) % 2 = (σ : ℕ) := hi_add ▸ hr_spec.1
      omega
    have hui_lt : Z.evas i < u := Z.catchRound_min σ u (j := i) (by omega) hi_par
    have huk_le_ui : Z.evas k ≤ Z.evas i := hstrict.monotone hi_ge
    rw [← hi_add]
    exact le_trans (hkey i hi_ge) (hF huk_le_ui (le_of_lt hu) (le_of_lt hui_lt))

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem cumDist_le_pow_sub_one_mul_prod (Z : ZigzagStrategy) (i : ℕ) :
    Z.cumDist (i + 1) ≤
      ((2 : ℝ) ^ (i + 1) - 1) * Z.d * ∏ j ∈ Finset.range (i + 1), Z.evas j := by
  induction i with
  | zero =>
    rw [Z.cumDist_one, Finset.prod_range_one]
    norm_num
    ring_nf
    exact le_rfl
  | succ i ih =>
    rw [Z.cumDist_succ, Finset.prod_range_succ]
    set P : ℝ := ∏ j ∈ Finset.range (i + 1), Z.evas j
    have hP_ge_one : 1 ≤ P :=
      one_le_prod_real _ _ fun j _ ↦ Z.one_le_evas j
    have hu : 1 ≤ Z.evas (i + 1) := Z.one_le_evas (i + 1)
    have hd : 0 < Z.d := Z.d_pos
    have h1 : Z.evas (i + 1) * Z.d ≤ Z.evas (i + 1) * Z.d * P := by
      have hpos : 0 ≤ Z.evas (i + 1) * Z.d := by nlinarith
      nlinarith
    have h2 : (2 * Z.evas (i + 1) - 1) * Z.cumDist (i + 1) ≤
        (2 * Z.evas (i + 1)) * (((2 : ℝ) ^ (i + 1) - 1) * Z.d * P) := by
      have hs_nn : 0 ≤ Z.cumDist (i + 1) := Z.cumDist_nonneg (i + 1)
      have ha : (2 * Z.evas (i + 1) - 1) * Z.cumDist (i + 1) ≤
          (2 * Z.evas (i + 1)) * Z.cumDist (i + 1) := by nlinarith
      have hb : (2 * Z.evas (i + 1)) * Z.cumDist (i + 1) ≤
          (2 * Z.evas (i + 1)) * (((2 : ℝ) ^ (i + 1) - 1) * Z.d * P) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      exact le_trans ha hb
    have hpow : (2 : ℝ) ^ (i + 1 + 1) = 2 * (2 : ℝ) ^ (i + 1) := by
      rw [pow_succ]; ring
    rw [hpow]
    linarith

/-- **Lemma 7** (`lem:sum_leq_prod`, `main.tex:505-531`): for any zigzag strategy and any
`i ≥ 0`, `s_i ≤ 2^{i+1} * d * ∏_{j=0}^i u_j` (here `cumDist (i + 1) = s_i`). -/
theorem cumDist_le_pow_mul_prod (Z : ZigzagStrategy) (i : ℕ) :
    Z.cumDist (i + 1) ≤ (2 : ℝ) ^ (i + 1) * Z.d * ∏ j ∈ Finset.range (i + 1), Z.evas j := by
  have h := Z.cumDist_le_pow_sub_one_mul_prod i
  have hP_nn : 0 ≤ Z.d * ∏ j ∈ Finset.range (i + 1), Z.evas j :=
    mul_nonneg (le_of_lt Z.d_pos) (Finset.prod_nonneg fun j _ ↦ le_of_lt (Z.evas_pos j))
  have hstep : ((2 : ℝ) ^ (i + 1) - 1) * (Z.d * ∏ j ∈ Finset.range (i + 1), Z.evas j) ≤
      (2 : ℝ) ^ (i + 1) * (Z.d * ∏ j ∈ Finset.range (i + 1), Z.evas j) := by nlinarith
  linarith

end ZigzagStrategy

/-! ### Algorithm 1 (`alg:no_speed:upper:sqrt_for_upbound`) -/

/-- Exponent `3 * 2^i * √(i + 1) - 1` of Algorithm 1 (`main.tex:416, 425`). -/
noncomputable def alg1Exp (i : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ i * Real.sqrt ((i : ℝ) + 1) - 1

/-- Evasiveness sequence `u_i = 2^{3 * 2^i * √(i + 1) - 1}` of Algorithm 1
(`alg:no_speed:upper:sqrt_for_upbound`, `main.tex:416, 425`). -/
noncomputable def alg1Evas (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (alg1Exp i)

theorem alg1Exp_zero : alg1Exp 0 = 2 := by
  unfold alg1Exp
  norm_num

theorem alg1Exp_one : alg1Exp 1 = 6 * Real.sqrt 2 - 1 := by
  unfold alg1Exp
  norm_num

theorem alg1Exp_two : alg1Exp 2 = 12 * Real.sqrt 3 - 1 := by
  unfold alg1Exp
  norm_num

theorem alg1Evas_zero : alg1Evas 0 = 4 := by
  unfold alg1Evas
  rw [alg1Exp_zero]
  norm_num

theorem alg1Evas_one : alg1Evas 1 = (2 : ℝ) ^ (6 * Real.sqrt 2 - 1) := by
  unfold alg1Evas
  rw [alg1Exp_one]

theorem alg1Evas_two : alg1Evas 2 = (2 : ℝ) ^ (12 * Real.sqrt 3 - 1) := by
  unfold alg1Evas
  rw [alg1Exp_two]

theorem alg1Exp_strictMono : StrictMono alg1Exp := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  unfold alg1Exp
  have hpow : (2 : ℝ) ^ i < (2 : ℝ) ^ (i + 1) := by
    rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) i]
  have hsq : Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt (((i + 1 : ℕ) : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  have hsq_pos : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpow_pos : 0 < (2 : ℝ) ^ (i + 1) := pow_pos (by norm_num) _
  nlinarith

theorem alg1Evas_strictMono : StrictMono alg1Evas :=
  fun _ _ h ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two (alg1Exp_strictMono h)

theorem two_pow_succ_le_alg1Exp (i : ℕ) : (2 : ℝ) ^ (i + 1) ≤ alg1Exp i := by
  unfold alg1Exp
  have hsq : (1 : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  nlinarith

theorem four_le_alg1Evas (i : ℕ) : 4 ≤ alg1Evas i := by
  rw [← alg1Evas_zero]
  exact alg1Evas_strictMono.monotone (Nat.zero_le i)

theorem one_le_alg1Evas (i : ℕ) : 1 ≤ alg1Evas i :=
  le_trans (by norm_num) (four_le_alg1Evas i)

theorem tendsto_alg1Evas : Tendsto alg1Evas atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 0)
  refine ⟨N, fun i hi ↦ ?_⟩
  have hi_le : (i : ℝ) ≤ alg1Exp i := by
    have hlt : (i : ℝ) < (2 : ℝ) ^ i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
    have h2 := two_pow_succ_le_alg1Exp i
    rw [pow_succ] at h2
    linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) i]
  have hpow_le : (2 : ℝ) ^ i ≤ alg1Evas i := by
    unfold alg1Evas
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hi_le
  have hlt2 : (i : ℝ) < (2 : ℝ) ^ i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
  have hNi : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
  have hBN : B < (N : ℝ) := lt_of_le_of_lt (le_max_left B 0) hN
  linarith

/-- **Algorithm 1** (`alg:no_speed:upper:sqrt_for_upbound`, `main.tex:418-432`) as a
`ZigzagStrategy` for any known starting distance `d > 0`. -/
noncomputable def alg1Zigzag (d : ℝ) (hd : 0 < d) : ZigzagStrategy where
  d := d
  d_pos := hd
  evas := alg1Evas
  one_le_evas := one_le_alg1Evas
  evas_lt_add_two := fun i ↦ alg1Evas_strictMono (by omega)
  tendsto_evas := tendsto_alg1Evas

/-- **Algorithm 1** (`alg:no_speed:upper:sqrt_for_upbound`, `main.tex:418-432`) as a concrete
unit-speed `Strategy` for any known starting distance `d > 0`. -/
noncomputable def alg1Strategy (d : ℝ) (hd : 0 < d) : Strategy :=
  (alg1Zigzag d hd).toStrategy

theorem alg1Zigzag_d (d : ℝ) (hd : 0 < d) : (alg1Zigzag d hd).d = d := by rfl

theorem alg1Zigzag_evas (d : ℝ) (hd : 0 < d) (i : ℕ) :
    (alg1Zigzag d hd).evas i = alg1Evas i := by rfl

theorem alg1Strategy_eq_toStrategy (d : ℝ) (hd : 0 < d) :
    alg1Strategy d hd = (alg1Zigzag d hd).toStrategy := by rfl

theorem alg1Strategy_isSuccessfulForDist (d : ℝ) (hd : 0 < d) :
    (alg1Strategy d hd).IsSuccessfulForDist d :=
  (alg1Zigzag d hd).toStrategy_isSuccessfulForDist

/-- Upper-bound function `F(u) = 56.18 * u^{4 - (log_2 log_2 u)^{-2}}` from Theorem 2
(`thm:nospeed_upbound`, `main.tex:438`). -/
noncomputable def alg1UpperBound (u : ℝ) : ℝ :=
  (56.18 : ℝ) * u ^ (4 - (Real.logb 2 (Real.logb 2 u)) ^ (-2 : ℤ))

theorem alg1UpperBound_four : alg1UpperBound 4 = 3595.52 := by
  unfold alg1UpperBound
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog4, Real.logb_self_eq_one one_lt_two]
  norm_num

theorem alg1UpperBound_mono : MonotoneOn alg1UpperBound (Set.Ici 4) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hu₁' : (4 : ℝ) ≤ u₁ := hu₁
  have hu₂' : (4 : ℝ) ≤ u₂ := hu₂
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₁_gt1 : 1 ≤ u₁ := by linarith
  have hu₂_gt1 : 1 ≤ u₂ := by linarith
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hl₁_ge2 : 2 ≤ Real.logb 2 u₁ := by
    calc (2 : ℝ) = Real.logb 2 4 := hlog4.symm
      _ ≤ Real.logb 2 u₁ := Real.logb_le_logb_of_le one_lt_two (by norm_num) hu₁'
  have hl_mono : Real.logb 2 u₁ ≤ Real.logb 2 u₂ :=
    Real.logb_le_logb_of_le one_lt_two hu₁_pos hle
  have hll₁_ge1 : 1 ≤ Real.logb 2 (Real.logb 2 u₁) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hl₁_ge2
  have hll_mono : Real.logb 2 (Real.logb 2 u₁) ≤ Real.logb 2 (Real.logb 2 u₂) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hl_mono
  have hll₁_pos : 0 < Real.logb 2 (Real.logb 2 u₁) := by linarith
  have hll₂_pos : 0 < Real.logb 2 (Real.logb 2 u₂) := by linarith
  have hsq_mono : (Real.logb 2 (Real.logb 2 u₁)) ^ (2 : ℕ) ≤
      (Real.logb 2 (Real.logb 2 u₂)) ^ (2 : ℕ) := by nlinarith
  have hsq₁_ge1 : 1 ≤ (Real.logb 2 (Real.logb 2 u₁)) ^ (2 : ℕ) := by nlinarith
  have hh_anti : (Real.logb 2 (Real.logb 2 u₂)) ^ (-2 : ℤ) ≤
      (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) hsq_mono
  have hh₁_le1 : (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ hsq₁_ge1
  have hexp_nn : 0 ≤ 4 - (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ) := by linarith
  have hexp_le : 4 - (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ) ≤
      4 - (Real.logb 2 (Real.logb 2 u₂)) ^ (-2 : ℤ) := by linarith
  unfold alg1UpperBound
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : u₁ ^ (4 - (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ)) ≤
      u₂ ^ (4 - (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ)) :=
    Real.rpow_le_rpow (le_of_lt hu₁_pos) hle hexp_nn
  have h2 : u₂ ^ (4 - (Real.logb 2 (Real.logb 2 u₁)) ^ (-2 : ℤ)) ≤
      u₂ ^ (4 - (Real.logb 2 (Real.logb 2 u₂)) ^ (-2 : ℤ)) :=
    Real.rpow_le_rpow_of_exponent_le hu₂_gt1 hexp_le
  exact le_trans h1 h2

/-! ### Auxiliary Numerical and Summation-by-Parts Bounds for Theorem 2 -/

private noncomputable def g0 (n : ℕ) : ℝ := (2 : ℝ) ^ n
private noncomputable def g1 (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1) - 1
private noncomputable def g2 (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 2) - (n : ℝ) - 3
private noncomputable def g3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 3) - (1 / 2 : ℝ) * (n : ℝ) ^ 2 - (7 / 2 : ℝ) * (n : ℝ) - 7

private theorem sum_g0 (n : ℕ) : ∑ j ∈ Finset.range (n + 1), g0 j = g1 n := by
  induction n with
  | zero => simp [g0, g1]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold g0 g1
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ]
    ring

private theorem sum_g1 (n : ℕ) : ∑ j ∈ Finset.range (n + 1), g1 j = g2 n := by
  induction n with
  | zero =>
    simp [g1, g2]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold g1 g2
    push_cast
    rw [show n + 1 + 2 = (n + 2) + 1 from rfl, show n + 1 + 1 = n + 2 from rfl, pow_succ]
    ring

private theorem sum_g2 (n : ℕ) : ∑ j ∈ Finset.range (n + 1), g2 j = g3 n := by
  induction n with
  | zero =>
    simp [g2, g3]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold g2 g3
    push_cast
    rw [show n + 1 + 3 = (n + 3) + 1 from rfl, show n + 1 + 2 = n + 3 from rfl, pow_succ]
    ring

private theorem g0_nonneg (n : ℕ) : 0 ≤ g0 n := by unfold g0; positivity

private theorem g1_nonneg (n : ℕ) : 0 ≤ g1 n := by
  rw [← sum_g0]; exact Finset.sum_nonneg fun j _ ↦ g0_nonneg j

private theorem g2_nonneg (n : ℕ) : 0 ≤ g2 n := by
  rw [← sum_g1]; exact Finset.sum_nonneg fun j _ ↦ g1_nonneg j

private theorem g3_nonneg (n : ℕ) : 0 ≤ g3 n := by
  rw [← sum_g2]; exact Finset.sum_nonneg fun j _ ↦ g2_nonneg j

/-- The residual term `Φ(i)` (Terms 4, 6, 8 on `main.tex:738`). -/
private noncomputable def phiTerm (i : ℕ) : ℝ :=
  3 * Real.sqrt ((i : ℝ) + 2) - 3 * ((i : ℝ) + 3) * backDiff 1 Real.sqrt ((i : ℝ) + 2) +
    3 * ((1 / 2 : ℝ) * (i : ℝ) ^ 2 + (5 / 2 : ℝ) * (i : ℝ) + 4) *
      backDiff 2 Real.sqrt ((i : ℝ) + 2)

/-- Three-fold summation-by-parts identity (`main.tex:715-739`). -/
private theorem three_fold_decomp {i : ℕ} (hi : 1 ≤ i) :
    3 * (2 : ℝ) ^ (i + 2) * Real.sqrt ((i : ℝ) + 1) -
        3 * ∑ j ∈ Finset.range (i + 2), g0 j * Real.sqrt ((j : ℝ) + 1) =
      phiTerm i - 3 * (2 : ℝ) ^ (i + 2) * backDiff 2 Real.sqrt ((i : ℝ) + 2) +
        3 * ∑ j ∈ Finset.range (i - 1), g3 j * backDiff 3 Real.sqrt ((j : ℝ) + 4) := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (x + 1)
  have hf_bd : ∀ (k : ℕ) (x : ℝ), backDiff k f x = backDiff k Real.sqrt (x + 1) := fun k x ↦
    backDiff_comp_add k Real.sqrt 1 x
  -- Step 1: apply Lemma 8 to `∑_{j=0}^{i+1} g0(j) f(j)`
  have hS1 : ∑ j ∈ Finset.range (i + 2), g0 j * f (j : ℝ) =
      g1 (i + 1) * f ((i + 1 : ℕ) : ℝ) -
        ∑ j ∈ Finset.range (i + 1), g1 j * backDiff 1 f ((j : ℝ) + 1) := by
    have h := sum_mul_backDiff_eq f g0 (i + 1) 0
    simp only [backDiff_zero, zero_add] at h
    rw [h, sum_g0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_g0]
  -- Step 2: apply Lemma 8 to `∑_{j=0}^i g1(j) f^{<1>}(j + 1)`
  have hS2 : ∑ j ∈ Finset.range (i + 1), g1 j * backDiff 1 f ((j : ℝ) + 1) =
      g2 i * backDiff 1 f ((i : ℝ) + 1) -
        ∑ j ∈ Finset.range i, g2 j * backDiff 2 f ((j : ℝ) + 2) := by
    let f1 : ℝ → ℝ := fun x ↦ backDiff 1 f (x + 1)
    have h := sum_mul_backDiff_eq f1 g1 i 0
    simp only [backDiff_zero, zero_add] at h
    have hf1_bd : ∀ x : ℝ, backDiff 1 f1 (x + 1) = backDiff 2 f (x + 2) := by
      intro x
      dsimp only [f1]
      rw [backDiff_comp_add 1 (backDiff 1 f) 1 (x + 1), backDiff_add]
      have : x + 1 + 1 = x + 2 := by ring
      rw [this]
    rw [show (∑ j ∈ Finset.range (i + 1), g1 j * backDiff 1 f ((j : ℝ) + 1)) =
        ∑ j ∈ Finset.range (i + 1), g1 j * f1 (j : ℝ) from rfl, h, sum_g1]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_g1, hf1_bd]
  -- Step 3: apply Lemma 8 to `∑_{j=0}^{i-1} g2(j) f^{<2>}(j + 2)` (using `i ≥ 1`)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hS3 : ∑ j ∈ Finset.range (k + 1), g2 j * backDiff 2 f ((j : ℝ) + 2) =
      g3 k * backDiff 2 f ((k : ℝ) + 2) -
        ∑ j ∈ Finset.range k, g3 j * backDiff 3 f ((j : ℝ) + 3) := by
    let f2 : ℝ → ℝ := fun x ↦ backDiff 2 f (x + 2)
    have h := sum_mul_backDiff_eq f2 g2 k 0
    simp only [backDiff_zero, zero_add] at h
    have hf2_bd : ∀ x : ℝ, backDiff 1 f2 (x + 1) = backDiff 3 f (x + 3) := by
      intro x
      dsimp only [f2]
      rw [backDiff_comp_add 1 (backDiff 2 f) 2 (x + 1), backDiff_add]
      have : x + 1 + 2 = x + 3 := by ring
      rw [this]
    rw [show (∑ j ∈ Finset.range (k + 1), g2 j * backDiff 2 f ((j : ℝ) + 2)) =
        ∑ j ∈ Finset.range (k + 1), g2 j * f2 (j : ℝ) from rfl, h, sum_g2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_g2, hf2_bd]
  -- Substitute Steps 1–3 and simplify using `g1`, `g2`, `g3` and `backDiff_one`
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub1]
  have hsum_eq : ∑ j ∈ Finset.range (k + 1 + 2), g0 j * Real.sqrt ((j : ℝ) + 1) =
      g1 (k + 2) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) -
      g2 (k + 1) * backDiff 1 Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) +
      g3 k * backDiff 2 Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) -
      ∑ j ∈ Finset.range k, g3 j * backDiff 3 Real.sqrt ((j : ℝ) + 4) := by
    have h0 : ∑ j ∈ Finset.range (k + 1 + 2), g0 j * Real.sqrt ((j : ℝ) + 1) =
        ∑ j ∈ Finset.range (k + 1 + 2), g0 j * f (j : ℝ) := rfl
    rw [h0, hS1, hS2, hS3]
    have h1 : f ((k + 1 + 1 : ℕ) : ℝ) = Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) := by
      dsimp only [f]; push_cast; congr 1; ring
    have h2 : backDiff 1 f (((k + 1 : ℕ) : ℝ) + 1) =
        backDiff 1 Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) := by
      rw [hf_bd]; congr 1; push_cast; ring
    have h3 : backDiff 2 f ((k : ℝ) + 2) = backDiff 2 Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) := by
      rw [hf_bd]; congr 1; push_cast; ring
    have h4 : ∑ j ∈ Finset.range k, g3 j * backDiff 3 f ((j : ℝ) + 3) =
        ∑ j ∈ Finset.range k, g3 j * backDiff 3 Real.sqrt ((j : ℝ) + 4) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_bd]; congr 2; ring
    rw [h1, h2, h3, h4]
    ring
  rw [hsum_eq]
  unfold phiTerm g1 g2 g3
  have hbd1 : backDiff 1 Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) =
      Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) - Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
    rw [backDiff_one]
    congr 2
    push_cast
    ring
  have hp1 : (2 : ℝ) ^ (k + 2 + 1) = (2 : ℝ) ^ (k + 1 + 2) := by congr 1
  have hp2 : (2 : ℝ) ^ (k + 1 + 2) = (2 : ℝ) ^ (k + 3) := by congr 1
  rw [hp1, hp2]
  push_cast
  have hbd1' : backDiff 1 Real.sqrt ((k : ℝ) + 1 + 2) =
      Real.sqrt ((k : ℝ) + 1 + 2) - Real.sqrt ((k : ℝ) + 1 + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hbd1
  linear_combination 3 * (2 : ℝ) ^ (k + 3) * hbd1'

/-! #### Rational Square-Root Bounds and `Φ(i) ≥ -52 / 81` -/

private theorem sqrt2_ge : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private theorem sqrt2_le : Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem sqrt3_ge : (173205 / 100000 : ℝ) ≤ Real.sqrt 3 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private theorem sqrt3_le : Real.sqrt 3 ≤ (173206 / 100000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem sqrt5_ge : (223606 / 100000 : ℝ) ≤ Real.sqrt 5 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private theorem sqrt5_le : Real.sqrt 5 ≤ (223607 / 100000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem sqrt6_ge : (244948 / 100000 : ℝ) ≤ Real.sqrt 6 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private theorem phiTerm_lower_bound {i : ℕ} (hi : 1 ≤ i) :
    (9 / 8 : ℝ) * Real.sqrt (i : ℝ) - (51 / 8 : ℝ) * (Real.sqrt (i : ℝ))⁻¹ -
        3 * ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹ ≤ phiTerm i := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
  have h1 : backDiff 1 Real.sqrt ((i : ℝ) + 2) ≤ 1 / (2 * Real.sqrt ((i : ℝ) + 1)) := by
    have h := sqrt_backDiff_one_le (x := (i : ℝ) + 2) (by linarith)
    have hsub : (i : ℝ) + 2 - 1 = (i : ℝ) + 1 := by ring
    rwa [hsub] at h
  have h1' : backDiff 1 Real.sqrt ((i : ℝ) + 2) ≤ 1 / (2 * Real.sqrt (i : ℝ)) := by
    refine le_trans h1 ?_
    have hsq : Real.sqrt (i : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : -(1 / 4 : ℝ) * (i : ℝ) ^ (-(3 / 2 : ℝ)) ≤ backDiff 2 Real.sqrt ((i : ℝ) + 2) := by
    have h := neg_quarter_rpow_le_sqrt_backDiff_two (x := (i : ℝ) + 2) (by linarith)
    have hsub : (i : ℝ) + 2 - 2 = (i : ℝ) := by ring
    rwa [hsub] at h
  have hrpow_eq : (i : ℝ) ^ (-(3 / 2 : ℝ)) = ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hi_pos)]
    congr 1
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow_eq] at h2
  have hsq_le : Real.sqrt (i : ℝ) ≤ Real.sqrt ((i : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  have hcoeff1_nn : (0 : ℝ) ≤ 3 * ((i : ℝ) + 3) := by positivity
  have hcoeff2_nn : (0 : ℝ) ≤ 3 * ((1 / 2 : ℝ) * (i : ℝ) ^ 2 + (5 / 2 : ℝ) * (i : ℝ) + 4) := by
    positivity
  have hterm1 : -(3 * ((i : ℝ) + 3) * (1 / (2 * Real.sqrt (i : ℝ)))) ≤
      -(3 * ((i : ℝ) + 3) * backDiff 1 Real.sqrt ((i : ℝ) + 2)) := by
    have := mul_le_mul_of_nonneg_left h1' hcoeff1_nn
    linarith
  have hterm2 : 3 * ((1 / 2 : ℝ) * (i : ℝ) ^ 2 + (5 / 2 : ℝ) * (i : ℝ) + 4) *
        (-(1 / 4 : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹) ≤
      3 * ((1 / 2 : ℝ) * (i : ℝ) ^ 2 + (5 / 2 : ℝ) * (i : ℝ) + 4) *
        backDiff 2 Real.sqrt ((i : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left h2 hcoeff2_nn
  have halg : 3 * Real.sqrt (i : ℝ) - 3 * ((i : ℝ) + 3) * (1 / (2 * Real.sqrt (i : ℝ))) +
      3 * ((1 / 2 : ℝ) * (i : ℝ) ^ 2 + (5 / 2 : ℝ) * (i : ℝ) + 4) *
        (-(1 / 4 : ℝ) * ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹) =
      (9 / 8 : ℝ) * Real.sqrt (i : ℝ) - (51 / 8 : ℝ) * (Real.sqrt (i : ℝ))⁻¹ -
        3 * ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹ := by
    have hsq_sq : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) = (i : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hi_pos)
    have hsq_ne : Real.sqrt (i : ℝ) ≠ 0 := ne_of_gt hsq_pos
    have hi_ne : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
    field_simp
    nlinarith [hsq_sq]
  unfold phiTerm
  linarith

private theorem phiTerm_ge_neg_52_div_81 {i : ℕ} (hi : 1 ≤ i) :
    -(52 / 81 : ℝ) ≤ phiTerm i := by
  by_cases hi5 : 5 ≤ i
  · have hlb := phiTerm_lower_bound hi
    have hi5r : (5 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi5
    have hsq5 : Real.sqrt 5 ≤ Real.sqrt (i : ℝ) := Real.sqrt_le_sqrt hi5r
    have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hinv1 : (Real.sqrt (i : ℝ))⁻¹ ≤ (Real.sqrt 5)⁻¹ := inv_anti₀ hsq5_pos hsq5
    have hinv2 : ((i : ℝ) * Real.sqrt (i : ℝ))⁻¹ ≤ (5 * Real.sqrt 5)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have hval5 : (9 / 8 : ℝ) * Real.sqrt 5 - (51 / 8 : ℝ) * (Real.sqrt 5)⁻¹ -
        3 * (5 * Real.sqrt 5)⁻¹ = -(27 / 100 : ℝ) * Real.sqrt 5 := by
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
      field_simp
      nlinarith [h5]
    have h5_ge : -(52 / 81 : ℝ) ≤ -(27 / 100 : ℝ) * Real.sqrt 5 := by
      linarith [sqrt5_le]
    linarith
  · have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · unfold phiTerm
      rw [backDiff_one, backDiff_two]
      norm_num
      linarith [sqrt3_ge, sqrt2_le]
    · unfold phiTerm
      rw [backDiff_one, backDiff_two]
      norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      linarith [sqrt2_ge, sqrt3_le]
    · unfold phiTerm
      rw [backDiff_one, backDiff_two]
      norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      linarith [sqrt5_ge, sqrt3_ge]
    · unfold phiTerm
      rw [backDiff_one, backDiff_two]
      norm_num
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      linarith [sqrt6_ge, sqrt5_le]

/-- Exact verification that `2 + log_2 9 + 52 / 81 ≤ log_2 56.18` (`main.tex:766`). -/
private theorem two_add_logb_nine_add_le_logb_c :
    2 + Real.logb 2 9 + 52 / 81 ≤ Real.logb 2 (56.18 : ℝ) := by
  have hpow_nat : (2 : ℝ) ^ (52 : ℕ) * (1800 : ℝ) ^ (81 : ℕ) ≤ (2809 : ℝ) ^ (81 : ℕ) := by
    norm_num
  have hpow_rat : (2 : ℝ) ^ (52 : ℕ) ≤ ((2809 : ℝ) / 1800) ^ (81 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos (by norm_num) 81)]
    exact hpow_nat
  have hrpow_le : (2 : ℝ) ^ (52 / 81 : ℝ) ≤ (2809 : ℝ) / 1800 := by
    have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (52 / 81 : ℝ) := le_of_lt (Real.rpow_pos_of_pos two_pos _)
    have hpos2 : (0 : ℝ) ≤ (2809 : ℝ) / 1800 := by norm_num
    have h81 : ((2 : ℝ) ^ (52 / 81 : ℝ)) ^ (81 : ℕ) ≤ ((2809 : ℝ) / 1800) ^ (81 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by omega : 81 ≠ 0) hpos2 h81
  have hlog_rat : (52 / 81 : ℝ) ≤ Real.logb 2 ((2809 : ℝ) / 1800) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hrpow_le
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
  have hlog36 : Real.logb 2 36 = 2 + Real.logb 2 9 := by
    rw [show (36 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 9 by norm_num,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hsplit : Real.logb 2 (56.18 : ℝ) = Real.logb 2 36 + Real.logb 2 ((2809 : ℝ) / 1800) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

private theorem logb_prod_pos_ub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := ne_of_gt (hf a (Finset.mem_insert_self a s))
    have hprod_pos : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.logb_mul hfa (ne_of_gt hprod_pos), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Key-point bound (`eq:key_pt_bigo`, `main.tex:668, 784`): for every `i ≥ 1`,
`1 + (2 / d) * s_{i+1} ≤ F(u_i)` under Algorithm 1. -/
private theorem alg1_key_pt_bound (d : ℝ) (hd : 0 < d) {i : ℕ} (hi : 1 ≤ i) :
    1 + 2 / d * (alg1Zigzag d hd).cumDist (i + 2) ≤ alg1UpperBound (alg1Evas i) := by
  set Z := alg1Zigzag d hd
  have hs_pos : 0 < 1 + 2 / d * Z.cumDist (i + 2) := by
    have := Z.cumDist_nonneg (i + 2)
    have hdiv : 0 < 2 / d := div_pos two_pos hd
    nlinarith
  have hui_pos : 0 < alg1Evas i := lt_of_lt_of_le zero_lt_one (one_le_alg1Evas i)
  have hexp_pos : 0 < alg1Exp i :=
    lt_of_lt_of_le (pow_pos two_pos (i + 1)) (two_pow_succ_le_alg1Exp i)
  have hlog_ui : Real.logb 2 (alg1Evas i) = alg1Exp i := by
    unfold alg1Evas
    exact Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  -- Bound `log_2(1 + (2 / d) * s_{i+1})` via Lemma 7 (`main.tex:681-694`)
  have hlog_s : Real.logb 2 (1 + 2 / d * Z.cumDist (i + 2)) ≤
      Real.logb 2 9 + (i : ℝ) + ∑ j ∈ Finset.range (i + 2), alg1Exp j := by
    have hL7 : Z.cumDist (i + 2) ≤
        (2 : ℝ) ^ (i + 2) * d * ∏ j ∈ Finset.range (i + 2), alg1Evas j :=
      Z.cumDist_le_pow_mul_prod (i + 1)
    have hmul : 2 / d * Z.cumDist (i + 2) ≤
        8 * (2 : ℝ) ^ i * ∏ j ∈ Finset.range (i + 2), alg1Evas j := by
      have h1 := mul_le_mul_of_nonneg_left hL7 (le_of_lt (div_pos two_pos hd))
      have h2 : 2 / d * ((2 : ℝ) ^ (i + 2) * d * ∏ j ∈ Finset.range (i + 2), alg1Evas j) =
          8 * (2 : ℝ) ^ i * ∏ j ∈ Finset.range (i + 2), alg1Evas j := by
        rw [pow_add]
        field_simp [ne_of_gt hd]
        ring
      linarith
    have hprod_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i * ∏ j ∈ Finset.range (i + 2), alg1Evas j :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (ZigzagStrategy.one_le_prod_real _ _ fun j _ ↦ one_le_alg1Evas j)
    have h9 : 1 + 2 / d * Z.cumDist (i + 2) ≤
        9 * (2 : ℝ) ^ i * ∏ j ∈ Finset.range (i + 2), alg1Evas j := by linarith
    have hlog9 := Real.logb_le_logb_of_le one_lt_two hs_pos h9
    have hprod_pos : 0 < ∏ j ∈ Finset.range (i + 2), alg1Evas j :=
      Finset.prod_pos fun j _ ↦ lt_of_lt_of_le zero_lt_one (one_le_alg1Evas j)
    rw [Real.logb_mul (by positivity) (ne_of_gt hprod_pos),
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      logb_prod_pos_ub _ _ (fun j _ ↦ lt_of_lt_of_le zero_lt_one (one_le_alg1Evas j))] at hlog9
    have hsum_eq : ∑ j ∈ Finset.range (i + 2), Real.logb 2 (alg1Evas j) =
        ∑ j ∈ Finset.range (i + 2), alg1Exp j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold alg1Evas
      exact Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    rwa [hsum_eq] at hlog9
  -- Simplify `4 * alg1Exp i - (log_2 9 + i + ∑ alg1Exp)` (`main.tex:692-694`)
  have hsum_exp : ∑ j ∈ Finset.range (i + 2), alg1Exp j =
      3 * (∑ j ∈ Finset.range (i + 2), g0 j * Real.sqrt ((j : ℝ) + 1)) - ((i : ℝ) + 2) := by
    have h1 : ∀ j : ℕ, alg1Exp j = 3 * (g0 j * Real.sqrt ((j : ℝ) + 1)) - 1 := by
      intro j; unfold alg1Exp g0; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hH_ge_decomp :
      3 * (2 : ℝ) ^ (i + 2) * Real.sqrt ((i : ℝ) + 1) - 2 - Real.logb 2 9 -
          3 * ∑ j ∈ Finset.range (i + 2), g0 j * Real.sqrt ((j : ℝ) + 1) ≤
        4 * alg1Exp i - Real.logb 2 (1 + 2 / d * Z.cumDist (i + 2)) := by
    have h4 : 4 * alg1Exp i =
        3 * (2 : ℝ) ^ (i + 2) * Real.sqrt ((i : ℝ) + 1) - 4 := by
      unfold alg1Exp
      rw [pow_add]
      ring
    linarith [hlog_s, hsum_exp]
  -- Apply three-fold summation by parts and discard nonnegative Term 9 (`main.tex:715-758`)
  have hdecomp := three_fold_decomp hi
  have hterm9_nn : 0 ≤ ∑ j ∈ Finset.range (i - 1), g3 j * backDiff 3 Real.sqrt ((j : ℝ) + 4) := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (g3_nonneg j) ?_
    have hL9 := sqrt_backDiff_iteratedDeriv_nonneg (k := 3) (m := 3) (by omega) le_rfl
      (x := (j : ℝ) + 4) (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) j])
    simp only [Nat.sub_self, iteratedDeriv_zero] at hL9
    have hpow : (-1 : ℝ) ^ (3 + 1) = 1 := by norm_num
    rwa [hpow, one_mul] at hL9
  have hphi_ge : -(52 / 81 : ℝ) ≤ phiTerm i := phiTerm_ge_neg_52_div_81 hi
  have hterm7_ge : 3 * (2 : ℝ) ^ i * ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      -(3 * (2 : ℝ) ^ (i + 2) * backDiff 2 Real.sqrt ((i : ℝ) + 2)) := by
    have hL10 := sqrt_backDiff_two_le_neg_quarter_rpow (x := (i : ℝ) + 2)
      (by have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi; linarith)
    have hsub : (i : ℝ) + 2 - 1 = (i : ℝ) + 1 := by ring
    rw [hsub] at hL10
    have hpow : (2 : ℝ) ^ (i + 2) = 4 * (2 : ℝ) ^ i := by rw [pow_add]; ring
    rw [hpow]
    have hpos : (0 : ℝ) ≤ 3 * (4 * (2 : ℝ) ^ i) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hL10 hpos
    linarith
  have hH_final :
      3 * (2 : ℝ) ^ i * ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) - 2 - Real.logb 2 9 - 52 / 81 ≤
        4 * alg1Exp i - Real.logb 2 (1 + 2 / d * Z.cumDist (i + 2)) := by
    linarith [hH_ge_decomp, hdecomp, hterm9_nn, hphi_ge, hterm7_ge]
  have hlogc := two_add_logb_nine_add_le_logb_c
  -- Compare `(log_2 log_2 u_i)^{-2} ≤ (i + 1)^{-2} ≤ 3 * 2^i * (i + 1)^{-3/2} / log_2 u_i`
  have hstep_frac : ((i : ℝ) + 1) ^ (-2 : ℤ) * alg1Exp i ≤
      3 * (2 : ℝ) ^ i * ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle1 : alg1Exp i ≤ 3 * (2 : ℝ) ^ i * Real.sqrt ((i : ℝ) + 1) := by
      unfold alg1Exp; linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ ((i : ℝ) + 1) ^ (-2 : ℤ))
    have hEq : ((i : ℝ) + 1) ^ (-2 : ℤ) * (3 * (2 : ℝ) ^ i * Real.sqrt ((i : ℝ) + 1)) =
        3 * (2 : ℝ) ^ i * ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show (-2 : ℤ) = (-2 : ℤ) from rfl, ← Real.rpow_intCast]
      have hcomm : ((i : ℝ) + 1) ^ ((-2 : ℤ) : ℝ) *
            (3 * (2 : ℝ) ^ i * ((i : ℝ) + 1) ^ (1 / 2 : ℝ)) =
          3 * (2 : ℝ) ^ i *
            (((i : ℝ) + 1) ^ ((-2 : ℤ) : ℝ) * ((i : ℝ) + 1) ^ (1 / 2 : ℝ)) := by ring
      rw [hcomm, ← Real.rpow_add hi1_pos]
      congr 2
      norm_num
    linarith
  have hloglog : (Real.logb 2 (Real.logb 2 (alg1Evas i))) ^ (-2 : ℤ) ≤
      ((i : ℝ) + 1) ^ (-2 : ℤ) := by
    rw [hlog_ui]
    have hge : (i : ℝ) + 1 ≤ Real.logb 2 (alg1Exp i) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two (pow_pos two_pos (i + 1))
        (two_pow_succ_le_alg1Exp i)
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
      push_cast at h1
      exact h1
    have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hi1_pos) hge 2)
  have hlog_ineq : Real.logb 2 (1 + 2 / d * Z.cumDist (i + 2)) ≤
      Real.logb 2 (alg1UpperBound (alg1Evas i)) := by
    have hlog_ub : Real.logb 2 (alg1UpperBound (alg1Evas i)) =
        Real.logb 2 (56.18 : ℝ) +
          (4 - (Real.logb 2 (Real.logb 2 (alg1Evas i))) ^ (-2 : ℤ)) * alg1Exp i := by
      unfold alg1UpperBound
      rw [Real.logb_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hui_pos _)),
        Real.logb_rpow_eq_mul_logb_of_pos hui_pos, hlog_ui]
    rw [hlog_ub]
    have hprod_le : (Real.logb 2 (Real.logb 2 (alg1Evas i))) ^ (-2 : ℤ) * alg1Exp i ≤
        ((i : ℝ) + 1) ^ (-2 : ℤ) * alg1Exp i :=
      mul_le_mul_of_nonneg_right hloglog (le_of_lt hexp_pos)
    linarith
  have hub_pos : 0 < alg1UpperBound (alg1Evas i) := by
    unfold alg1UpperBound
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hui_pos _)
  by_contra hgt
  push Not at hgt
  have hlt := Real.logb_lt_logb one_lt_two hub_pos hgt
  linarith

/-! ### Theorem 2 (`thm:nospeed_upbound`) -/

/-- **Theorem 2, Part 1** (`eq:no_speed:upper:upboundthm_early`, `main.tex:437`):
for any known starting distance `d > 0` and all `1 ≤ u ≤ 4`, Algorithm 1 achieves
competitive ratio `CR_{A_1}(u, d) = 9`. -/
theorem alg1_competitiveRatio_eq_nine {d : ℝ} (hd : 0 < d) {u : ℝ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) :
    competitiveRatio (alg1Strategy d hd) u d = 9 := by
  set Z := alg1Zigzag d hd
  have hcr0 : competitiveRatioSide Z.toStrategy 0 u d = 1 := by
    rw [show d = Z.d from rfl, Z.competitiveRatioSide_eq 0 hu1]
    have hr0 : Z.catchRound 0 u = 0 := by
      refine Z.catchRound_eq rfl ?_ (fun j hj _ ↦ by omega)
      change u ≤ alg1Evas 0
      rw [alg1Evas_zero]
      exact hu4
    rw [hr0, Z.cumDist_zero]
    ring
  have hcr1 : competitiveRatioSide Z.toStrategy 1 u d = 9 := by
    rw [show d = Z.d from rfl, Z.competitiveRatioSide_eq 1 hu1]
    have hr1 : Z.catchRound 1 u = 1 := by
      refine Z.catchRound_eq rfl ?_ ?_
      · change u ≤ alg1Evas 1
        exact le_trans hu4
          (by rw [← alg1Evas_zero]; exact le_of_lt (alg1Evas_strictMono (by omega)))
      · intro j hj hjpar
        have : j = 0 := by omega
        subst this
        simp at hjpar
    rw [hr1, Z.cumDist_one]
    change 1 + 2 / d * (alg1Evas 0 * d) = 9
    rw [alg1Evas_zero]
    field_simp [ne_of_gt hd]
    norm_num
  rw [alg1Strategy_eq_toStrategy, competitiveRatio_eq_max, hcr0, hcr1]
  norm_num

/-- **Theorem 2, Part 2** (`eq:no_speed:upper:upboundthm_late`, `main.tex:438`):
for any known starting distance `d > 0` and all `u > 4`, Algorithm 1 satisfies
`CR_{A_1}(u, d) ≤ 56.18 * u^{4 - (log_2 log_2 u)^{-2}}`. -/
theorem alg1_competitiveRatio_le {d : ℝ} (hd : 0 < d) {u : ℝ} (hu : 4 < u) :
    competitiveRatio (alg1Strategy d hd) u d ≤
      (56.18 : ℝ) * u ^ (4 - (Real.logb 2 (Real.logb 2 u)) ^ (-2 : ℤ)) := by
  change competitiveRatio (alg1Strategy d hd) u d ≤ alg1UpperBound u
  set Z := alg1Zigzag d hd
  have hu1_gt4 : 4 < alg1Evas 1 := by
    rw [← alg1Evas_zero]
    exact alg1Evas_strictMono (by omega)
  by_cases hbig : alg1Evas 1 < u
  · have hmono : MonotoneOn alg1UpperBound (Set.Ici (Z.evas 1)) :=
      alg1UpperBound_mono.mono fun x hx ↦ le_trans (le_of_lt hu1_gt4) hx
    have hkey : ∀ i ≥ 1, 1 + 2 / Z.d * Z.cumDist (i + 2) ≤ alg1UpperBound (Z.evas i) :=
      fun i hi ↦ alg1_key_pt_bound d hd hi
    exact Z.competitiveRatio_le_of_key_pts alg1Evas_strictMono 1 hmono hkey hbig
  · push Not at hbig
    have hu_ge1 : 1 ≤ u := by linarith
    have hcr1 : competitiveRatioSide Z.toStrategy 1 u d = 9 := by
      rw [show d = Z.d from rfl, Z.competitiveRatioSide_eq 1 hu_ge1]
      have hr1 : Z.catchRound 1 u = 1 := by
        refine Z.catchRound_eq rfl hbig fun j hj hjpar ↦ ?_
        have : j = 0 := by omega
        subst this
        simp at hjpar
      rw [hr1, Z.cumDist_one]
      change 1 + 2 / d * (alg1Evas 0 * d) = 9
      rw [alg1Evas_zero]
      field_simp [ne_of_gt hd]
      norm_num
    have hcr0 : competitiveRatioSide Z.toStrategy 0 u d = 18 * alg1Evas 1 - 7 := by
      rw [show d = Z.d from rfl, Z.competitiveRatioSide_eq 0 hu_ge1]
      have hr0 : Z.catchRound 0 u = 2 := by
        have hlo : Z.evas 0 < u := by change alg1Evas 0 < u; rw [alg1Evas_zero]; exact hu
        have hhi : u ≤ Z.evas 2 :=
          le_trans hbig (le_of_lt (alg1Evas_strictMono (by omega)))
        exact Z.catchRound_eq_add_two 0 hlo hhi
      rw [hr0, Z.cumDist_succ, Z.cumDist_one]
      change 1 + 2 / d * (alg1Evas 1 * d + (2 * alg1Evas 1 - 1) * (alg1Evas 0 * d)) =
        18 * alg1Evas 1 - 7
      rw [alg1Evas_zero]
      field_simp [ne_of_gt hd]
      ring
    have hval_le : 18 * alg1Evas 1 - 7 ≤ 3595.52 := by
      rw [alg1Evas_one]
      have hsq2 : Real.sqrt 2 ≤ (17 / 12 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hexp : 6 * Real.sqrt 2 - 1 ≤ (15 / 2 : ℝ) := by linarith
      have hrpow1 : (2 : ℝ) ^ (6 * Real.sqrt 2 - 1) ≤ (2 : ℝ) ^ (15 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      have hrpow2 : (2 : ℝ) ^ (15 / 2 : ℝ) = 128 * Real.sqrt 2 := by
        rw [show (15 / 2 : ℝ) = (7 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add two_pos,
          ← Real.sqrt_eq_rpow]
        norm_num
      rw [hrpow2] at hrpow1
      linarith
    have hcr_le_4 : competitiveRatio Z.toStrategy u d ≤ alg1UpperBound 4 := by
      rw [competitiveRatio_eq_max, hcr0, hcr1, alg1UpperBound_four]
      exact max_le hval_le (by norm_num)
    exact le_trans hcr_le_4 (alg1UpperBound_mono le_rfl (le_of_lt hu) (le_of_lt hu))

/-- **Theorem 2** (`thm:nospeed_upbound`, `main.tex:434-440`): combined known-distance
upper-bound statement for Algorithm 1. -/
theorem theorem_nospeed_upbound {d : ℝ} (hd : 0 < d) :
    (∀ u, 1 ≤ u → u ≤ 4 → competitiveRatio (alg1Strategy d hd) u d = 9) ∧
    (∀ u, 4 < u →
      competitiveRatio (alg1Strategy d hd) u d ≤
        (56.18 : ℝ) * u ^ (4 - (Real.logb 2 (Real.logb 2 u)) ^ (-2 : ℤ))) :=
  ⟨fun _ hu1 hu4 ↦ alg1_competitiveRatio_eq_nine hd hu1 hu4,
   fun _ hu4 ↦ alg1_competitiveRatio_le hd hu4⟩

end Papers.arxiv_2404_14300
