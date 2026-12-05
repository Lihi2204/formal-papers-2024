module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Natal, Oleksiy Al-saadi, "Fast
   Simulation of Cellular Automata by Self-Composition", arXiv:2409.07065,
   https://arxiv.org/abs/2409.07065, DOI: https://doi.org/10.25088/ComplexSystems.34.3.259.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lambert `W₀` Analysis and Asymptotic Complexity Bounds

This module formalizes the analytic optimization from the proofs of Theorem 8 (`thr:faster`) and
Corollary 9 (`cor:memUsage`) of *Fast Simulation of Cellular Automata by Self-Composition*
(`arXiv:2409.07065`):

- Principal branch of the Lambert `W` function on `[0, ∞)` (`lambertW0`), its defining equation
  `W₀(y) * exp(W₀(y)) = y`, strict monotonicity, and asymptotic equivalence
  `W₀(y) / Real.log y → 1` as `y → ∞`.
- The exact real solution `optimalKReal r n` (Equation (11)) of the balance equation
  `n² / k = k² * 2^{2kr}` (Equation (10)), its uniqueness on `(0, ∞)`, and its asymptotic
  scaling `optimalKReal r n / Real.log n → 1 / (r * Real.log 2)`.
- The canonical integer self-composition depth `optimalK r n = ⌊optimalKReal r n⌋₊` (clamped at
  `1` for small `n`), satisfying `k³ * 2^{2kr} ≤ n²` for `n ≥ 2^r` and `k = Θ(log n)`.
- All `Asymptotics.IsBigO` time, space, and logarithmic word-width bounds used by Lemma 6, Lemma 7,
  Theorem 8, and Corollary 9.
-/

public section

namespace Papers.arxiv_2409_07065

open Filter Topology Asymptotics

/-! ## Principal Branch of the Lambert `W` Function on `[0, ∞)` -/

private theorem mul_exp_strictMonoOn : StrictMonoOn (fun x : ℝ => x * Real.exp x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 : x * Real.exp x < y * Real.exp x :=
    mul_lt_mul_of_pos_right hxy (Real.exp_pos x)
  have h2 : y * Real.exp x ≤ y * Real.exp y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hy
  exact h1.trans_le h2

private theorem exists_lambertW0 {y : ℝ} (hy : 0 ≤ y) :
    ∃ x : ℝ, 0 ≤ x ∧ x * Real.exp x = y := by
  have hcont : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Ici 0) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hmem : y ∈ Set.Icc ((0 : ℝ) * Real.exp 0) (y * Real.exp y) := by
    refine ⟨by simpa using hy, ?_⟩
    have hexp : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy
    nlinarith
  have hsub : Set.Icc ((0 : ℝ) * Real.exp 0) (y * Real.exp y) ⊆
      (fun x : ℝ => x * Real.exp x) '' Set.Icc 0 y :=
    intermediate_value_Icc hy (hcont.mono Set.Icc_subset_Ici_self)
  obtain ⟨x, hx, hfx⟩ := hsub hmem
  exact ⟨x, hx.1, hfx⟩

/-- Principal branch `W₀` of the Lambert `W` function on `[0, ∞)` (`0` on `(-∞, 0)`). -/
noncomputable def lambertW0 (y : ℝ) : ℝ :=
  if h : 0 ≤ y then Classical.choose (exists_lambertW0 h) else 0

theorem lambertW0_nonneg (y : ℝ) : 0 ≤ lambertW0 y := by
  unfold lambertW0
  split_ifs with h
  · exact (Classical.choose_spec (exists_lambertW0 h)).1
  · exact le_rfl

theorem lambertW0_mul_exp {y : ℝ} (hy : 0 ≤ y) :
    lambertW0 y * Real.exp (lambertW0 y) = y := by
  unfold lambertW0
  simp only [hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_lambertW0 hy)).2

theorem lambertW0_of_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    lambertW0 (x * Real.exp x) = x := by
  have hy : 0 ≤ x * Real.exp x := mul_nonneg hx (Real.exp_pos x).le
  have heq : lambertW0 (x * Real.exp x) * Real.exp (lambertW0 (x * Real.exp x)) =
      x * Real.exp x := lambertW0_mul_exp hy
  exact mul_exp_strictMonoOn.injOn (lambertW0_nonneg _) hx heq

theorem lambertW0_pos {y : ℝ} (hy : 0 < y) : 0 < lambertW0 y := by
  rcases eq_or_lt_of_le (lambertW0_nonneg y) with h0 | hpos
  · have := lambertW0_mul_exp hy.le
    rw [← h0, zero_mul] at this
    linarith
  · exact hpos

theorem lambertW0_strictMonoOn : StrictMonoOn lambertW0 (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  have hge : lambertW0 y₂ ≤ lambertW0 y₁ := not_lt.mp hle
  have hmul : lambertW0 y₂ * Real.exp (lambertW0 y₂) ≤ lambertW0 y₁ * Real.exp (lambertW0 y₁) := by
    rcases eq_or_lt_of_le hge with heq | hlt'
    · rw [heq]
    · exact (mul_exp_strictMonoOn (lambertW0_nonneg y₂) (lambertW0_nonneg y₁) hlt').le
  rw [lambertW0_mul_exp hy₁, lambertW0_mul_exp hy₂] at hmul
  linarith

theorem lambertW0_tendsto_atTop : Tendsto lambertW0 atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 * Real.exp (max b 0), fun y hy => ?_⟩
  have hm0 : 0 ≤ max b 0 := le_max_right b 0
  have hmy : 0 ≤ max b 0 * Real.exp (max b 0) := mul_nonneg hm0 (Real.exp_pos _).le
  have hle : max b 0 ≤ lambertW0 y := by
    rw [← lambertW0_of_mul_exp hm0]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (lambertW0_strictMonoOn hmy (hmy.trans hy) hlt).le
  exact (le_max_left b 0).trans hle

theorem lambertW0_div_log_tendsto_one :
    Tendsto (fun y : ℝ => lambertW0 y / Real.log y) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun y : ℝ => Real.log (lambertW0 y) / lambertW0 y) atTop (𝓝 0) :=
    hlog_div.comp lambertW0_tendsto_atTop
  have h1 : Tendsto (fun y : ℝ => 1 + Real.log (lambertW0 y) / lambertW0 y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hcomp
  have hinv : Tendsto (fun y : ℝ => (1 + Real.log (lambertW0 y) / lambertW0 y)⁻¹) atTop (𝓝 1) := by
    simpa using h1.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hw : 0 < lambertW0 y := lambertW0_pos hy0
  have hlog_eq : Real.log y = Real.log (lambertW0 y) + lambertW0 y := by
    conv_lhs => rw [← lambertW0_mul_exp hy0.le]
    rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog_eq]
  have hden : Real.log (lambertW0 y) + lambertW0 y ≠ 0 := by
    rw [← hlog_eq]; exact (Real.log_pos hy).ne'
  rw [show (1 + Real.log (lambertW0 y) / lambertW0 y)⁻¹ =
      lambertW0 y / (Real.log (lambertW0 y) + lambertW0 y) by
    field_simp [hw.ne', hden]
    rw [add_comm (lambertW0 y), div_self hden]]

/-! ## Exact Solution of Equation (10) and Equation (11) -/

/-- Exact real solution `k(n)` of Equation (10) (`n² / k = k² * 2^{2kr}`) given by Equation (11):
`k(n) = (3 / (2 r ln 2)) * W₀((2 r ln 2 / 3) * n^{2/3})`. -/
noncomputable def optimalKReal (r : ℕ) (n : ℝ) : ℝ :=
  (3 / (2 * (r : ℝ) * Real.log 2)) *
    lambertW0 ((2 * (r : ℝ) * Real.log 2 / 3) * n ^ ((2 : ℝ) / 3))

theorem optimalKReal_pos {r : ℕ} (hr : 0 < r) {n : ℝ} (hn : 0 < n) :
    0 < optimalKReal r n := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < 2 * (r : ℝ) * Real.log 2 / 3 := by positivity
  have harg : 0 < (2 * (r : ℝ) * Real.log 2 / 3) * n ^ ((2 : ℝ) / 3) := by positivity
  unfold optimalKReal
  exact mul_pos (by positivity) (lambertW0_pos harg)

/-- **Equation (10)–(11)**: `k = optimalKReal r n` satisfies `n² / k = k² * 2^{2kr}` for all
`r > 0` and `n > 0`. -/
theorem optimalKReal_eq_bigequality {r : ℕ} (hr : 0 < r) {n : ℝ} (hn : 0 < n) :
    n ^ 2 / optimalKReal r n =
      (optimalKReal r n) ^ 2 * (2 : ℝ) ^ (2 * optimalKReal r n * (r : ℝ)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := 2 * (r : ℝ) * Real.log 2 / 3
  have hc : 0 < c := by positivity
  set k : ℝ := optimalKReal r n
  have hk_pos : 0 < k := optimalKReal_pos hr hn
  have hck : c * k = lambertW0 (c * n ^ ((2 : ℝ) / 3)) := by
    change c * ((3 / (2 * (r : ℝ) * Real.log 2)) * lambertW0 (c * n ^ ((2 : ℝ) / 3))) = _
    have hmul : c * (3 / (2 * (r : ℝ) * Real.log 2)) = 1 := by
      dsimp [c]
      field_simp [hr'.ne', hlog2.ne']
    rw [← mul_assoc, hmul, one_mul]
  have harg_nn : 0 ≤ c * n ^ ((2 : ℝ) / 3) := by positivity
  have hW : (c * k) * Real.exp (c * k) = c * n ^ ((2 : ℝ) / 3) := by
    rw [hck]
    exact lambertW0_mul_exp harg_nn
  have hkexp : k * Real.exp (c * k) = n ^ ((2 : ℝ) / 3) := by
    have : c * (k * Real.exp (c * k)) = c * n ^ ((2 : ℝ) / 3) := by linarith
    exact mul_left_cancel₀ hc.ne' this
  have hcube : k ^ 3 * Real.exp (3 * (c * k)) = n ^ 2 := by
    have h1 := congrArg (fun z : ℝ => z ^ 3) hkexp
    simp only [mul_pow, ← Real.exp_nat_mul] at h1
    have hrpow : (n ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = n ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      norm_num
    rw [hrpow] at h1
    simpa [Nat.cast_ofNat] using h1
  have hpow2 : (2 : ℝ) ^ (2 * k * (r : ℝ)) = Real.exp (3 * (c * k)) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    dsimp [c]
    ring
  rw [hpow2, div_eq_iff hk_pos.ne']
  linarith

/-- Uniqueness of the positive real solution to Equation (10). -/
theorem optimalKReal_unique {r : ℕ} (hr : 0 < r) {n k : ℝ} (hn : 0 < n) (hk : 0 < k)
    (heq : n ^ 2 / k = k ^ 2 * (2 : ℝ) ^ (2 * k * (r : ℝ))) :
    k = optimalKReal r n := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := 2 * (r : ℝ) * Real.log 2 / 3
  have hc : 0 < c := by positivity
  have hcube : k ^ 3 * Real.exp (3 * (c * k)) = n ^ 2 := by
    have hpow2 : (2 : ℝ) ^ (2 * k * (r : ℝ)) = Real.exp (3 * (c * k)) := by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      dsimp [c]
      ring
    rw [hpow2, div_eq_iff hk.ne'] at heq
    linarith
  have hbase : k * Real.exp (c * k) = n ^ ((2 : ℝ) / 3) := by
    have h1 : (k * Real.exp (c * k)) ^ 3 = (n ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hrpow : (n ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = n ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        norm_num
      rw [hrpow]
      simpa [Nat.cast_ofNat] using hcube
    have hlhs_nn : 0 ≤ k * Real.exp (c * k) := by positivity
    have hrhs_nn : 0 ≤ n ^ ((2 : ℝ) / 3) := by positivity
    exact (pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : 3 ≠ 0)).mp h1
  have hW : (c * k) * Real.exp (c * k) = c * n ^ ((2 : ℝ) / 3) := by
    rw [mul_assoc, hbase]
  have hck : c * k = lambertW0 (c * n ^ ((2 : ℝ) / 3)) := by
    rw [← hW, lambertW0_of_mul_exp (by positivity)]
  have hmul : (3 / (2 * (r : ℝ) * Real.log 2)) * c = 1 := by
    dsimp [c]
    field_simp [hr'.ne', hlog2.ne']
  unfold optimalKReal
  change k = (3 / (2 * (r : ℝ) * Real.log 2)) * lambertW0 (c * n ^ ((2 : ℝ) / 3))
  rw [← hck, ← mul_assoc, hmul, one_mul]

/-- Asymptotic scaling: `optimalKReal r n / Real.log n → 1 / (r * Real.log 2)`. -/
theorem optimalKReal_div_log_tendsto {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℝ => optimalKReal r n / Real.log n) atTop
      (𝓝 (1 / ((r : ℝ) * Real.log 2))) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := 2 * (r : ℝ) * Real.log 2 / 3
  have hc : 0 < c := by positivity
  have harg_atTop : Tendsto (fun n : ℝ => c * n ^ ((2 : ℝ) / 3)) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_rpow_atTop (by norm_num))
  have hW_div : Tendsto (fun n : ℝ =>
      lambertW0 (c * n ^ ((2 : ℝ) / 3)) / Real.log (c * n ^ ((2 : ℝ) / 3))) atTop (𝓝 1) :=
    lambertW0_div_log_tendsto_one.comp harg_atTop
  have hlog_ratio : Tendsto (fun n : ℝ =>
      Real.log (c * n ^ ((2 : ℝ) / 3)) / Real.log n) atTop (𝓝 ((2 : ℝ) / 3)) := by
    have hlogc_div : Tendsto (fun n : ℝ => Real.log c / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hadd : Tendsto (fun n : ℝ => Real.log c / Real.log n + (2 : ℝ) / 3) atTop
        (𝓝 ((2 : ℝ) / 3)) := by
      simpa using hlogc_div.add tendsto_const_nhds
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hn0 : 0 < n := zero_lt_one.trans hn
    have hlogn : Real.log n ≠ 0 := (Real.log_pos hn).ne'
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0]
    field_simp [hlogn]
  have hprod := hW_div.mul hlog_ratio
  have hconst := hprod.const_mul (3 / (2 * (r : ℝ) * Real.log 2))
  have hval : (3 / (2 * (r : ℝ) * Real.log 2)) * (1 * ((2 : ℝ) / 3)) =
      1 / ((r : ℝ) * Real.log 2) := by
    field_simp [hr'.ne', hlog2.ne']
  rw [hval] at hconst
  refine hconst.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
      harg_atTop.eventually_gt_atTop (1 : ℝ)] with n hn harg
  have hlogarg : Real.log (c * n ^ ((2 : ℝ) / 3)) ≠ 0 := (Real.log_pos harg).ne'
  unfold optimalKReal
  change (3 / (2 * (r : ℝ) * Real.log 2)) *
      (lambertW0 (c * n ^ ((2 : ℝ) / 3)) / Real.log (c * n ^ ((2 : ℝ) / 3)) *
        (Real.log (c * n ^ ((2 : ℝ) / 3)) / Real.log n)) =
    ((3 / (2 * (r : ℝ) * Real.log 2)) * lambertW0 (c * n ^ ((2 : ℝ) / 3))) / Real.log n
  field_simp [hlogarg]

/-! ## Canonical Integer Self-Composition Depth `optimalK r n` -/

/-- The canonical integer self-composition depth `k(n)`: the largest `k ≥ 1` satisfying
`k³ * 2^{2kr} ≤ n²` (or `1` when `n < 2^r`). For `r ≥ 1` and `n ≥ 2^r`, this equals
`⌊optimalKReal r n⌋₊`. -/
@[expose] def optimalK (r n : ℕ) : ℕ :=
  max 1 (Nat.findGreatest (fun k => k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2) n)

theorem optimalK_pos (r n : ℕ) : 1 ≤ optimalK r n :=
  le_max_left _ _

theorem optimalK_le_self {r n : ℕ} (hn : 1 ≤ n) : optimalK r n ≤ n := by
  unfold optimalK
  have := Nat.findGreatest_le (P := fun k => k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2) n
  omega

theorem optimalK_eq_one_of_lt_two_pow {r n : ℕ} (h : n < 2 ^ r) : optimalK r n = 1 := by
  have hnot1 : ¬ (1 ^ 3 * 2 ^ (2 * 1 * r) ≤ n ^ 2) := by
    have hpow : 2 ^ (2 * 1 * r) = (2 ^ r) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [one_pow, one_mul, hpow]
    intro hle
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hle
    omega
  have hfg0 : Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n = 0 := by
    by_contra hne
    have hpos : 1 ≤ Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n := by omega
    have hspec := Nat.findGreatest_spec
      (P := fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) (Nat.zero_le n) (by simp)
    set m := Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n
    have hm1 : 1 ^ 3 * 2 ^ (2 * 1 * r) ≤ m ^ 3 * 2 ^ (2 * m * r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hpos 3)
        (Nat.pow_le_pow_right (by decide) (by
          have := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hpos); omega))
    exact hnot1 (hm1.trans hspec)
  simp [optimalK, hfg0]

theorem optimalK_cube_mul_pow_le {r n : ℕ} (hn : 2 ^ r ≤ n) :
    (optimalK r n) ^ 3 * 2 ^ (2 * optimalK r n * r) ≤ n ^ 2 := by
  have h1 : 1 ^ 3 * 2 ^ (2 * 1 * r) ≤ n ^ 2 := by
    have hpow : 2 ^ (2 * 1 * r) = (2 ^ r) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [one_pow, one_mul, hpow]
    exact Nat.pow_le_pow_left hn 2
  have hge1 : 1 ≤ Nat.findGreatest (fun k => k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2) n := by
    have h1n : 1 ≤ n := (Nat.one_le_two_pow).trans hn
    exact Nat.le_findGreatest h1n h1
  have heq : optimalK r n = Nat.findGreatest (fun k => k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2) n := by
    unfold optimalK
    omega
  rw [heq]
  exact Nat.findGreatest_spec (P := fun k => k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2)
    (Nat.zero_le n) (by simp)

theorem optimalK_succ_cube_mul_pow_gt (r n : ℕ) :
    n ^ 2 < (optimalK r n + 1) ^ 3 * 2 ^ (2 * (optimalK r n + 1) * r) := by
  set k := optimalK r n
  by_cases hbig : k < n
  · by_cases hfg : 1 ≤ Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n
    · have hk_eq : k = Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n := by
        simp [k, optimalK, Nat.max_eq_right hfg]
      have hgt : Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n < k + 1 := by
        omega
      have := Nat.findGreatest_is_greatest (P := fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2)
        hgt (by omega)
      omega
    · have h0 : Nat.findGreatest (fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2) n = 0 := by omega
      have hk1 : k = 1 := by simp [k, optimalK, h0]
      rw [hk1]
      have hnot1 : ¬ (1 ^ 3 * 2 ^ (2 * 1 * r) ≤ n ^ 2) := by
        intro h1
        have := Nat.le_findGreatest (P := fun m => m ^ 3 * 2 ^ (2 * m * r) ≤ n ^ 2)
          (by omega : 1 ≤ n) h1
        omega
      have hle : 1 ^ 3 * 2 ^ (2 * 1 * r) ≤ (1 + 1) ^ 3 * 2 ^ (2 * (1 + 1) * r) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3)
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · have hpow : 1 ≤ 2 ^ (2 * (k + 1) * r) := Nat.one_le_two_pow
    have hcube : n ^ 2 < (k + 1) ^ 3 := by
      have hnle : n ≤ k := not_lt.mp hbig
      have hk1 : 1 ≤ k := optimalK_pos r n
      have hsq : n ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hnle 2
      have hlt : k ^ 2 < (k + 1) ^ 3 := by nlinarith
      exact hsq.trans_lt hlt
    exact hcube.trans_le (Nat.le_mul_of_pos_right _ hpow)

theorem optimalK_eq_floor_optimalKReal {r n : ℕ} (hr : 0 < r) (hn : 2 ^ r ≤ n) :
    optimalK r n = ⌊optimalKReal r (n : ℝ)⌋₊ := by
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := (Nat.one_le_two_pow).trans hn
    exact_mod_cast this
  have hreal_eq := optimalKReal_eq_bigequality hr hn_pos
  have hreal_pos := optimalKReal_pos hr hn_pos
  have hreal_cube : (optimalKReal r (n : ℝ)) ^ 3 *
      (2 : ℝ) ^ (2 * optimalKReal r (n : ℝ) * (r : ℝ)) = (n : ℝ) ^ 2 := by
    rw [div_eq_iff hreal_pos.ne'] at hreal_eq
    linarith
  have hle_real : ((optimalK r n : ℕ) : ℝ) ≤ optimalKReal r (n : ℝ) := by
    by_contra hgt
    have hlt : optimalKReal r (n : ℝ) < (optimalK r n : ℝ) := not_le.mp hgt
    have hpow_lt : (2 : ℝ) ^ (2 * optimalKReal r (n : ℝ) * (r : ℝ)) <
        (2 : ℝ) ^ (2 * (optimalK r n : ℝ) * (r : ℝ)) := by
      apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      nlinarith
    have hcube_lt : (optimalKReal r (n : ℝ)) ^ 3 < (optimalK r n : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt hreal_pos.le (by norm_num)
    have hmul_lt : (n : ℝ) ^ 2 <
        (optimalK r n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * (optimalK r n : ℝ) * (r : ℝ)) := by
      rw [← hreal_cube]
      exact mul_lt_mul'' hcube_lt hpow_lt (by positivity) (by positivity)
    have hle_nat : (optimalK r n : ℝ) ^ 3 * (2 : ℝ) ^ (2 * (optimalK r n : ℝ) * (r : ℝ)) ≤
        (n : ℝ) ^ 2 := by
      have := optimalK_cube_mul_pow_le hn
      have hcast : ((optimalK r n ^ 3 * 2 ^ (2 * optimalK r n * r) : ℕ) : ℝ) ≤
        ((n ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast this
      have hrpow : (2 : ℝ) ^ (2 * (optimalK r n : ℝ) * (r : ℝ)) =
          ((2 ^ (2 * optimalK r n * r) : ℕ) : ℝ) := by
        have heq : (2 * (optimalK r n : ℝ) * (r : ℝ)) = ((2 * optimalK r n * r : ℕ) : ℝ) := by
          push_cast; ring
        rw [heq, Real.rpow_natCast]
        norm_cast
      rw [hrpow]
      simpa using hcast
    linarith
  have hlt_real : optimalKReal r (n : ℝ) < ((optimalK r n + 1 : ℕ) : ℝ) := by
    by_contra hge
    have hle : ((optimalK r n + 1 : ℕ) : ℝ) ≤ optimalKReal r (n : ℝ) := not_lt.mp hge
    have hpow_le : (2 : ℝ) ^ (2 * ((optimalK r n + 1 : ℕ) : ℝ) * (r : ℝ)) ≤
        (2 : ℝ) ^ (2 * optimalKReal r (n : ℝ) * (r : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      nlinarith
    have hcube_le : ((optimalK r n + 1 : ℕ) : ℝ) ^ 3 ≤ (optimalKReal r (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    have hmul_le : ((optimalK r n + 1 : ℕ) : ℝ) ^ 3 *
        (2 : ℝ) ^ (2 * ((optimalK r n + 1 : ℕ) : ℝ) * (r : ℝ)) ≤ (n : ℝ) ^ 2 := by
      rw [← hreal_cube]
      exact mul_le_mul hcube_le hpow_le (by positivity) (by positivity)
    have hgt_nat : (n : ℝ) ^ 2 < ((optimalK r n + 1 : ℕ) : ℝ) ^ 3 *
        (2 : ℝ) ^ (2 * ((optimalK r n + 1 : ℕ) : ℝ) * (r : ℝ)) := by
      have := optimalK_succ_cube_mul_pow_gt r n
      have hcast : ((n ^ 2 : ℕ) : ℝ) <
          (((optimalK r n + 1) ^ 3 * 2 ^ (2 * (optimalK r n + 1) * r) : ℕ) : ℝ) := by
        exact_mod_cast this
      have hrpow : (2 : ℝ) ^ (2 * ((optimalK r n + 1 : ℕ) : ℝ) * (r : ℝ)) =
          ((2 ^ (2 * (optimalK r n + 1) * r) : ℕ) : ℝ) := by
        have heq : (2 * ((optimalK r n + 1 : ℕ) : ℝ) * (r : ℝ)) =
            ((2 * (optimalK r n + 1) * r : ℕ) : ℝ) := by
          push_cast; ring
        rw [heq, Real.rpow_natCast]
        norm_cast
      rw [hrpow]
      simpa using hcast
    linarith
  symm
  exact (Nat.floor_eq_iff hreal_pos.le).mpr ⟨hle_real, by simpa [Nat.cast_add] using hlt_real⟩

/-- Upper and lower logarithmic bounds on `optimalK r n` for all sufficiently large `n`. -/
theorem optimalK_eventually_theta_log {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) ≤ (optimalK r n : ℝ) ∧
      (optimalK r n : ℝ) ≤ (2 / ((r : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hnat := (optimalKReal_div_log_tendsto hr).comp tendsto_natCast_atTop_atTop
  have hlim_pos : (0 : ℝ) < 1 / ((r : ℝ) * Real.log 2) := by positivity
  have hlow_ev : ∀ᶠ n : ℕ in atTop,
      (3 / (4 * (r : ℝ) * Real.log 2)) ≤ optimalKReal r (n : ℝ) / Real.log (n : ℝ) := by
    have hlt : (3 / (4 * (r : ℝ) * Real.log 2)) < 1 / ((r : ℝ) * Real.log 2) := by
      have : (3 : ℝ) / 4 < 1 := by norm_num
      have h1 : (3 / (4 * (r : ℝ) * Real.log 2)) = (3 / 4) * (1 / ((r : ℝ) * Real.log 2)) := by
        ring
      rw [h1]
      nlinarith
    exact hnat.eventually (eventually_ge_nhds hlt)
  have hhi_ev : ∀ᶠ n : ℕ in atTop,
      optimalKReal r (n : ℝ) / Real.log (n : ℝ) ≤ (2 / ((r : ℝ) * Real.log 2)) := by
    have hgt : 1 / ((r : ℝ) * Real.log 2) < 2 / ((r : ℝ) * Real.log 2) := by
      have h1 : 2 / ((r : ℝ) * Real.log 2) = 2 * (1 / ((r : ℝ) * Real.log 2)) := by ring
      rw [h1]
      linarith
    exact hnat.eventually (eventually_le_nhds hgt)
  have hlog_big : ∀ᶠ n : ℕ in atTop, 4 * (r : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hpow_big : ∀ᶠ n : ℕ in atTop, 2 ^ r ≤ n := eventually_ge_atTop (2 ^ r)
  have hgt1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 1
  filter_upwards [hlow_ev, hhi_ev, hlog_big, hpow_big, hgt1] with n hlow hhi hlb hpow hn1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hfl : optimalK r n = ⌊optimalKReal r (n : ℝ)⌋₊ := optimalK_eq_floor_optimalKReal hr hpow
  have hfl_le : (optimalK r n : ℝ) ≤ optimalKReal r (n : ℝ) := by
    rw [hfl]
    exact Nat.floor_le (optimalKReal_pos hr (zero_lt_one.trans hn1)).le
  have hfl_ge : optimalKReal r (n : ℝ) - 1 < (optimalK r n : ℝ) := by
    rw [hfl]
    have := Nat.lt_floor_add_one (optimalKReal r (n : ℝ))
    linarith
  have hKR_low : (3 / (4 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) ≤ optimalKReal r (n : ℝ) := by
    exact (le_div_iff₀ hlogn).mp hlow
  have hKR_hi : optimalKReal r (n : ℝ) ≤ (2 / ((r : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
    exact (div_le_iff₀ hlogn).mp hhi
  have h1_le : (1 : ℝ) ≤ (1 / (4 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
    have : 4 * (r : ℝ) * Real.log 2 > 0 := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ this]
    linarith
  constructor
  · have hsplit : (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) =
        (3 / (4 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) -
        (1 / (4 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by ring
    linarith
  · exact hfl_le.trans hKR_hi

/-! ## Asymptotic `IsBigO` Bounds for Lemmas 6–7, Theorem 8, and Corollary 9 -/

theorem isBigO_log_pow_div_self (p : ℕ) :
    (fun n : ℕ => (Real.log (n : ℝ)) ^ p) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (p + 1 : ℝ) by positivity)
  have hnat := h.comp_tendsto tendsto_natCast_atTop_atTop
  have hpow : (fun n : ℕ => (Real.log (n : ℝ)) ^ p) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ p / (n : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using this
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 one_pos), eventually_ge_atTop 2]
      with n hn hn2
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nn p), abs_of_pos hpos, one_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hlog_nn p)
      hpos.le)] at hn
    exact (div_le_one hpos).mp hn.le
  exact hpow

/-- Asymptotic time bound for Lemma 6 (`lem:fastFold`): `C * k² * 2^{2kr} + D = O(k² * 2^{2kr})`. -/
theorem isBigO_fastFold_time (r C D : ℕ) :
    (fun k : ℕ => ((C * k ^ 2 * 2 ^ (2 * k * r) + D : ℕ) : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r)) := by
  rw [isBigO_iff]
  refine ⟨(C + D : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k * r) := by
    exact_mod_cast Nat.one_le_two_pow (n := 2 * k * r)
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r) := by nlinarith
  have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [abs_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Asymptotic time bound for Lemma 7 (`lem:fastRadius`): `C * n + D = O(n)`. -/
theorem isBigO_linear_nat (C D : ℕ) :
    (fun n : ℕ => ((C * n + D : ℕ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(C + D : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  rw [abs_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Key asymptotic bound for Theorem 8 (`thr:faster`): for any fixed `r > 0` and constants
`A, B, C, D`, the combined cost of choosing `k = optimalK r n`, building `Bᶠ` (`O(k² 2^{2kr})`),
running `⌊(n - 1) / k⌋` steps of `Bᶠ` (`O(n² / k)`), and running `(n - 1) % k` remainder steps of
`Bᴴ` (`O(k * n)`) is `O(n² / log n)`. -/
theorem isBigO_fastSim_time {r : ℕ} (hr : 0 < r) (A B C D : ℕ) :
    (fun n : ℕ =>
      ((A * (optimalK r n) ^ 2 * 2 ^ (2 * optimalK r n * r) +
        B * ((n / optimalK r n + 1) * n) +
        C * (optimalK r n * n) + D : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog_sq_div : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have h0 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using this
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 one_pos), eventually_ge_atTop 2]
      with n hn hn2
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg hlog_nn 2) hpos.le)] at hn
    exact (div_le_one hpos).mp hn.le
  rw [isBigO_iff]
  set Klow : ℝ := 2 * (r : ℝ) * Real.log 2
  set Khi : ℝ := 2 / ((r : ℝ) * Real.log 2)
  refine ⟨((A : ℝ) + 2 * (B : ℝ)) * Klow + (C : ℝ) * Khi + (D : ℝ) + 1, ?_⟩
  filter_upwards [optimalK_eventually_theta_log hr, eventually_ge_atTop (max (2 ^ r) 3),
      hlog_sq_div] with n ⟨hkl, hkh⟩ hn_big hlsq
  have hn_pow : 2 ^ r ≤ n := (le_max_left _ _).trans hn_big
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h3 : (Real.exp 1 : ℝ) < (n : ℝ) := by
      have hexp : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      exact hexp.trans_le (by exact_mod_cast hn3)
    have := Real.log_lt_log (Real.exp_pos 1) h3
    simpa [Real.log_exp] using this
  set k : ℕ := optimalK r n
  have hk_pos_nat : 1 ≤ k := optimalK_pos r n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hcube_nat : k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2 := optimalK_cube_mul_pow_le hn_pow
  have hcube : (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k * r) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hcube_nat
  -- Bound 1: `k^2 * 2^(2kr) ≤ n^2 / k ≤ Klow * n^2 / log n`
  have hterm1 : (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r) ≤ Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have h1 : (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r) ≤ (n : ℝ) ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have h2 : (n : ℝ) ^ 2 / (k : ℝ) ≤ Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
      rw [div_le_iff₀ hk_pos]
      have hkl' : Real.log (n : ℝ) / Klow ≤ (k : ℝ) := by
        have hEq : (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) =
          Real.log (n : ℝ) / Klow := by
          dsimp [Klow]; ring
        linarith
      have hKlow_pos : 0 < Klow := by positivity
      calc (n : ℝ) ^ 2
          = Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) * (Real.log (n : ℝ) / Klow) := by
            field_simp [hlog_pos.ne', hKlow_pos.ne']
        _ ≤ Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) * (k : ℝ) := by
            gcongr
    exact h1.trans h2
  -- Bound 2: `(n / k + 1) * n ≤ 2 * Klow * n^2 / log n`
  have hterm2 : (((n / k + 1) * n : ℕ) : ℝ) ≤ 2 * Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have hdiv_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast Nat.div_mul_le_self n k
    have hnk_le : ((n / k : ℕ) : ℝ) ≤ Klow * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hKlow_pos : 0 < Klow := by positivity
      have hkl' : Real.log (n : ℝ) / Klow ≤ (k : ℝ) := by
        have hEq : (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) =
          Real.log (n : ℝ) / Klow := by
          dsimp [Klow]; ring
        linarith
      refine hdiv_le.trans ?_
      rw [div_le_iff₀ hk_pos]
      calc (n : ℝ) = Klow * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / Klow) := by
            field_simp [hlog_pos.ne', hKlow_pos.ne']
        _ ≤ Klow * ((n : ℝ) / Real.log (n : ℝ)) * (k : ℝ) := by gcongr
    have h1_le : (1 : ℝ) ≤ Klow * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hKlow_pos : 0 < Klow := by positivity
      have hkl' : Real.log (n : ℝ) / Klow ≤ (k : ℝ) := by
        have hEq : (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) =
          Real.log (n : ℝ) / Klow := by
          dsimp [Klow]; ring
        linarith
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h1 : (1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := (one_le_div hlog_pos).mpr hlog_le_n
      have hK1 : 1 ≤ Klow ∨ Klow < 1 := le_or_gt 1 Klow
      -- Even simpler: `n / k ≥ 0` and `(n / k + 1) ≤ (n / k) + (n / Real.log n)` wait:
      -- Use `k ≤ n`? Wait: `Klow` could be `< 1` if `r = 1`? No! `2 * 1 * log 2 = 1.386 > 1`!
      have hKge1 : (1 : ℝ) ≤ Klow := by
        have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        dsimp [Klow]
        nlinarith
      nlinarith
    push_cast
    calc (((n / k : ℕ) : ℝ) + 1) * (n : ℝ)
        ≤ (Klow * ((n : ℝ) / Real.log (n : ℝ)) +
          Klow * ((n : ℝ) / Real.log (n : ℝ))) * (n : ℝ) := by
          gcongr
      _ = 2 * Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by ring
  -- Bound 3: `k * n ≤ Khi * n * log n ≤ Khi * n^2 / log n`
  have hterm3 : ((k * n : ℕ) : ℝ) ≤ Khi * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have hkn : ((k * n : ℕ) : ℝ) ≤ Khi * Real.log (n : ℝ) * (n : ℝ) := by
      push_cast
      nlinarith
    have hlog_n : Real.log (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      nlinarith
    have hKhi_nn : 0 ≤ Khi := by positivity
    exact hkn.trans (by nlinarith)
  -- Bound 4: `1 ≤ n^2 / log n`
  have hterm4 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    rw [one_le_div hlog_pos]
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    nlinarith
  have htarget_nn : 0 ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg htarget_nn]
  rw [abs_of_nonneg (by positivity)]
  push_cast
  have hA : (A : ℝ) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * r)) ≤
      (A : ℝ) * Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg A)
    linarith
  have hB : (B : ℝ) * ((((n / k : ℕ) : ℝ) + 1) * (n : ℝ)) ≤
      2 * (B : ℝ) * Klow * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (by simpa using hterm2) (Nat.cast_nonneg B)
    linarith
  have hC : (C : ℝ) * ((k : ℝ) * (n : ℝ)) ≤
      (C : ℝ) * Khi * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (by simpa using hterm3) (Nat.cast_nonneg C)
    linarith
  have hD : (D : ℝ) ≤ (D : ℝ) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    nlinarith
  linarith

/-- Key asymptotic space bound for Corollary 9 (`cor:memUsage`): for any fixed `r > 0` and
constants `A, B, C`, the combined memory footprint of `Bᶠ` (`O(2^{2kr})`), the two active
configuration buffers (`O(n)`), the `fastFold` scratch arrays (`O(k)`), and constant overhead
is `O(n² / (log n)³)`. -/
theorem isBigO_fastSim_space {r : ℕ} (hr : 0 < r) (A B C D : ℕ) :
    (fun n : ℕ =>
      ((A * 2 ^ (2 * optimalK r n * r) + B * n + C * optimalK r n + D : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_div : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
    have h0 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using this
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 one_pos), eventually_ge_atTop 2]
      with n hn hn2
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg hlog_nn 3) hpos.le)] at hn
    exact (div_le_one hpos).mp hn.le
  rw [isBigO_iff]
  set Klow : ℝ := 2 * (r : ℝ) * Real.log 2
  set Khi : ℝ := 2 / ((r : ℝ) * Real.log 2)
  refine ⟨(A : ℝ) * Klow ^ 3 + (B : ℝ) + (C : ℝ) * Khi + (D : ℝ) + 1, ?_⟩
  filter_upwards [optimalK_eventually_theta_log hr, eventually_ge_atTop (max (2 ^ r) 3),
      hlog3_div] with n ⟨hkl, hkh⟩ hn_big hl3
  have hn_pow : 2 ^ r ≤ n := (le_max_left _ _).trans hn_big
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h3 : (Real.exp 1 : ℝ) < (n : ℝ) := by
      have hexp : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      exact hexp.trans_le (by exact_mod_cast hn3)
    have := Real.log_lt_log (Real.exp_pos 1) h3
    simpa [Real.log_exp] using this
  set k : ℕ := optimalK r n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast optimalK_pos r n
  have hcube : (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k * r) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast optimalK_cube_mul_pow_le hn_pow
  -- Bound 1: `2^(2kr) ≤ n^2 / k^3 ≤ Klow^3 * n^2 / (log n)^3`
  have hterm1 : (2 : ℝ) ^ (2 * k * r) ≤ Klow ^ 3 * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
    have hKlow_pos : 0 < Klow := by positivity
    have hkl' : Real.log (n : ℝ) / Klow ≤ (k : ℝ) := by
      have hEq : (1 / (2 * (r : ℝ) * Real.log 2)) * Real.log (n : ℝ) = Real.log (n : ℝ) / Klow := by
        dsimp [Klow]; ring
      linarith
    have hk3_low : (Real.log (n : ℝ) / Klow) ^ 3 ≤ (k : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hkl' 3
    have h1 : (2 : ℝ) ^ (2 * k * r) ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hk_pos 3)]
      linarith
    have h2 : (n : ℝ) ^ 2 / (k : ℝ) ^ 3 ≤ Klow ^ 3 * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
      rw [div_le_iff₀ (pow_pos hk_pos 3)]
      calc (n : ℝ) ^ 2
          = Klow ^ 3 * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) * (Real.log (n : ℝ) / Klow) ^ 3 := by
            field_simp [hlog_pos.ne', hKlow_pos.ne']
        _ ≤ Klow ^ 3 * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) * (k : ℝ) ^ 3 := by gcongr
    exact h1.trans h2
  -- Bound 2: `n ≤ n^2 / (log n)^3`
  have hterm2 : (n : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 3)]
    nlinarith
  -- Bound 3: `k ≤ Khi * log n ≤ Khi * n^2 / (log n)^3`
  have hterm3 : (k : ℝ) ≤ Khi * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
      have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have := mul_le_mul_of_nonneg_left (le_of_lt (one_lt_pow₀ hlog_gt1 (by norm_num : 2 ≠ 0)))
          hlog_pos.le
        nlinarith
      exact h1.trans (hl3.trans hterm2)
    have hKhi_nn : 0 ≤ Khi := by positivity
    exact hkh.trans (by nlinarith)
  -- Bound 4: `1 ≤ n^2 / (log n)^3`
  have hterm4 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact hn1.trans hterm2
  have htarget_nn : 0 ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg htarget_nn]
  rw [abs_of_nonneg (by positivity)]
  push_cast
  have hA : (A : ℝ) * (2 : ℝ) ^ (2 * k * r) ≤
      (A : ℝ) * Klow ^ 3 * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg A)
    linarith
  have hB : (B : ℝ) * (n : ℝ) ≤ (B : ℝ) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
    nlinarith
  have hC : (C : ℝ) * (k : ℝ) ≤ (C : ℝ) * Khi * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hterm3 (Nat.cast_nonneg C)
    linarith
  have hD : (D : ℝ) ≤ (D : ℝ) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by nlinarith
  linarith

end Papers.arxiv_2409_07065
