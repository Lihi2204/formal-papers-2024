module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11874.Methodology

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional Worst-Case, Average-Case, and Lambert-`W_0` Threshold Analysis (§5.3–§5.4 of
`arXiv:2410.11874`)

This module proves all results of Sections 5.3 and 5.4 of `arXiv:2410.11874` under standard Lean
axioms:

* **§5.3 2D worst-case complexity**: continuous integral and discrete sum closed forms for
  `M = n^2`, exact full coupon-collector limits `T_worst(n) / n^4 → 1 / 2` and
  `T_worst(n) / (n^2 H_{n^2})^2 → 0`, and asymptotic order `T_worst(n) = Θ(n^4)`
  (`main.tex:3136–3226`).
* **§5.4 2D average-case complexity and Lambert-`W_0` percolation threshold approximations**:
  - Subquadratic, linear-density (`k = ξ n^2`, `0 < ξ < 1`), and full-grid (`k = n^2`) asymptotic
    limits of `modelCluster (n^2)`, `c0Hat2D n`, and `c1Hat2D n` (`main.tex:3278–3330`).
  - Insertion-probability regime limits `lim_{n → ∞} (1 - E(i_n) / n^2)` across `i_n = o(n^2)`
    (`→ 1`), `i_n = ξ n^2` (`→ exp(-ξ)`), and `i_n = n^2 H_{n^2}` (`→ 0`) (`main.tex:3432–3473`).
  - Average-case complexity `T_avg(n, I_n) / I_n → 1` for every horizon `I_n → ∞` with
    `I_n = O(n^2)`, yielding `T_avg(n, I_n) = Θ(n^2)` (and in particular `O(n^2)`) whenever
    `I_n = Θ(n^2)`, as well as for the discrete estimator `ĉ_1` (`main.tex:3253–3493`).
  - Normalized occupancy-ratio limits `E(ξ n^2) / E(n^2 H_{n^2}) → 1 - e^(-ξ)`,
    `E(I(n^2, ⌊ξ n^2⌋)) / E(n^2 H_{n^2}) → ξ` (`main.tex:3506–3534`), and the Euler–Mascheroni
    refined limit `E(n^2 (H_{n^2} - ln(n^2 - ξ n^2))) / E(n^2 H_{n^2}) → 1 - (1 - ξ) / e^γ`
    (`main.tex:3556–3561`).
  - Exact principal Lambert-`W_0` intersection solutions `1 - e^(-ξ) = 1 - ξ ↔ ξ = W_0(1) ∈
    (0.567143, 0.567144)` with ordinate `1 - W_0(1) ∈ (0.432856, 0.432857)` (`main.tex:3546–3552`),
    and `1 - e^(-ξ) = (1 - ξ) / e^γ ↔ ξ = W_0(exp(-1 + e^γ + γ)) - e^γ + 1 ∈ (0.405, 0.407)`
    (`main.tex:3572–3582`).
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! ### §5.3 2D Worst-Case Time Complexity (`main.tex:3136–3226`) -/

/-- **2D Worst-Case Continuous and Discrete Time Complexity** (`main.tex:3136–3226`): on an
`n × n` matrix (`M = n^2`), both the continuous integral `∫_0^{n^2 H_{n^2}}` and the discrete sum
`∑_{i=0}^{⌊n^2 H_{n^2}⌋}` have exact closed forms, satisfy `lim_{n → ∞} T_worst(n) / n^4 = 1 / 2`
and `lim_{n → ∞} T_worst(n) / (n^2 H_{n^2})^2 = 0`, and have asymptotic order `Θ(n^4)`. -/
theorem worstCase_complexity_2D :
    (∀ n ≥ 2, ∀ I : ℝ,
      (∫ t in (0 : ℝ)..I, worstCaseIterCost (n ^ 2) t) = worstCaseClosedInt (n ^ 2) I) ∧
    (∀ n ≥ 2, ∀ L : ℕ,
      worstCaseDiscSum (n ^ 2) L = worstCaseClosedDisc (n ^ 2) (L : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedInt (n ^ 2) (fullExpectedIters (n ^ 2)) / (n : ℝ) ^ 4)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦
      worstCaseClosedInt (n ^ 2) (fullExpectedIters (n ^ 2)) / (fullExpectedIters (n ^ 2)) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedDisc (n ^ 2) (fullExpectedIters (n ^ 2)) / (n : ℝ) ^ 4)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦
      worstCaseClosedDisc (n ^ 2) (fullExpectedIters (n ^ 2)) / (fullExpectedIters (n ^ 2)) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ worstCaseDiscSum (n ^ 2) ⌊fullExpectedIters (n ^ 2)⌋₊ / (n : ℝ) ^ 4)
      atTop (𝓝 (1 / 2)) ∧
    (fun n : ℕ ↦ worstCaseDiscSum (n ^ 2) ⌊fullExpectedIters (n ^ 2)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 4) := by
  have hw := worstCase_couponCollector_limits
  have hsq : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hpow4 : ∀ n : ℕ, ((n ^ 2 : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 4 := fun n ↦ by push_cast; ring
  have hsum4 : Tendsto
      (fun n : ℕ ↦ worstCaseDiscSum (n ^ 2) ⌊fullExpectedIters (n ^ 2)⌋₊ / (n : ℝ) ^ 4)
      atTop (𝓝 (1 / 2)) := by
    simpa only [Function.comp_def, hpow4] using hw.2.2.2.2.comp hsq
  refine ⟨fun n hn ↦ (worstCase_closed_forms (show 2 ≤ n ^ 2 by nlinarith)).1,
    fun n hn ↦ (worstCase_closed_forms (show 2 ≤ n ^ 2 by nlinarith)).2,
    by simpa only [Function.comp_def, hpow4] using hw.1.comp hsq,
    by simpa only [Function.comp_def] using hw.2.1.comp hsq,
    by simpa only [Function.comp_def, hpow4] using hw.2.2.1.comp hsq,
    by simpa only [Function.comp_def] using hw.2.2.2.1.comp hsq,
    hsum4, Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hsum4.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)), eventually_ge_atTop 1] with n hmem hn
    have hn4 : 0 < (n : ℝ) ^ 4 := by positivity
    have hle := ((div_lt_one hn4).mp hmem.2).le
    have hge := ((lt_div_iff₀ hn4).mp hmem.1).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hge),
      abs_of_pos hn4, one_mul]
    exact hle
  · filter_upwards [hsum4.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)),
      eventually_ge_atTop 1] with n hgt hn
    have hn4 : 0 < (n : ℝ) ^ 4 := by positivity
    have hge := ((lt_div_iff₀ hn4).mp hgt).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn4,
      abs_of_nonneg (le_trans (by positivity) hge)]
    linarith

/-! ### §5.4 2D Estimator Regimes, Average-Case Complexity, and Lambert-`W_0` Thresholds -/

/-- **2D Cluster Model and Scalar-Field Estimator Regime Limits** (`main.tex:3278–3330`):
* When `k_n > 0` and `k_n = o(n^2)`: `modelCluster (n^2) (k_n) → 1`,
  `c0Hat2D n (k_n / n^2) → 0`, and `c1Hat2D n (k_n / n^2) → 1`.
* At fixed density `p ∈ (0, 1)` (`k = p n^2`): `modelCluster (n^2) (p n^2) → 1 / (1 - p)`,
  `c0Hat2D n p → c0Raw2D p`, and `c1Hat2D n p → c1Raw2D p`.
* At full occupancy `k = n^2` (`p = 1`): `modelCluster (n^2) (n^2) = n^2`,
  `c0Hat2D n 1 = n^2`, and `c1Hat2D n 1 = n^2`. -/
theorem estimator_regime_limits_2D :
    (∀ k : ℕ → ℝ, (∀ᶠ n in atTop, 0 < k n) → k =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
      Tendsto (fun n : ℕ ↦ modelCluster (n ^ 2) (k n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ c0Hat2D n (k n / (n : ℝ) ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ c1Hat2D n (k n / (n : ℝ) ^ 2)) atTop (𝓝 1)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ modelCluster (n ^ 2) (p * (n : ℝ) ^ 2)) atTop (𝓝 (1 / (1 - p))) ∧
      Tendsto (fun n : ℕ ↦ c0Hat2D n p) atTop (𝓝 (c0Raw2D p)) ∧
      Tendsto (fun n : ℕ ↦ c1Hat2D n p) atTop (𝓝 (c1Raw2D p))) ∧
    (∀ n ≥ 1, modelCluster (n ^ 2) ((n : ℝ) ^ 2) = (n : ℝ) ^ 2 ∧
      c0Hat2D n 1 = (n : ℝ) ^ 2 ∧ c1Hat2D n 1 = (n : ℝ) ^ 2) := by
  have hnsq_inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine ⟨fun k hk_pos hko ↦ ?_, fun p hp ↦ ?_, fun n hn ↦ ?_⟩
  · set p : ℕ → ℝ := fun n ↦ k n / (n : ℝ) ^ 2
    have hp0 : Tendsto p atTop (𝓝 0) := hko.tendsto_div_nhds_zero
    have hmod : Tendsto (fun n : ℕ ↦ modelCluster (n ^ 2) (k n)) atTop (𝓝 1) := by
      have hd : Tendsto (fun n : ℕ ↦ 1 - p n + 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).add hnsq_inv
      have h1 := hd.inv₀ one_ne_zero; rw [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [modelCluster_eq_div, Nat.cast_pow, p]; field_simp
    have hc0 : Tendsto (fun n : ℕ ↦ c0Hat2D n (p n)) atTop (𝓝 0) := by
      have hp_gt : Tendsto p atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨hp0, by filter_upwards [hk_pos, eventually_ge_atTop 1] with n hk hn
                 exact Set.mem_Ioi.mpr (div_pos hk (by positivity))⟩
      have hlog2 : Tendsto (fun n : ℕ ↦ 3 * Real.log (p n) ^ 2 + 2 / (n : ℝ) ^ 2)
          atTop atTop := by
        have hl : Tendsto (fun n : ℕ ↦ Real.log (p n) ^ 2) atTop atTop :=
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).comp
            (Real.tendsto_log_nhdsGT_zero.comp hp_gt)).congr fun n ↦ by
            simp [Function.comp_apply]
        have h2inv : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
          simpa only [mul_one_div, mul_zero] using hnsq_inv.const_mul (2 : ℝ)
        exact (hl.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add h2inv
      refine ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlog2).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [c0Hat2D_eq_div]; field_simp
    have hc1 : Tendsto (fun n : ℕ ↦ c1Hat2D n (p n)) atTop (𝓝 1) := by
      let num (x : ℝ) := x * (x ^ 5 - x ^ 4 + x ^ 3 + 2 * x ^ 2 + x - 1) + 1
      let den (x : ℝ) := (x ^ 2 + 1) * (x ^ 2 + x + 1) * (x - 1) ^ 2
      have hnum : Tendsto (fun n ↦ num (p n)) atTop (𝓝 1) := by
        have hc : Continuous num := by unfold num; fun_prop
        have ht := hc.continuousAt.tendsto.comp hp0
        rwa [show num 0 = 1 by simp [num]] at ht
      have hden : Tendsto (fun n ↦ den (p n)) atTop (𝓝 1) := by
        have hc : Continuous den := by unfold den; fun_prop
        have ht := hc.continuousAt.tendsto.comp hp0
        rwa [show den 0 = 1 by simp [den]] at ht
      have hdd : Tendsto (fun n ↦ den (p n) + num (p n) * (1 / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa using hden.add (hnum.mul hnsq_inv)
      have hq := hnum.div hdd one_ne_zero; rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat2D_eq_div, num, den]; field_simp
    exact ⟨hmod, hc0, hc1⟩
  · have hp0 : 0 < p := hp.1
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    refine ⟨?_, ?_, ?_⟩
    · have hd : Tendsto (fun n : ℕ ↦ (1 - p) + 1 / (n : ℝ) ^ 2) atTop (𝓝 (1 - p)) := by
        simpa using (tendsto_const_nhds (x := 1 - p)).add hnsq_inv
      have h1 := hd.inv₀ h1p; rw [← one_div] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [modelCluster_eq_div, Nat.cast_pow]; field_simp
    · have hd : Tendsto (fun n : ℕ ↦ 3 * Real.log p ^ 2 + 2 * (1 / (n : ℝ) ^ 2))
          atTop (𝓝 (3 * Real.log p ^ 2)) := by
        simpa using (tendsto_const_nhds (x := 3 * Real.log p ^ 2)).add (hnsq_inv.const_mul 2)
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div hd
        (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hlog))
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [Pi.div_apply, c0Hat2D_eq_div]; field_simp
    · set num := p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1
      set den := (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2
      have hden : den ≠ 0 := by
        simp only [den]; exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
          (pow_ne_zero 2 (sub_ne_zero.mpr hp.2.ne))
      have hd : Tendsto (fun n : ℕ ↦ den + num * (1 / (n : ℝ) ^ 2)) atTop (𝓝 den) := by
        simpa using (tendsto_const_nhds (x := den)).add (hnsq_inv.const_mul num)
      have h := (tendsto_const_nhds (x := num)).div hd hden
      have hcd : num / den = c1Raw2D p := by simp only [c1Raw2D_eq_div, num, den]; ring
      rw [hcd] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat2D_eq_div, num, den]; field_simp
  · have : 0 < n := by omega
    refine ⟨by simp [modelCluster_eq_div], by simp [c0Hat2D_eq_div], ?_⟩
    simp only [c1Hat2D_eq_div]; norm_num

/-- **2D Insertion Probability and Average-Case Complexity** (`main.tex:3253–3493`):
* For `i_n ≥ 0` with `i_n = o(n^2)`, `1 - E_{n^2}(i_n) / n^2 → 1`; at `i_n = ξ n^2`,
  `1 - E_{n^2}(ξ n^2) / n^2 → e^(-ξ)`; and at `i_n = n^2 H_{n^2}`, `1 - E_{n^2}(i_n) / n^2 → 0`.
* For every stopping-time horizon `I : ℕ → ℝ` with `I n → ∞` and `I = O(n^2)`, both the
  continuous integral and discrete sum of `avgCaseIterCost (n^2)` satisfy `T_avg(n) / I(n) → 1`,
  and in particular for `I = Θ(n^2)`, `T_avg(n) = Θ(n^2)` (and `T_avg(n) = O(n^2)`). -/
theorem avgCase_complexity_2D :
    (∀ i : ℕ → ℝ, i =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
      Tendsto (fun n : ℕ ↦ 1 - expectedElements (n ^ 2) (i n) / (n : ℝ) ^ 2) atTop (𝓝 1)) ∧
    (∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦ 1 - expectedElements (n ^ 2) (ξ * (n : ℝ) ^ 2) / (n : ℝ) ^ 2)
        atTop (𝓝 (Real.exp (-ξ)))) ∧
    Tendsto (fun n : ℕ ↦
      1 - expectedElements (n ^ 2) (fullExpectedIters (n ^ 2)) / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
    (∀ I : ℕ → ℝ, Tendsto I atTop atTop → I =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
      Tendsto (fun n : ℕ ↦ avgCaseClosedInt (n ^ 2) (I n) / I n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ avgCaseDiscSum (n ^ 2) ⌊I n⌋₊ / I n) atTop (𝓝 1)) ∧
    (∀ I : ℕ → ℝ, Tendsto I atTop atTop → I =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) →
      (fun n : ℕ ↦ avgCaseDiscSum (n ^ 2) ⌊I n⌋₊) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) := by
  have hsq : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hmlog : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2))
      atTop (𝓝 (-1)) := by
    have hnsq_i : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hsub1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnsq_i
    have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub1, by
        filter_upwards [eventually_ge_atTop 1] with n _
        exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [Function.comp_apply]; field_simp; ring
  have h1sub : ∀ n ≥ 2, ∀ t : ℝ,
      1 - expectedElements (n ^ 2) t / (n : ℝ) ^ 2 =
        Real.exp (t * Real.log (1 - 1 / (n : ℝ) ^ 2)) := by
    intro n hn t
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hq : 0 < 1 - 1 / (n : ℝ) ^ 2 := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, Nat.cast_pow]
    rw [mul_div_cancel_left₀ _ (by linarith), sub_sub_cancel, Real.rpow_def_of_pos hq, mul_comm]
  refine ⟨fun i hio ↦ ?_, fun ξ ↦ ?_, ?_, fun I hI hO ↦ ?_, fun I hI hT ↦ ?_⟩
  · have hl : Tendsto (fun n ↦ (i n / (n : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
      simpa using hio.tendsto_div_nhds_zero.mul hmlog
    have hexp : Tendsto (fun n ↦ Real.exp ((i n / (n : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hl
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [h1sub n hn]; congr 1; field_simp
  · have hl : Tendsto (fun n : ℕ ↦ ξ * ((n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2)))
        atTop (𝓝 (-ξ)) := by
      have h := hmlog.const_mul ξ
      rwa [mul_neg_one] at h
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (ξ * ((n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2))))
        atTop (𝓝 (Real.exp (-ξ))) := by
      simpa only [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hl
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [h1sub n hn]; congr 1; ring
  · have hm := (UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime.div_atTop
      tendsto_natCast_atTop_atTop).comp hsq
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [Function.comp_apply, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
      fullExpectedIters_eq_coupon, Nat.cast_pow]
    rw [mul_div_cancel_left₀ _ hne, mul_div_cancel_left₀ _ hne, sub_sub_cancel]
  · exact avgCase_linear_horizon_limits hsq hI (by simpa only [Nat.cast_pow] using hO)
  · have hlim := (avgCase_linear_horizon_limits hsq hI (by simpa only [Nat.cast_pow] using hT.1)).2
    have hTI : (fun n : ℕ ↦ avgCaseDiscSum (n ^ 2) ⌊I n⌋₊) =Θ[atTop] I := by
      refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
      · filter_upwards [hlim.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) < 2)), hI.eventually (eventually_gt_atTop 0)] with n hm hi
        have hle := ((div_lt_iff₀ hi).mp hm.2).le
        have hge := ((lt_div_iff₀ hi).mp hm.1).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
          abs_of_nonneg (le_trans (by positivity) hge)]
        exact hle
      · filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
          hI.eventually (eventually_gt_atTop 0)] with n hgt hi
        have hge := ((lt_div_iff₀ hi).mp hgt).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
          abs_of_nonneg (le_trans (by positivity) hge)]
        linarith
    exact hTI.trans hT

/-- **2D Occupancy-Ratio Parameterizations and Lambert-`W_0` Threshold Approximations**
(`main.tex:3506–3582`):
1. `lim_{n → ∞} E(ξ n^2) / E(n^2 H_{n^2}) = 1 - e^(-ξ)` (`main.tex:3506–3509`);
2. `lim_{n → ∞} E(I(n^2, ⌊ξ n^2⌋)) / E(n^2 H_{n^2}) = ξ` for `ξ ∈ (0, 1)` (`main.tex:3525–3534`);
3. `lim_{n → ∞} E(n^2 (H_{n^2} - ln(n^2 - ξ n^2))) / E(n^2 H_{n^2}) = 1 - (1 - ξ) / e^γ` for
   `ξ ∈ [0, 1)` (`main.tex:3556–3561`);
4. First intersection (`main.tex:3546–3552`): `1 - e^(-ξ) = 1 - ξ ↔ ξ = W_0(1)` with
   `0.567143 < W_0(1) < 0.567144` and `0.432856 < 1 - W_0(1) < 0.432857`;
5. Euler–Mascheroni intersection (`main.tex:3572–3582`):
   `1 - e^(-ξ) = (1 - ξ) / e^γ ↔ ξ = W_0(exp(-1 + e^γ + γ)) - e^γ + 1`, with unique root
   `ξ* ∈ (0.405, 0.407)` and ordinate `1 - e^(-ξ*) ∈ (0.333, 0.335)`. -/
theorem lambertW_threshold_approximations_2D :
    (∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦
        expectedElements (n ^ 2) (ξ * (n : ℝ) ^ 2) /
          expectedElements (n ^ 2) (fullExpectedIters (n ^ 2)))
        atTop (𝓝 (1 - Real.exp (-ξ)))) ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦
        expectedElements (n ^ 2) (partialExpectedIters (n ^ 2) ⌊ξ * (n : ℝ) ^ 2⌋₊) /
          expectedElements (n ^ 2) (fullExpectedIters (n ^ 2)))
        atTop (𝓝 ξ)) ∧
    (∀ ξ ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦
        expectedElements (n ^ 2)
            ((n : ℝ) ^ 2 * ((harmonic (n ^ 2) : ℝ) - Real.log ((n : ℝ) ^ 2 - ξ * (n : ℝ) ^ 2))) /
          expectedElements (n ^ 2) (fullExpectedIters (n ^ 2)))
        atTop (𝓝 (1 - (1 - ξ) / Real.exp Real.eulerMascheroniConstant))) ∧
    ((∀ ξ : ℝ, 1 - Real.exp (-ξ) = 1 - ξ ↔ ξ = principalLambertW 1) ∧
      0.567143 < principalLambertW 1 ∧ principalLambertW 1 < 0.567144 ∧
      1 - Real.exp (-principalLambertW 1) = 1 - principalLambertW 1 ∧
      0.432856 < 1 - principalLambertW 1 ∧ 1 - principalLambertW 1 < 0.432857) ∧
    (let γ := Real.eulerMascheroniConstant
     let ξStar := principalLambertW (Real.exp (-1 + Real.exp γ + γ)) - Real.exp γ + 1
     (∀ ξ : ℝ, 1 - Real.exp (-ξ) = (1 - ξ) / Real.exp γ ↔ ξ = ξStar) ∧
      0.405 < ξStar ∧ ξStar < 0.407 ∧
      0.333 < 1 - Real.exp (-ξStar) ∧ 1 - Real.exp (-ξStar) < 0.335) := by
  have hsq : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hden1 : Tendsto
      (fun n : ℕ ↦ expectedElements (n ^ 2) (fullExpectedIters (n ^ 2)) / (n : ℝ) ^ 2)
      atTop (𝓝 1) := by
    have h0 := avgCase_complexity_2D.2.2.1
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hratio_of : ∀ (f : ℕ → ℝ) (c : ℝ),
      Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ f n) atTop (𝓝 c) →
      Tendsto (fun n : ℕ ↦ expectedElements (n ^ 2) (f n) /
        expectedElements (n ^ 2) (fullExpectedIters (n ^ 2))) atTop (𝓝 c) := fun f c h ↦ by
    have hq := h.div hden1 one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [Pi.div_apply, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
      Nat.cast_pow]
    field_simp
  refine ⟨fun ξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_, ?_⟩
  · refine hratio_of _ _ ?_
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (avgCase_complexity_2D.2.1 ξ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub, Nat.cast_pow,
      mul_div_cancel_left₀ _ hne, sub_sub_cancel]
  · refine hratio_of _ _ ?_
    have hp := (UniformOccupancy.tendsto_one_sub_inv_pow_partialCouponCollector_linear hξ.1.le
      hξ.2).comp hsq
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / ((n ^ 2 : ℕ) : ℝ)) ^
        UniformOccupancy.partialCouponCollectorTime (n ^ 2) ⌊ξ * ((n ^ 2 : ℕ) : ℝ)⌋₊)
        atTop (𝓝 ξ) := by
      simpa only [Function.comp_def, sub_sub_cancel] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp [partialExpectedIters_eq_partial]
  · refine hratio_of _ _ ?_
    have hdiff : Tendsto
        (fun n : ℕ ↦ (harmonic (n ^ 2) : ℝ) - Real.log ((n : ℝ) ^ 2 - ξ * (n : ℝ) ^ 2))
        atTop (𝓝 (Real.eulerMascheroniConstant - Real.log (1 - ξ))) := by
      have hg := Real.tendsto_harmonic_sub_log.comp hsq
      refine (hg.sub (tendsto_const_nhds (x := Real.log (1 - ξ)))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnsq : 0 < (n : ℝ) ^ 2 := by positivity
      have h1x : 0 < 1 - ξ := sub_pos.mpr hξ.2
      simp only [Function.comp_apply, Nat.cast_pow,
        show (n : ℝ) ^ 2 - ξ * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * (1 - ξ) by ring,
        Real.log_mul hnsq.ne' h1x.ne']
      ring
    have hmlog : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2))
        atTop (𝓝 (-1)) := by
      have hnsq_i : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have hsub1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnsq_i
      have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub1, by
          filter_upwards [eventually_ge_atTop 1] with n _
          exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
      refine (tendsto_log_div_sub_one_nhdsLT.comp harg).neg.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      simp only [Function.comp_apply]; field_simp; ring
    have hexp_lim : Tendsto
        (fun n : ℕ ↦ Real.exp (((n : ℝ) ^ 2 * Real.log (1 - 1 / (n : ℝ) ^ 2)) *
          ((harmonic (n ^ 2) : ℝ) - Real.log ((n : ℝ) ^ 2 - ξ * (n : ℝ) ^ 2))))
        atTop (𝓝 ((1 - ξ) / Real.exp Real.eulerMascheroniConstant)) := by
      have ht := Real.continuous_exp.continuousAt.tendsto.comp (hmlog.mul hdiff)
      have h1x : 0 < 1 - ξ := sub_pos.mpr hξ.2
      have hval : Real.exp ((-1) * (Real.eulerMascheroniConstant - Real.log (1 - ξ))) =
          (1 - ξ) / Real.exp Real.eulerMascheroniConstant := by
        rw [show (-1 : ℝ) * (Real.eulerMascheroniConstant - Real.log (1 - ξ)) =
          Real.log (1 - ξ) - Real.eulerMascheroniConstant by ring,
          Real.exp_sub, Real.exp_log h1x]
      rwa [hval] at ht
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hq : 0 < 1 - 1 / (n : ℝ) ^ 2 := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [Real.rpow_def_of_pos hq]; congr 2; ring
  · have hb := PaperLib.Real.lambertW0_one_bounds
    have hexp := PaperLib.Real.exp_neg_lambertW0_one
    refine ⟨fun _ ↦ PaperLib.Real.one_sub_exp_neg_eq_one_sub_iff,
      by simp only [principalLambertW_eq_lambertW0]; linarith [hb.1],
      by simp only [principalLambertW_eq_lambertW0]; linarith [hb.2],
      by simp [principalLambertW_eq_lambertW0, hexp],
        by simp only [principalLambertW_eq_lambertW0]; linarith [hb.2],
      by simp only [principalLambertW_eq_lambertW0]; linarith [hb.1]⟩
  · set γ := Real.eulerMascheroniConstant
    set c := Real.exp (-γ)
    set ξStar := principalLambertW (Real.exp (-1 + Real.exp γ + γ)) - Real.exp γ + 1
    have hiff : ∀ ξ : ℝ, 1 - Real.exp (-ξ) = (1 - ξ) / Real.exp γ ↔ ξ = ξStar := by
      intro ξ
      rw [div_eq_inv_mul, ← Real.exp_neg,
        PaperLib.Real.one_sub_exp_neg_eq_mul_one_sub_iff (Real.exp_pos (-γ))]
      have hinv : (Real.exp (-γ))⁻¹ = Real.exp γ := by rw [Real.exp_neg, inv_inv]
      have harg : Real.exp γ * Real.exp (Real.exp γ - 1) = Real.exp (-1 + Real.exp γ + γ) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [ξStar, principalLambertW_eq_lambertW0, hinv, harg]
    have hgamma_bounds : (0.577 : ℝ) < γ ∧ γ < 0.5775 := by
      let a (k : ℕ) : ℝ := (harmonic k : ℝ) - Real.log (k : ℝ) - 1 / (2 * (k : ℝ))
      let u (k : ℕ) : ℝ := a k + 1 / (10 * (k : ℝ) ^ 2)
      let l (k : ℕ) : ℝ := a k + 1 / (16 * (k : ℝ) ^ 2)
      have hlog_poly : ∀ x : ℝ, 0 < x →
          x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) ∧
            Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
        intro x hx
        have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) x,
            HasDerivAt (fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4))
              (t ^ 4 / (1 + t)) t := by
          intro t ht
          have ht1 : 0 < 1 + t := by linarith [ht.1]
          have hl : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
            simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log ht1.ne'
          have hp : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
              (1 - t + t ^ 2 - t ^ 3) t := by
            convert (((hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t).div_const 2))).add
              ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4) using 1
            ring
          convert hl.sub hp using 1; field_simp; ring
        have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) x,
            HasDerivAt (fun s ↦ (s - s ^ 2 / 2 + s ^ 3 / 3) - Real.log (1 + s))
              (t ^ 3 / (1 + t)) t := by
          intro t ht
          have ht1 : 0 < 1 + t := by linarith [ht.1]
          have hl : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
            simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log ht1.ne'
          have hp : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3)
              (1 - t + t ^ 2) t := by
            convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 3 t).div_const 3) using 1
            ring
          convert hp.sub hl using 1; field_simp; ring
        have hm1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
          (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd1 t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht ↦ by rw [interior_Icc] at ht; have := ht.1; positivity)
          (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
        have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
          (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd2 t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht ↦ by rw [interior_Icc] at ht; have := ht.1; positivity)
          (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
        dsimp only at hm1 hm2
        have hz1 : Real.log (1 + 0) - ((0 : ℝ) - 0 ^ 2 / 2 + 0 ^ 3 / 3 - 0 ^ 4 / 4) = 0 := by
          norm_num
        have hz2 : ((0 : ℝ) - 0 ^ 2 / 2 + 0 ^ 3 / 3) - Real.log (1 + 0) = 0 := by norm_num
        exact ⟨by linarith, by linarith⟩
      have hu_anti : ∀ k ≥ 8, u (k + 1) ≤ u k := by
        intro k hk
        have hkr : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hkp : 0 < (k : ℝ) := by linarith
        have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
            Real.log (1 + 1 / (k : ℝ)) := by
          rw [← Real.log_div (by positivity) hkp.ne']; congr 1; field_simp
        have hp := (hlog_poly (1 / (k : ℝ)) (by positivity)).1
        simp only [u, a, harmonic_succ]; push_cast
        have hdiff : 1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * (k : ℝ)) +
              1 / (10 * ((k : ℝ) + 1) ^ 2) - 1 / (10 * (k : ℝ) ^ 2) ≤
            (1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
              (1 / (k : ℝ)) ^ 4 / 4 := by
          rw [← sub_nonneg]
          have hrat : ((1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
              (1 / (k : ℝ)) ^ 4 / 4) -
              (1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * (k : ℝ)) +
                1 / (10 * ((k : ℝ) + 1) ^ 2) - 1 / (10 * (k : ℝ) ^ 2)) =
              (2 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 - 10 * (k : ℝ) - 15) /
                (60 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 2) := by field_simp; ring
          rw [hrat]
          refine div_nonneg ?_ (by positivity)
          nlinarith [sq_nonneg ((k : ℝ) - 8)]
        simp only [one_div] at hdiff hp hlog_step ⊢; linarith
      have hl_mono : ∀ k ≥ 8, l k ≤ l (k + 1) := by
        intro k hk
        have hkr : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hkp : 0 < (k : ℝ) := by linarith
        have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
            Real.log (1 + 1 / (k : ℝ)) := by
          rw [← Real.log_div (by positivity) hkp.ne']; congr 1; field_simp
        have hp := (hlog_poly (1 / (k : ℝ)) (by positivity)).2
        simp only [l, a, harmonic_succ]; push_cast
        have hdiff : (1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 ≤
            1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * (k : ℝ)) +
              1 / (16 * ((k : ℝ) + 1) ^ 2) - 1 / (16 * (k : ℝ) ^ 2) := by
          rw [← sub_nonneg]
          have hrat : (1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * (k : ℝ)) +
              1 / (16 * ((k : ℝ) + 1) ^ 2) - 1 / (16 * (k : ℝ) ^ 2)) -
              ((1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3) =
              (2 * (k : ℝ) ^ 2 - 11 * (k : ℝ) - 16) /
                (48 * (k : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 2) := by field_simp; ring
          rw [hrat]
          exact div_nonneg (by nlinarith) (by positivity)
        simp only [one_div] at hdiff hp hlog_step ⊢; linarith
      have ha_lim : Tendsto a atTop (𝓝 γ) := by
        simpa only [a, γ, sub_zero] using Real.tendsto_harmonic_sub_log.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
      have hsq_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2) atTop atTop := by
        simpa only [Function.comp_def] using
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hu_lim : Tendsto u atTop (𝓝 γ) := by
        simpa only [u, add_zero] using ha_lim.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (hsq_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 10)))
      have hl_lim : Tendsto l atTop (𝓝 γ) := by
        simpa only [l, add_zero] using ha_lim.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (hsq_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 16)))
      have hu8 : γ ≤ u 8 := le_of_tendsto hu_lim (by
        filter_upwards [eventually_ge_atTop 8] with k hk
        induction k, hk using _root_.Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih => exact (hu_anti m hm).trans ih)
      have hl16 : l 16 ≤ γ := ge_of_tendsto hl_lim (by
        filter_upwards [eventually_ge_atTop 16] with k hk
        induction k, hk using _root_.Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih => exact ih.trans (hl_mono m (by omega)))
      have hln2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hln2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
      have hln8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; rfl
      have hln16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; rfl
      have hH8 : (harmonic 8 : ℝ) = 761 / 280 := by simp [harmonic_succ]; norm_num
      have hH16 : (harmonic 16 : ℝ) = 2436559 / 720720 := by simp [harmonic_succ]; norm_num
      simp only [u, l, a, Nat.cast_ofNat, hH8, hH16, hln8, hln16] at hu8 hl16
      exact ⟨by linarith, by linarith⟩
    have hexp_taylor_lo : ∀ x : ℝ, 0 ≤ x →
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := fun x hx ↦ by
      have hs := Real.sum_le_exp_of_nonneg hx 5
      have heq : ∑ m ∈ range 5, x ^ m / (m.factorial : ℝ) =
          1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
        simp only [sum_range_succ, sum_range_zero, _root_.Nat.factorial]; push_cast; ring
      linarith
    have hexp_taylor_hi : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 :=
      fun x hx hx1 ↦ by
        have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx]; exact hx1)
          (n := 5) (by omega)
        rw [abs_le] at hb
        have hsum : ∑ m ∈ range 5, x ^ m / (m.factorial : ℝ) =
            1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
          simp only [sum_range_succ, sum_range_zero, _root_.Nat.factorial]; push_cast; ring
        have hrr : |x| ^ 5 * (((5 : ℕ).succ : ℝ) / (((5 : ℕ).factorial : ℝ) * (5 : ℕ))) =
            x ^ 5 / 100 := by
          rw [abs_of_nonneg hx, show (5 : ℕ).factorial = 120 from rfl]; push_cast; ring
        linarith [hb.2]
    have heg_lo : (1.78 : ℝ) < Real.exp γ :=
      lt_trans (lt_of_lt_of_le (by norm_num) (hexp_taylor_lo 0.577 (by norm_num)))
        (Real.exp_lt_exp.mpr hgamma_bounds.1)
    have heg_hi : Real.exp γ < 1.7817 :=
      lt_trans (Real.exp_lt_exp.mpr hgamma_bounds.2)
        (lt_of_le_of_lt (hexp_taylor_hi 0.5775 (by norm_num) (by norm_num)) (by norm_num))
    have heq_root : 1 - Real.exp (-ξStar) = (1 - ξStar) / Real.exp γ := (hiff ξStar).mpr rfl
    have hg_mono : StrictMono (fun ξ : ℝ ↦ 1 - Real.exp (-ξ) - (1 - ξ) / Real.exp γ) := by
      intro x y hxy
      have h1 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
      have h2 : (1 - y) / Real.exp γ < (1 - x) / Real.exp γ :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos γ)
      linarith
    have hlo : (0.405 : ℝ) < ξStar := by
      by_contra hle; rw [not_lt] at hle
      have hval : 1 - Real.exp (-ξStar) - (1 - ξStar) / Real.exp γ ≤
          1 - Real.exp (-0.405) - (1 - 0.405) / Real.exp γ := hg_mono.monotone hle
      rw [heq_root, sub_self] at hval
      have he405 : Real.exp 0.405 < 1.49932 := lt_of_le_of_lt
        (hexp_taylor_hi 0.405 (by norm_num) (by norm_num)) (by norm_num)
      have hem405 : (1 : ℝ) / 1.49932 < Real.exp (-0.405) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]; exact he405
      have hrhs : (0.595 : ℝ) / 1.7817 < (1 - 0.405) / Real.exp γ := by
        rw [show (1 : ℝ) - 0.405 = 0.595 by norm_num]
        exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos γ) heg_hi
      linarith
    have hhi2 : ξStar < 0.4064 := by
      by_contra hge; rw [not_lt] at hge
      have hval : 1 - Real.exp (-0.4064) - (1 - 0.4064) / Real.exp γ ≤
          1 - Real.exp (-ξStar) - (1 - ξStar) / Real.exp γ := hg_mono.monotone hge
      rw [heq_root, sub_self] at hval
      have he : (1.5013 : ℝ) < Real.exp 0.4064 := lt_of_lt_of_le (by norm_num)
        (hexp_taylor_lo 0.4064 (by norm_num))
      have hem : Real.exp (-0.4064) < 1 / 1.5013 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]; exact he
      have hr : (1 - 0.4064) / Real.exp γ < 0.5936 / 1.78 := by
        rw [show (1 : ℝ) - 0.4064 = 0.5936 by norm_num]
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) heg_lo
      linarith
    have hhi : ξStar < 0.407 := by linarith
    have hord_lo : (0.333 : ℝ) < 1 - Real.exp (-ξStar) := by
      rw [heq_root]
      calc (0.333 : ℝ) < (1 - 0.4064) / 1.7817 := by norm_num
        _ < (1 - ξStar) / Real.exp γ :=
            lt_trans (div_lt_div_of_pos_right (by linarith) (by norm_num))
              (div_lt_div_of_pos_left (by linarith) (Real.exp_pos γ) heg_hi)
    have hord_hi : 1 - Real.exp (-ξStar) < 0.335 := by
      rw [heq_root]
      calc (1 - ξStar) / Real.exp γ < (1 - 0.405) / 1.78 :=
            lt_trans (div_lt_div_of_pos_right (by linarith) (Real.exp_pos γ))
              (div_lt_div_of_pos_left (by norm_num) (by norm_num) heg_lo)
        _ < 0.335 := by norm_num
    exact ⟨hiff, hlo, hhi, hord_lo, hord_hi⟩

end Papers.arxiv_2410_11874
