module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.OptimalSets

/-!
# Constrained Quantization Limit, Dimension, and Coefficient

Asymptotic behavior of the $n$th constrained quantization error $V_n(P)$ of the classical Cantor
probability distribution with respect to the line-segment constraint family
$S_j = \{ (x, y) \in \mathbb{R}^2 : -1/j \le x \le 1 \text{ and } y = x + 1/j \}$, establishing the
limiting error $V_\infty(P) = 3/16$, the constrained quantization dimension $D(P) = 2$, and the
exact asymptotic behavior of the constrained quantization coefficient.

## Main declarations

- `constrainedQuantizationError_two_pow_sub`, `constrainedQuantizationError_gt_three_sixteenths`,
  `hasConstrainedQuantizationLimit_planarCantorMeasure`
- `hasConstrainedQuantizationDim_planarCantorMeasure`
- `tendsto_sq_mul_constrainedQuantizationError_sub_atTop`,
  `tendsto_constrainedQuantizationCoeffSeq_two`, `hasConstrainedQuantizationCoeff_two`,
  `not_tendsto_constrainedQuantizationCoeffSeq_two_atTop`

## Source correspondence

- Section 1 (`arXiv:2401.01958`): limiting error $V_\infty(P)$, constrained quantization
  dimension $D(P)$, and $\kappa$-dimensional constrained quantization coefficient
  (`\eqref{eq00100}`).
- Section 3 (`arXiv:2401.01958`): Theorem 3.6 and Theorem 3.7.

## Formalization Notes

- Exponent discrepancy in Theorem 3.7 of `arXiv:2401.01958`: Definition 1.1
  (`\eqref{eq00100}`) defines the $\kappa$-dimensional constrained quantization coefficient as
  $\lim_{n \to \infty} n^{2/\kappa}(V_n(P) - V_\infty(P))$. For $\kappa = D(P) = 2$, the exponent
  is $2 / D(P) = 1$, and $\lim_{n \to \infty} n^{2/2}(V_n(P) - 3/16) = 1/2$ (formalized in
  `tendsto_constrainedQuantizationCoeffSeq_two` and `hasConstrainedQuantizationCoeff_two`, with
  `not_tendsto_constrainedQuantizationCoeffSeq_two_atTop` disproving divergence to $+\infty$ at
  $\kappa = 2$). The proof of Theorem 3.7 instead evaluates the quadratic-rate limit
  $\lim_{n \to \infty} n^2 (V_n(P) - 3/16) = +\infty$ ($\kappa = 1$), formalized in
  `tendsto_sq_mul_constrainedQuantizationError_sub_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Limiting Error $V_\infty(P) = 3/16$ and Sandwiched Dyadic Bounds -/

section LimitingQuantizationError

/-- Excess dyadic quantization error
$V_{2^k}(P) - \frac{3}{16} = \frac{1}{2 \cdot 4^k} + \frac{1}{2 \cdot 2^k} + \frac{1}{16 \cdot 9^k}$
for all $k \in \mathbb{N}$. -/
theorem constrainedQuantizationError_two_pow_sub (k : ℕ) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg (2 ^ k) - 3 / 16 =
      1 / (2 * (4 : ℝ) ^ k) + 1 / (2 * (2 : ℝ) ^ k) + 1 / (16 * (9 : ℝ) ^ k) := by
  rw [constrainedQuantizationError_two_pow k]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hz1 : (2 : ℝ) ^ (3 - 2 * (k : ℤ)) = 8 / ((2 : ℝ) ^ k) ^ 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
      show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm 2 k, pow_mul]; norm_num
  have hz2 : (2 : ℝ) ^ (3 - (k : ℤ)) = 8 / (2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
      zpow_natCast]; norm_num
  have hz3 : (9 : ℝ) ^ (-(k : ℤ)) = 1 / (9 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hz1, hz2, hz3, h4eq]
  field_simp [h2pos.ne', h9pos.ne']; simp only [← pow_mul, mul_comm k 2]; ring

private lemma two_pow_sub_lower_bound (k : ℕ) :
    1 / (2 * (2 : ℝ) ^ k) ≤
      constrainedQuantizationError planarCantorMeasure cantorConstraintSeg (2 ^ k) - 3 / 16 := by
  rw [constrainedQuantizationError_two_pow_sub k]
  have h4 : 0 ≤ 1 / (2 * (4 : ℝ) ^ k) := by positivity
  have h9 : 0 ≤ 1 / (16 * (9 : ℝ) ^ k) := by positivity
  linarith

private lemma two_pow_sub_upper_bound (k : ℕ) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg (2 ^ k) - 3 / 16 ≤
      2 / (2 : ℝ) ^ k := by
  rw [constrainedQuantizationError_two_pow_sub k]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2_le_4 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2_le_9 : (2 : ℝ) ^ k ≤ (9 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h4 : 1 / (2 * (4 : ℝ) ^ k) ≤ 1 / (2 * (2 : ℝ) ^ k) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h9 : 1 / (16 * (9 : ℝ) ^ k) ≤ 1 / (16 * (2 : ℝ) ^ k) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h16 : 1 / (16 * (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ k :=
    one_div_le_one_div_of_le h2pos (by linarith)
  have hhalf : 1 / (2 * (2 : ℝ) ^ k) + 1 / (2 * (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
    field_simp [h2pos.ne']; ring
  have htwo : 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k = 2 / (2 : ℝ) ^ k := by ring
  linarith

private lemma tendsto_cantorDyadicLevel_atTop :
    Tendsto cantorDyadicLevel atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ b, fun n hn ↦ ?_⟩
  rw [cantorDyadicLevel_def]
  exact Nat.le_log_of_pow_le Nat.one_lt_two hn

private lemma constrainedQuantizationError_sub_dyadic_sandwich {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (2 : ℝ) ^ (cantorDyadicLevel n + 1)) ≤
        constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16 ∧
      constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16 ≤
        2 / (2 : ℝ) ^ cantorDyadicLevel n := by
  set k : ℕ := cantorDyadicLevel n
  have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt hn
  have hanti_lo := constrainedQuantizationError_anti (μ := planarCantorMeasure)
    (S := cantorConstraintSeg) hn hk_bounds.2.le (cantorConstraintSeg_nonempty le_rfl)
  have hanti_hi := constrainedQuantizationError_anti (μ := planarCantorMeasure)
    (S := cantorConstraintSeg) Nat.one_le_two_pow hk_bounds.1 (cantorConstraintSeg_nonempty le_rfl)
  refine ⟨?_, ?_⟩
  · linarith [two_pow_sub_lower_bound (k + 1)]
  · linarith [two_pow_sub_upper_bound k]

/-- For every $n \ge 1$, the $n$th constrained quantization error strictly exceeds $3/16$. -/
theorem constrainedQuantizationError_gt_three_sixteenths {n : ℕ} (hn : 1 ≤ n) :
    3 / 16 < constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n := by
  have hlo := (constrainedQuantizationError_sub_dyadic_sandwich hn).1
  have hpos : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ (cantorDyadicLevel n + 1)) := by positivity
  linarith

/-- The $n$th constrained quantization error $V_n(P)$ converges to $V_\infty(P) = 3/16$ as
$n \to \infty$. -/
theorem hasConstrainedQuantizationLimit_planarCantorMeasure :
    HasConstrainedQuantizationLimit planarCantorMeasure cantorConstraintSeg (3 / 16) := by
  rw [hasConstrainedQuantizationLimit_iff]
  have hsub : Tendsto
      (fun n : ℕ ↦ constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 2 / (2 : ℝ) ^ cantorDyadicLevel n) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun k : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
      have hcomp := hgeom.comp tendsto_cantorDyadicLevel_atTop
      convert hcomp using 1
      ext n; simp [div_eq_mul_inv, inv_pow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlo := (constrainedQuantizationError_sub_dyadic_sandwich hn).1
      have hpos : (0 : ℝ) ≤ 1 / (2 * (2 : ℝ) ^ (cantorDyadicLevel n + 1)) := by positivity
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (constrainedQuantizationError_sub_dyadic_sandwich hn).2
  convert hsub.add_const (3 / 16) using 1
  · ext n; ring
  · norm_num

end LimitingQuantizationError

/-! ### Constrained Quantization Dimension $D(P) = 2$ (Theorem 3.6) -/

section ConstrainedQuantizationDimension

private lemma tendsto_two_mul_nat_div_add_two :
    Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 2) := by
  have h : Tendsto (fun k : ℕ ↦ 2 - 4 / ((k : ℝ) + 2)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun k : ℕ ↦ 4 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk0]; ring

private lemma tendsto_two_mul_add_one_div_sub_one :
    Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) / ((k : ℝ) - 1)) atTop (𝓝 2) := by
  have h : Tendsto (fun k : ℕ ↦ 2 + 4 / ((k : ℝ) - 1)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun k : ℕ ↦ 4 / ((k : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hk0]; ring

/-- Theorem 3.6: the constrained quantization dimension $D(P)$ of the classical
Cantor distribution with respect to $(S_j)_{j \ge 1}$ exists and equals $2$. -/
theorem hasConstrainedQuantizationDim_planarCantorMeasure :
    HasConstrainedQuantizationDim planarCantorMeasure cantorConstraintSeg (3 / 16) 2 := by
  refine ⟨hasConstrainedQuantizationLimit_planarCantorMeasure, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_lim : Tendsto (fun n : ℕ ↦
      2 * (cantorDyadicLevel n : ℝ) / ((cantorDyadicLevel n : ℝ) + 2)) atTop (𝓝 2) :=
    tendsto_two_mul_nat_div_add_two.comp tendsto_cantorDyadicLevel_atTop
  have hhi_lim : Tendsto (fun n : ℕ ↦
      2 * ((cantorDyadicLevel n : ℝ) + 1) / ((cantorDyadicLevel n : ℝ) - 1)) atTop (𝓝 2) :=
    tendsto_two_mul_add_one_div_sub_one.comp tendsto_cantorDyadicLevel_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    set k : ℕ := cantorDyadicLevel n
    have hk2 : 2 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hn)
    have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt (by omega : 1 ≤ n)
    have hs := constrainedQuantizationError_sub_dyadic_sandwich (by omega : 1 ≤ n)
    have hdiff_pos : 0 <
        constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16 :=
      sub_pos.mpr (constrainedQuantizationError_gt_three_sixteenths (by omega))
    have hhi_pow : 2 / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ) + 1) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_one]
      ring
    have hlo_pow : 1 / (2 * (2 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
      rw [zpow_neg, show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_succ (2 : ℝ) (k + 1)]
      ring
    have hlog_hi : Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) ≤
        (-(k : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_le_log hdiff_pos hs.2
      rwa [hhi_pow, Real.log_zpow, Int.cast_add, Int.cast_neg, Int.cast_natCast,
        Int.cast_one] at h1
    have hlog_lo : (-((k : ℝ) + 2)) * Real.log 2 ≤ Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) := by
      have h1 := Real.log_le_log (by positivity) hs.1
      rwa [hlo_pow, Real.log_zpow, Int.cast_neg, Int.cast_add, Int.cast_natCast,
        Int.cast_ofNat] at h1
    have hden_pos : 0 < -Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hden_le : -Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) ≤
        ((k : ℝ) + 2) * Real.log 2 := by
      linarith
    have hnum_ge : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hk_bounds.1 : (2 : ℝ) ^ k ≤ n)
      rwa [Real.log_pow] at h1
    calc 2 * (k : ℝ) / ((k : ℝ) + 2)
        = (2 * (k : ℝ) * Real.log 2) / (((k : ℝ) + 2) * Real.log 2) := by
            field_simp [hlog2.ne']
      _ ≤ (2 * Real.log (n : ℝ)) / -Real.log
            (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) := by
            refine div_le_div₀ (by positivity) (by linarith) hden_pos hden_le
  · filter_upwards [eventually_ge_atTop 4] with n hn
    set k : ℕ := cantorDyadicLevel n
    have hk2 : 2 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hn)
    have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt (by omega : 1 ≤ n)
    have hs := constrainedQuantizationError_sub_dyadic_sandwich (by omega : 1 ≤ n)
    have hdiff_pos : 0 <
        constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16 :=
      sub_pos.mpr (constrainedQuantizationError_gt_three_sixteenths (by omega))
    have hhi_pow : 2 / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ) + 1) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_one]
      ring
    have hlog_hi : Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) ≤
        (-(k : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_le_log hdiff_pos hs.2
      rwa [hhi_pow, Real.log_zpow, Int.cast_add, Int.cast_neg, Int.cast_natCast,
        Int.cast_one] at h1
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hden_ge : ((k : ℝ) - 1) * Real.log 2 ≤ -Real.log
        (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) := by
      linarith
    have hden_pos : 0 < ((k : ℝ) - 1) * Real.log 2 := by nlinarith
    have hnum_le : Real.log (n : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity)
        (by exact_mod_cast hk_bounds.2.le : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1))
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    calc (2 * Real.log (n : ℝ)) / -Real.log
          (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16)
        ≤ (2 * (((k : ℝ) + 1) * Real.log 2)) / (((k : ℝ) - 1) * Real.log 2) := by
            refine div_le_div₀ (by positivity) (by linarith) hden_pos hden_ge
      _ = 2 * ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
            field_simp [hlog2.ne']

end ConstrainedQuantizationDimension

/-! ### Constrained Quantization Coefficient Asymptotics (Theorem 3.7) -/

section ConstrainedQuantizationCoefficient

/-- Quadratic-rate divergence $\lim_{n \to \infty} n^2 (V_n(P) - 3/16) = +\infty$ (the limit
computed in the proof of Theorem 3.7, corresponding to $\kappa = 1$). -/
theorem tendsto_sq_mul_constrainedQuantizationError_sub_atTop :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ 2 *
          (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16))
      atTop atTop := by
  have hlower : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ cantorDyadicLevel n) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact hpow.comp tendsto_cantorDyadicLevel_atTop
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_ge_atTop 1] with n hn
  set k : ℕ := cantorDyadicLevel n
  have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt hn
  have hs := constrainedQuantizationError_sub_dyadic_sandwich hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn_ge : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hk_bounds.1
  have hnsq : ((2 : ℝ) ^ k) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ h2pos.le hn_ge 2
  have hdiff_nonneg : 0 ≤
      constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16 :=
    (sub_pos.mpr (constrainedQuantizationError_gt_three_sixteenths hn)).le
  calc (1 / 4 : ℝ) * (2 : ℝ) ^ k
      = ((2 : ℝ) ^ k) ^ 2 * (1 / (2 * (2 : ℝ) ^ (k + 1))) := by
          rw [pow_succ (2 : ℝ) k]; field_simp [h2pos.ne']; ring
    _ ≤ (n : ℝ) ^ 2 *
          (constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n - 3 / 16) :=
          mul_le_mul hnsq hs.1 (by positivity) (sq_nonneg _)

private lemma cantorOffsetTerm_sub_three_sixteenths_eq {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    cantorOffsetTerm n I - 3 / 16 =
      1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) ^ 2) +
        ((∑ ω ∈ refinementWords n I,
            (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16) := by
  have hI_sub : I ⊆ cantorWordsOfLen (cantorDyadicLevel n) :=
    (mem_cantorDyadicRefinements_iff.mp hI).1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hsplit : cantorOffsetTerm n I =
      (∑ ω ∈ refinementWords n I,
        (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) +
      (∑ ω ∈ refinementWords n I,
        (1 / (2 : ℝ) ^ ω.length) * (cantorWordMean ω / (n : ℝ))) +
      (∑ ω ∈ refinementWords n I,
        (1 / (2 : ℝ) ^ ω.length) * (1 / (2 * (n : ℝ) ^ 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sum_refinementWords_split hI_sub,
      cantorOffsetTerm_def]
    congr 1
    · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp hσ).1,
        cantorPlanarSqDist_cantorConstraintInv_self]
      field_simp [hn0]; ring
    · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      simp only [List.length_append, List.length_singleton,
        mem_cantorWordsOfLen_iff.mp (hI_sub hσ), cantorPlanarSqDist_cantorConstraintInv_self]
      field_simp [hn0]; ring
  have hsum_one : (∑ ω ∈ refinementWords n I, (1 / (2 : ℝ) ^ ω.length)) = 1 := by
    have h1 := integral_eq_sum_refinementWords hI_sub (integrable_const (1 : ℝ))
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
      cantorProbMeasure_cantorBasicInterval, measure_univ, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, mul_one] at h1
    simpa only [one_div] using h1.symm
  have hsum_mean : (∑ ω ∈ refinementWords n I,
      (1 / (2 : ℝ) ^ ω.length) * (cantorWordMean ω / (n : ℝ))) = 1 / (2 * (n : ℝ)) := by
    have h1 := integral_eq_sum_refinementWords hI_sub
      (integrable_cantorProbMeasure_of_continuous continuous_id)
    simp only [id_eq] at h1
    rw [integral_id_cantorProbMeasure] at h1
    have hterm : ∀ ω ∈ refinementWords n I,
        (1 / (2 : ℝ) ^ ω.length) * (cantorWordMean ω / (n : ℝ)) =
          (1 / (n : ℝ)) * ∫ x in cantorBasicInterval ω, x ∂cantorProbMeasure := by
      intro ω _
      rw [cantorWordMean_def, cantorCondMean_def, cantorProbMeasureReal_cantorBasicInterval,
        inv_inv]
      have h2pow : (0 : ℝ) < (2 : ℝ) ^ ω.length := by positivity
      field_simp [hn0, h2pow.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← h1]
    field_simp [hn0]
  rw [hsplit, ← Finset.sum_mul, hsum_one, one_mul, hsum_mean]
  ring

private lemma abs_sum_wordMean_sq_sub_three_sixteenths_le {n : ℕ}
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    |(∑ ω ∈ refinementWords n I,
        (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16| ≤
      1 / (3 : ℝ) ^ cantorDyadicLevel n := by
  have hI_sub : I ⊆ cantorWordsOfLen (cantorDyadicLevel n) :=
    (mem_cantorDyadicRefinements_iff.mp hI).1
  have h316 : (3 / 16 : ℝ) =
      ∑ ω ∈ refinementWords n I, ∫ x in cantorBasicInterval ω, x ^ 2 / 2 ∂cantorProbMeasure := by
    have hint := integral_eq_sum_refinementWords hI_sub
      (integrable_cantorProbMeasure_of_continuous ((continuous_pow 2).div_const 2))
    have hsq := integral_sub_sq_cantorProbMeasure 0
    simp only [sub_zero] at hsq
    rw [integral_div, hsq, cantorVariance_eq] at hint
    linarith
  have hword_eq : ∀ ω ∈ refinementWords n I,
      (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2) =
        ∫ _ in cantorBasicInterval ω, (cantorWordMean ω) ^ 2 / 2 ∂cantorProbMeasure := by
    intro ω _
    rw [setIntegral_const, cantorProbMeasureReal_cantorBasicInterval, smul_eq_mul, one_div]
  rw [Finset.sum_congr rfl hword_eq, h316, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ ω ∈ refinementWords n I,
      |(∫ _ in cantorBasicInterval ω, (cantorWordMean ω) ^ 2 / 2 ∂cantorProbMeasure) -
        (∫ x in cantorBasicInterval ω, x ^ 2 / 2 ∂cantorProbMeasure)| ≤
      (1 / (2 : ℝ) ^ ω.length) * (1 / (3 : ℝ) ^ cantorDyadicLevel n) := by
    intro ω hω
    have hdiff_int :
        (∫ _ in cantorBasicInterval ω, (cantorWordMean ω) ^ 2 / 2 ∂cantorProbMeasure) -
          (∫ x in cantorBasicInterval ω, x ^ 2 / 2 ∂cantorProbMeasure) =
        ∫ x in cantorBasicInterval ω, ((cantorWordMean ω) ^ 2 / 2 - x ^ 2 / 2) ∂cantorProbMeasure :=
      (integral_sub (integrable_const _).integrableOn
        (integrable_cantorProbMeasure_of_continuous
          ((continuous_pow 2).div_const 2)).integrableOn).symm
    rw [hdiff_int]
    have hbound : ∀ x ∈ cantorBasicInterval ω,
        ‖(cantorWordMean ω) ^ 2 / 2 - x ^ 2 / 2‖ ≤ 1 / (3 : ℝ) ^ cantorDyadicLevel n := by
      intro x hx
      rw [Real.norm_eq_abs]
      have hlen_ge : cantorDyadicLevel n ≤ ω.length := by
        rw [mem_refinementWords_iff] at hω
        rcases hω with h₀ | ⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩
        · exact (mem_cantorWordsOfLen_iff.mp (Finset.mem_sdiff.mp h₀).1).ge
        · simp [mem_cantorWordsOfLen_iff.mp (hI_sub ‹_›)]
        · simp [mem_cantorWordsOfLen_iff.mp (hI_sub ‹_›)]
      have hdist_le : |x - cantorWordMean ω| ≤ ((3 : ℝ) ^ ω.length)⁻¹ :=
        abs_sub_le_inv_three_pow_of_mem_cantorCylinder
          (cantorBasicInterval_eq_cantorCylinder ω ▸ hx)
          (cantorBasicInterval_eq_cantorCylinder ω ▸ cantorWordMean_mem_cantorBasicInterval ω)
      have hx_icc := cantorCylinder_subset_Icc _ (cantorBasicInterval_eq_cantorCylinder ω ▸ hx)
      have hm_icc := cantorWordMean_mem_Icc ω
      have hsum_le : |cantorWordMean ω + x| ≤ 2 := by
        rw [abs_le]; exact ⟨by linarith [hx_icc.1, hm_icc.1], by linarith [hx_icc.2, hm_icc.2]⟩
      have h3pow : ((3 : ℝ) ^ ω.length)⁻¹ ≤ 1 / (3 : ℝ) ^ cantorDyadicLevel n := by
        rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlen_ge)
      have hfac : |(cantorWordMean ω) ^ 2 / 2 - x ^ 2 / 2| =
          (1 / 2 : ℝ) * (|cantorWordMean ω + x| * |x - cantorWordMean ω|) := by
        have hid : (cantorWordMean ω) ^ 2 / 2 - x ^ 2 / 2 =
            -(1 / 2 : ℝ) * ((cantorWordMean ω + x) * (x - cantorWordMean ω)) := by ring
        rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [hfac]
      nlinarith [abs_nonneg (cantorWordMean ω + x), abs_nonneg (x - cantorWordMean ω)]
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := cantorProbMeasure)
      (s := cantorBasicInterval ω) (measure_lt_top _ _) hbound
    rw [Real.norm_eq_abs, cantorProbMeasureReal_cantorBasicInterval, one_div] at hnorm
    exact hnorm.trans_eq (by ring)
  have hsum_one : (∑ ω ∈ refinementWords n I, (1 / (2 : ℝ) ^ ω.length)) = 1 := by
    have h1 := integral_eq_sum_refinementWords hI_sub (integrable_const (1 : ℝ))
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
      cantorProbMeasure_cantorBasicInterval, measure_univ, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, mul_one] at h1
    simpa only [one_div] using h1.symm
  calc ∑ ω ∈ refinementWords n I,
        |(∫ _ in cantorBasicInterval ω, (cantorWordMean ω) ^ 2 / 2 ∂cantorProbMeasure) -
          (∫ x in cantorBasicInterval ω, x ^ 2 / 2 ∂cantorProbMeasure)|
      ≤ ∑ ω ∈ refinementWords n I,
          (1 / (2 : ℝ) ^ ω.length) * (1 / (3 : ℝ) ^ cantorDyadicLevel n) :=
          Finset.sum_le_sum hterm_le
    _ = 1 / (3 : ℝ) ^ cantorDyadicLevel n := by rw [← Finset.sum_mul, hsum_one, one_mul]

/-- Under Definition 1.1 (`\eqref{eq00100}`) with $\kappa = D(P) = 2$, the $2$-dimensional
constrained quantization coefficient sequence $n^{2/2}(V_n(P) - 3/16) = n(V_n(P) - 3/16)$ converges
to the finite limit $1/2$. -/
theorem tendsto_constrainedQuantizationCoeffSeq_two :
    Tendsto
      (constrainedQuantizationCoeffSeq planarCantorMeasure cantorConstraintSeg (3 / 16) 2)
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun k : ℕ ↦ 3 * ((2 / 3 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul 3
  have hcomp := hgeom.comp tendsto_cantorDyadicLevel_atTop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcomp (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq
    (s := cantorWordsOfLen (cantorDyadicLevel n)) (n := n - 2 ^ cantorDyadicLevel n) (by
      rw [card_cantorWordsOfLen]
      have hb := two_pow_cantorDyadicLevel_le_and_lt hn1
      rw [pow_succ'] at hb; omega)
  have hI : I ∈ cantorDyadicRefinements n :=
    mem_cantorDyadicRefinements_iff.mpr ⟨hI_sub, hI_card⟩
  rw [constrainedQuantizationCoeffSeq_apply, div_self two_ne_zero, Real.rpow_one,
    constrainedQuantizationError_eq_cantorDyadicFormula_add hn1 hI, add_sub_assoc,
    cantorOffsetTerm_sub_three_sixteenths_eq hn1 hI]
  set k : ℕ := cantorDyadicLevel n
  have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt hn1
  have hn_lt : (n : ℝ) < 2 * (2 : ℝ) ^ k := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk_bounds.2
    rw [pow_succ'] at h1; exact h1
  have hdiff_eq : (n : ℝ) * (cantorDyadicFormula n + (1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) ^ 2) +
      ((∑ ω ∈ refinementWords n I,
          (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16))) - 1 / 2 =
      1 / (2 * (n : ℝ)) + (n : ℝ) * cantorDyadicFormula n +
        (n : ℝ) * ((∑ ω ∈ refinementWords n I,
          (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16) := by
    field_simp [hn0.ne']; ring
  rw [Real.dist_eq, hdiff_eq]
  have hf_nonneg : 0 ≤ cantorDyadicFormula n := by
    rw [← unconstrainedQuantizationError_eq_cantorDyadicFormula hn1]
    exact unconstrainedQuantizationError_nonneg _ _
  have hf_le : cantorDyadicFormula n ≤ 1 / (8 * (9 : ℝ) ^ k) := by
    rw [cantorDyadicFormula_def, cantorVariance_eq]
    have hle_n :
        (2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := by
      have h2n : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hk_bounds.1
      rw [pow_succ]; linarith
    have h18_eq : (18 : ℝ) ^ k = (2 : ℝ) ^ k * (9 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (1 / (18 : ℝ) ^ k) * (1 / 8) *
            ((2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k))
        ≤ (1 / (18 : ℝ) ^ k) * (1 / 8) * (2 : ℝ) ^ k := by gcongr
      _ = 1 / (8 * (9 : ℝ) ^ k) := by rw [h18_eq]; field_simp [h2pos.ne']
  have h9_ge_3 : (3 : ℝ) ^ k ≤ (9 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hterm2 : |(n : ℝ) * cantorDyadicFormula n| ≤ (2 : ℝ) ^ k / (3 : ℝ) ^ k := by
    rw [abs_of_nonneg (mul_nonneg hn0.le hf_nonneg)]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h89 : 1 / (8 * (9 : ℝ) ^ k) ≤ 1 / (2 * (3 : ℝ) ^ k) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (n : ℝ) * cantorDyadicFormula n
        ≤ (2 * (2 : ℝ) ^ k) * (1 / (2 * (3 : ℝ) ^ k)) :=
          mul_le_mul hn_lt.le (hf_le.trans h89) hf_nonneg (by positivity)
      _ = (2 : ℝ) ^ k / (3 : ℝ) ^ k := by field_simp [h3pos.ne']
  have hterm3 : |(n : ℝ) * ((∑ ω ∈ refinementWords n I,
      (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16)| ≤
      2 * ((2 : ℝ) ^ k / (3 : ℝ) ^ k) := by
    rw [abs_mul, abs_of_pos hn0]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc (n : ℝ) * |(∑ ω ∈ refinementWords n I,
          (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16|
        ≤ (2 * (2 : ℝ) ^ k) * (1 / (3 : ℝ) ^ k) :=
          mul_le_mul hn_lt.le (abs_sum_wordMean_sq_sub_three_sixteenths_le hI) (abs_nonneg _)
            (by positivity)
      _ = 2 * ((2 : ℝ) ^ k / (3 : ℝ) ^ k) := by ring
  have hgeom_bound : 3 * ((2 : ℝ) ^ k / (3 : ℝ) ^ k) < ε / 2 := by
    have hk1 := hN₁ n hnN₁
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
      div_pow] at hk1
    exact hk1
  have hterm1 : |1 / (2 * (n : ℝ))| < ε / 2 := by
    rw [abs_of_pos (by positivity)]
    have hn_gt : 1 / ε < (n : ℝ) := hN₂.trans_le (by exact_mod_cast hnN₂)
    have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htri1 := abs_add_le (1 / (2 * (n : ℝ)) + (n : ℝ) * cantorDyadicFormula n)
    ((n : ℝ) * ((∑ ω ∈ refinementWords n I,
      (1 / (2 : ℝ) ^ ω.length) * ((cantorWordMean ω) ^ 2 / 2)) - 3 / 16))
  have htri2 := abs_add_le (1 / (2 * (n : ℝ))) ((n : ℝ) * cantorDyadicFormula n)
  linarith

/-- Repaired Theorem 3.7 under Definition 1.1 (`\eqref{eq00100}`): the $2$-dimensional constrained
quantization coefficient of the Cantor distribution exists and equals $1/2$. -/
theorem hasConstrainedQuantizationCoeff_two :
    HasConstrainedQuantizationCoeff planarCantorMeasure cantorConstraintSeg (3 / 16) 2 (1 / 2) :=
  ⟨by norm_num, hasConstrainedQuantizationLimit_planarCantorMeasure,
    tendsto_constrainedQuantizationCoeffSeq_two⟩

/-- Counterexample to literal $+\infty$-divergence for $\kappa = D(P) = 2$: the $2$-dimensional
constrained quantization coefficient sequence converges to $1/2$ and therefore does not diverge to
$+\infty$. -/
theorem not_tendsto_constrainedQuantizationCoeffSeq_two_atTop :
    ¬ Tendsto
        (constrainedQuantizationCoeffSeq planarCantorMeasure cantorConstraintSeg (3 / 16) 2)
        atTop atTop := by
  intro htop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp tendsto_constrainedQuantizationCoeffSeq_two 1
    zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htop 2)
  have hd := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hge := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hd
  linarith

end ConstrainedQuantizationCoefficient

end Papers.arxiv_2401_01958
