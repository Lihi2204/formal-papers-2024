module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadhir Ben Rached, Håkon Hoel, and Johannes Vincent Meo, "A Fast and Accurate Numerical Method for
the Left Tail of Sums of Independent Random Variables", arXiv:2405.01465 (v1),
https://arxiv.org/abs/2405.01465. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Papers.arxiv_2405_01465.DiscreteConvolution
public import Papers.arxiv_2405_01465.QuadratureConvergence
import Mathlib.Data.Nat.Log

/-!
# Floating-Point Rounding Error Analysis for Direct Discrete Linear Convolution

This module formalizes the floating-point rounding error analysis for direct discrete linear
convolution from Section 3.1 (lines 449–562) of Ben Rached, Hoel, and Meo (arXiv:2405.01465v1),
building on `FloatingPoint.IsFloatRound` from
`PaperLib.NumericalAnalysis.FloatingPoint.Basic` and the discrete convolution and composite
closed Newton--Cotes convergence results in `DiscreteConvolution` and `QuadratureConvergence`.

## Main declarations

- `isFloatRound_iff_abs_sub_le`, `isFloatRound_mono`: Relative-error characterization and
  monotonicity of `FloatingPoint.IsFloatRound`.
- `IsFloatMul2`, `isFloatMul2_error_le`, `IsFloatMul3`, `one_add_cubed_mul_sq_sub_one`,
  `isFloatMul3_error_le`: Two- and three-factor floating-point multiplication bounds
  (Equation (10), Keich 2005 Lemma 3).
- `IsFloatSum`, `isFloatSum_error_le`, `isFloatSum_keich_error_le`: Left-to-right floating-point
  summation of non-negative terms and error bounds (Equation (11), Keich 2005 Lemma 2).
- `IsFloatDiscreteConv`, `isFloatDiscreteConv_error_le`, `IsFloatBinaryDoublingConv`,
  `directConv_pow2_rounding_error`, `IsFloatFastDiscreteConvPow`,
  `directConv_iterated_rounding_error`: Direct discrete convolution, binary-doubling induction
  (Equation (12)), and general $n$-fold rounding bounds.
- `IsFloatApproxFailureProb`, `roundingErrorDirectConv`, `errorWithRounding_explicit`,
  `errorWithRounding`: Lemma 2 and Theorem 2 combining composite closed Newton--Cotes
  discretization error (Theorem 1) and direct-convolution rounding error (Lemma 2).
- `isFloatMul2_exact`, `isFloatMul3_exact`, `isFloatSum_exact`, `isFloatDiscreteConv_exact`,
  `isFloatBinaryDoublingConv_exact`, `isFloatFastDiscreteConvPow_exact`,
  `isFloatApproxFailureProb_exact`, `exists_roundingErrorDirectConv_witness`,
  `exists_errorWithRounding_witness`: Exact-arithmetic satisfaction and non-vacuity witnesses.
- `erratum_float_round_def`, `erratum_mul3_bound_omitted_factor`: Machine-checked counterexamples
  for items 1--2 (line 451 and Equation (10), line 475) in `Papers/arxiv_2405_01465/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_01465

open scoped BigOperators

/-! ### 1. Floating-Point Relative Error Model and Keich's Product & Sum Bounds -/

/-- Characterization of `FloatingPoint.IsFloatRound u x x_hat` via the relative error inequality
$|\hat{x} - x| \le u |x|$ whenever $u \ge 0$ (Section 3.1, lines 450–472). -/
theorem isFloatRound_iff_abs_sub_le {u x x_hat : ℝ} (hu : 0 ≤ u) :
    FloatingPoint.IsFloatRound u x x_hat ↔ |x_hat - x| ≤ u * |x| := by
  refine ⟨fun h ↦ h.abs_sub_le, fun h ↦ ?_⟩
  rw [FloatingPoint.isFloatRound_iff]
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero, mul_zero, abs_nonpos_iff, sub_zero] at h
    subst h
    exact ⟨0, by simpa using hu, by ring⟩
  · refine ⟨(x_hat - x) / x, ?_, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
      exact h
    · field_simp [hx]
      ring

/-- Monotonicity of `FloatingPoint.IsFloatRound u x x_hat` in the error bound $u$. -/
theorem isFloatRound_mono {u v x x_hat : ℝ} (huv : u ≤ v)
    (h : FloatingPoint.IsFloatRound u x x_hat) :
    FloatingPoint.IsFloatRound v x x_hat := by
  rcases (FloatingPoint.isFloatRound_iff u x x_hat).mp h with ⟨δ, hδ, rfl⟩
  exact (FloatingPoint.isFloatRound_iff v x _).mpr ⟨δ, hδ.trans huv, rfl⟩

/-- Floating-point evaluation $\mathrm{fl}[\tilde{a} \tilde{b}]$ of a two-factor product
(line 531). -/
def IsFloatMul2 (ε a_hat b_hat res : ℝ) : Prop :=
  FloatingPoint.IsFloatRound ε (a_hat * b_hat) res

/-- Definitional expansion of `IsFloatMul2`. -/
theorem isFloatMul2_def (ε a_hat b_hat res : ℝ) :
    IsFloatMul2 ε a_hat b_hat res = FloatingPoint.IsFloatRound ε (a_hat * b_hat) res := by
  unfold IsFloatMul2; rfl

/-- Characterization of `IsFloatMul2`. -/
@[simp, grind =]
theorem isFloatMul2_iff (ε a_hat b_hat res : ℝ) :
    IsFloatMul2 ε a_hat b_hat res ↔ FloatingPoint.IsFloatRound ε (a_hat * b_hat) res := by
  unfold IsFloatMul2; exact Iff.rfl

/-- Rounding error propagation for a two-factor product $\mathrm{fl}[\tilde{a} \tilde{b}]$
(line 531). -/
theorem isFloatMul2_error_le {ε u_a u_b a a_hat b b_hat res : ℝ}
    (hε : 0 ≤ ε) (hua : 0 ≤ u_a) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_err : FloatingPoint.IsFloatRound u_a a a_hat)
    (hb_err : FloatingPoint.IsFloatRound u_b b b_hat)
    (hmul : IsFloatMul2 ε a_hat b_hat res) :
    FloatingPoint.IsFloatRound ((1 + ε) * (1 + u_a) * (1 + u_b) - 1) (a * b) res := by
  obtain ⟨δ_b, hδ_b, _⟩ := (FloatingPoint.isFloatRound_iff u_b b b_hat).mp hb_err
  have hub : 0 ≤ u_b := (abs_nonneg δ_b).trans hδ_b
  have ha_abs : |a_hat| ≤ (1 + u_a) * a := by simpa [abs_of_nonneg ha] using ha_err.abs_le
  have hb_abs : |b_hat| ≤ (1 + u_b) * b := by simpa [abs_of_nonneg hb] using hb_err.abs_le
  have ha' : |a_hat - a| ≤ u_a * a := by simpa [abs_of_nonneg ha] using ha_err.abs_sub_le
  have hb' : |b_hat - b| ≤ u_b * b := by simpa [abs_of_nonneg hb] using hb_err.abs_sub_le
  have hmul' : |res - a_hat * b_hat| ≤ ε * (|a_hat| * |b_hat|) := by
    simpa [abs_mul] using ((isFloatMul2_iff ε a_hat b_hat res).mp hmul).abs_sub_le
  have ht1 : |res - a_hat * b_hat| ≤ ε * (1 + u_a) * (1 + u_b) * (a * b) := by
    calc |res - a_hat * b_hat| ≤ ε * (|a_hat| * |b_hat|) := hmul'
      _ ≤ ε * (((1 + u_a) * a) * ((1 + u_b) * b)) := by gcongr
      _ = ε * (1 + u_a) * (1 + u_b) * (a * b) := by ring
  have ht2 : |(a_hat - a) * b_hat| ≤ u_a * (1 + u_b) * (a * b) := by
    rw [abs_mul]; calc |a_hat - a| * |b_hat| ≤ (u_a * a) * ((1 + u_b) * b) := by gcongr
      _ = u_a * (1 + u_b) * (a * b) := by ring
  have ht3 : |a * (b_hat - b)| ≤ u_b * (a * b) := by
    rw [abs_mul, abs_of_nonneg ha]; nlinarith
  have hcoeff_nonneg : 0 ≤ (1 + ε) * (1 + u_a) * (1 + u_b) - 1 := by
    nlinarith [mul_nonneg hε hua, mul_nonneg hε hub, mul_nonneg hua hub]
  rw [isFloatRound_iff_abs_sub_le hcoeff_nonneg, abs_of_nonneg (mul_nonneg ha hb),
    show res - a * b = (res - a_hat * b_hat) + (a_hat - a) * b_hat + a * (b_hat - b) by ring]
  calc |(res - a_hat * b_hat) + (a_hat - a) * b_hat + a * (b_hat - b)|
      ≤ |(res - a_hat * b_hat) + (a_hat - a) * b_hat| + |a * (b_hat - b)| := abs_add_le _ _
    _ ≤ |res - a_hat * b_hat| + |(a_hat - a) * b_hat| + |a * (b_hat - b)| := by
          gcongr; exact abs_add_le _ _
    _ ≤ _ := add_le_add (add_le_add ht1 ht2) ht3
    _ = ((1 + ε) * (1 + u_a) * (1 + u_b) - 1) * (a * b) := by ring

/-- Floating-point evaluation $\mathrm{fl}[\mathrm{fl}[h] \tilde{a} \tilde{b}]$ of a three-factor
product via two rounded multiplications (Equation (10), line 475). -/
def IsFloatMul3 (ε h_hat a_hat b_hat res : ℝ) : Prop :=
  ∃ p₁ : ℝ, IsFloatMul2 ε h_hat a_hat p₁ ∧ IsFloatMul2 ε p₁ b_hat res

/-- Definitional expansion of `IsFloatMul3`. -/
theorem isFloatMul3_def (ε h_hat a_hat b_hat res : ℝ) :
    IsFloatMul3 ε h_hat a_hat b_hat res =
      (∃ p₁ : ℝ, IsFloatMul2 ε h_hat a_hat p₁ ∧ IsFloatMul2 ε p₁ b_hat res) := by
  unfold IsFloatMul3; rfl

/-- Characterization of `IsFloatMul3`. -/
@[simp, grind =]
theorem isFloatMul3_iff (ε h_hat a_hat b_hat res : ℝ) :
    IsFloatMul3 ε h_hat a_hat b_hat res ↔
      ∃ p₁ : ℝ, IsFloatMul2 ε h_hat a_hat p₁ ∧ IsFloatMul2 ε p₁ b_hat res := by
  unfold IsFloatMul3; exact Iff.rfl

/-- Polynomial expansion of $(1 + \varepsilon)^3 (1 + c_a \varepsilon)^2 - 1$ showing the leading
linear and higher-order $\varepsilon$ terms in Equation (10) (`\eqref{eq:multiplicationError}`). -/
theorem one_add_cubed_mul_sq_sub_one (c_a ε : ℝ) :
    (1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1 =
      ε * (3 + 2 * c_a + (3 + 6 * c_a + c_a ^ 2) * ε +
        (1 + 6 * c_a + 3 * c_a ^ 2) * ε ^ 2 +
        (2 * c_a + 3 * c_a ^ 2) * ε ^ 3 + c_a ^ 2 * ε ^ 4) := by
  ring

/-- Rounding error propagation for the three-factor product $\mathrm{fl}[\mathrm{fl}[h] \tilde{a}
\tilde{b}]$ (Equation (10), Keich 2005 Lemma 3, lines 473–476). -/
theorem isFloatMul3_error_le {ε c_a h h_hat a a_hat b b_hat res : ℝ}
    (hε : 0 ≤ ε) (hca : 0 ≤ c_a) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh_err : FloatingPoint.IsFloatRound ε h h_hat)
    (ha_err : FloatingPoint.IsFloatRound (c_a * ε) a a_hat)
    (hb_err : FloatingPoint.IsFloatRound (c_a * ε) b b_hat)
    (hmul : IsFloatMul3 ε h_hat a_hat b_hat res) :
    FloatingPoint.IsFloatRound ((1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1) (h * a * b) res := by
  rw [isFloatMul3_iff] at hmul
  rcases hmul with ⟨p₁, hp₁, hres⟩
  have hcaε : 0 ≤ c_a * ε := mul_nonneg hca hε
  have hp₁_err := isFloatMul2_error_le hε hε hh ha hh_err ha_err hp₁
  have h1_nonneg : 0 ≤ (1 + ε) * (1 + ε) * (1 + c_a * ε) - 1 := by
    nlinarith [mul_nonneg hε hε, mul_nonneg hε hcaε]
  have hres_err := isFloatMul2_error_le hε h1_nonneg
    (mul_nonneg hh ha) hb hp₁_err hb_err hres
  refine isFloatRound_mono ?_ hres_err
  have hident : (1 + ε) * (1 + ((1 + ε) * (1 + ε) * (1 + c_a * ε) - 1)) * (1 + c_a * ε) - 1 =
      (1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1 := by ring
  exact le_of_eq hident

/-- Left-to-right floating-point summation $\mathrm{fl}[\sum_{j=0}^k \tilde{t}_j]$
(Equation (11), lines 477–482). -/
def IsFloatSum (ε : ℝ) (t_hat : ℕ → ℝ) : ℕ → ℝ → Prop
  | 0, s => s = t_hat 0
  | k + 1, s =>
      ∃ s_prev : ℝ, IsFloatSum ε t_hat k s_prev ∧
        FloatingPoint.IsFloatRound ε (s_prev + t_hat (k + 1)) s

/-- Definitional expansion of `IsFloatSum`. -/
theorem isFloatSum_def (ε : ℝ) (t_hat : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    IsFloatSum ε t_hat k s =
      match k with
      | 0 => s = t_hat 0
      | k + 1 =>
          ∃ s_prev : ℝ, IsFloatSum ε t_hat k s_prev ∧
            FloatingPoint.IsFloatRound ε (s_prev + t_hat (k + 1)) s := by
  cases k <;> rw [IsFloatSum]

/-- Base case $k = 0$ of `IsFloatSum`. -/
@[simp, grind =]
theorem isFloatSum_zero (ε : ℝ) (t_hat : ℕ → ℝ) (s : ℝ) :
    IsFloatSum ε t_hat 0 s ↔ s = t_hat 0 := by
  rw [IsFloatSum]

/-- Inductive step $k + 1$ of `IsFloatSum`. -/
@[simp, grind =]
theorem isFloatSum_succ (ε : ℝ) (t_hat : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    IsFloatSum ε t_hat (k + 1) s ↔
      ∃ s_prev : ℝ, IsFloatSum ε t_hat k s_prev ∧
        FloatingPoint.IsFloatRound ε (s_prev + t_hat (k + 1)) s := by
  rw [IsFloatSum]

/-- Left-to-right floating-point summation error propagation for non-negative summands $t_j \ge 0$
(Equation (11), Keich 2005 Lemma 2, lines 477–490). -/
theorem isFloatSum_error_le {ε c_t : ℝ} (hε : 0 ≤ ε) (hct : 0 ≤ c_t)
    {t t_hat : ℕ → ℝ} {k : ℕ} {s : ℝ}
    (ht_nonneg : ∀ j ≤ k, 0 ≤ t j)
    (ht_err : ∀ j ≤ k, FloatingPoint.IsFloatRound (c_t * ε) (t j) (t_hat j))
    (hsum : IsFloatSum ε t_hat k s) :
    FloatingPoint.IsFloatRound ((1 + ε) ^ k * (1 + c_t * ε) - 1)
      (∑ j ∈ Finset.range (k + 1), t j) s := by
  induction k generalizing s with
  | zero =>
    rw [isFloatSum_zero] at hsum
    subst s
    simpa [pow_zero, one_mul, add_sub_cancel_right] using ht_err 0 le_rfl
  | succ k ih =>
    rw [isFloatSum_succ] at hsum
    rcases hsum with ⟨s_prev, hprev, hstep⟩
    set A : ℝ := ∑ j ∈ Finset.range (k + 1), t j
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j hj ↦
      ht_nonneg j (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have htk1 : 0 ≤ t (k + 1) := ht_nonneg (k + 1) le_rfl
    have hih := ih (fun j hj ↦ ht_nonneg j (Nat.le_succ_of_le hj))
      (fun j hj ↦ ht_err j (Nat.le_succ_of_le hj)) hprev
    have hsprev_abs : |s_prev| ≤ (1 + ε) ^ k * (1 + c_t * ε) * A := by
      simpa [abs_of_nonneg hA_nonneg] using hih.abs_le
    have htk1_abs : |t_hat (k + 1)| ≤ (1 + c_t * ε) * t (k + 1) := by
      simpa [abs_of_nonneg htk1] using (ht_err (k + 1) le_rfl).abs_le
    have hpow_ge : (1 : ℝ) ≤ (1 + ε) ^ k := one_le_pow₀ (by linarith)
    have htk1_abs' : |t_hat (k + 1)| ≤ (1 + ε) ^ k * (1 + c_t * ε) * t (k + 1) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + c_t * ε) htk1]
    have hsum_step_abs : |s_prev + t_hat (k + 1)| ≤
        (1 + ε) ^ k * (1 + c_t * ε) * (A + t (k + 1)) := by
      calc |s_prev + t_hat (k + 1)| ≤ |s_prev| + |t_hat (k + 1)| := abs_add_le _ _
        _ ≤ _ := add_le_add hsprev_abs htk1_abs'
        _ = (1 + ε) ^ k * (1 + c_t * ε) * (A + t (k + 1)) := by ring
    have h1 : |s - (s_prev + t_hat (k + 1))| ≤
        ε * ((1 + ε) ^ k * (1 + c_t * ε) * (A + t (k + 1))) :=
      hstep.abs_sub_le.trans (mul_le_mul_of_nonneg_left hsum_step_abs hε)
    have h2 : |s_prev - A| ≤ ((1 + ε) ^ k * (1 + c_t * ε) - 1) * A := by
      simpa [abs_of_nonneg hA_nonneg] using hih.abs_sub_le
    have h3 : |t_hat (k + 1) - t (k + 1)| ≤ c_t * ε * t (k + 1) := by
      simpa [abs_of_nonneg htk1] using (ht_err (k + 1) le_rfl).abs_sub_le
    have h3' : |t_hat (k + 1) - t (k + 1)| ≤ ((1 + ε) ^ k * (1 + c_t * ε) - 1) * t (k + 1) := by
      have hcoeff : c_t * ε ≤ (1 + ε) ^ k * (1 + c_t * ε) - 1 := by
        nlinarith [mul_le_mul_of_nonneg_right hpow_ge (by positivity : 0 ≤ 1 + c_t * ε)]
      exact h3.trans (mul_le_mul_of_nonneg_right hcoeff htk1)
    have hcoeff_succ : 0 ≤ (1 + ε) ^ (k + 1) * (1 + c_t * ε) - 1 := by
      nlinarith [one_le_pow₀ (n := k + 1) (by linarith : (1 : ℝ) ≤ 1 + ε),
        show (1 : ℝ) ≤ 1 + c_t * ε by nlinarith]
    rw [Finset.sum_range_succ, isFloatRound_iff_abs_sub_le hcoeff_succ,
      abs_of_nonneg (add_nonneg hA_nonneg htk1),
      show s - (A + t (k + 1)) =
        (s - (s_prev + t_hat (k + 1))) + (s_prev - A) + (t_hat (k + 1) - t (k + 1)) by ring]
    calc |(s - (s_prev + t_hat (k + 1))) + (s_prev - A) + (t_hat (k + 1) - t (k + 1))|
        ≤ |(s - (s_prev + t_hat (k + 1))) + (s_prev - A)| +
            |t_hat (k + 1) - t (k + 1)| := abs_add_le _ _
      _ ≤ |s - (s_prev + t_hat (k + 1))| + |s_prev - A| +
            |t_hat (k + 1) - t (k + 1)| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := add_le_add (add_le_add h1 h2) h3'
      _ = ((1 + ε) ^ (k + 1) * (1 + c_t * ε) - 1) * (A + t (k + 1)) := by rw [pow_succ]; ring

/-- Quadratic upper bound $(1 + \varepsilon)^k (1 + c_t \varepsilon) \le
1 + (k + c_t) \varepsilon (1 + k \varepsilon)$ valid for all $0 \le \varepsilon$,
$0 \le c_t$, and $(k + c_t) \varepsilon \le 1$. -/
private lemma one_add_pow_mul_le_keich {ε c_t : ℝ} (hε : 0 ≤ ε) (hct : 0 ≤ c_t) :
    ∀ {k : ℕ}, ((k : ℝ) + c_t) * ε ≤ 1 →
      (1 + ε) ^ k * (1 + c_t * ε) ≤ 1 + ((k : ℝ) + c_t) * ε * (1 + (k : ℝ) * ε)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_le : ((k : ℝ) + c_t) * ε ≤ 1 := by
      have : ((k : ℝ) + c_t) * ε ≤ (((k + 1 : ℕ) : ℝ) + c_t) * ε := by
        push_cast; nlinarith
      linarith
    have ih := one_add_pow_mul_le_keich hε hct hk_le
    rw [pow_succ, mul_right_comm]
    have hstep : (1 + ((k : ℝ) + c_t) * ε * (1 + (k : ℝ) * ε)) * (1 + ε) ≤
        1 + (((k + 1 : ℕ) : ℝ) + c_t) * ε * (1 + ((k + 1 : ℕ) : ℝ) * ε) := by
      push_cast
      have hdiff : 1 + ((k : ℝ) + 1 + c_t) * ε * (1 + ((k : ℝ) + 1) * ε) -
          (1 + ((k : ℝ) + c_t) * ε * (1 + (k : ℝ) * ε)) * (1 + ε) =
          ε ^ 2 + (k : ℝ) * ε ^ 2 * (1 - ((k : ℝ) + c_t) * ε) := by ring
      have h1 : 0 ≤ ε ^ 2 := sq_nonneg ε
      have h2 : 0 ≤ (k : ℝ) * ε ^ 2 * (1 - ((k : ℝ) + c_t) * ε) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ε)) (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_right ih (by linarith)).trans hstep

/-- Keich's explicit polynomial form of Equation (11) (`\eqref{eq:sumError}`, line 481):
when $(k + c_t) \varepsilon \le 1$,
$|\mathrm{fl}[\sum_{j=0}^k \tilde{t}_j] - \sum_{j=0}^k t_j| \le
(k + c_t) \varepsilon (1 + k \varepsilon) \sum_{j=0}^k t_j$. -/
theorem isFloatSum_keich_error_le {ε c_t : ℝ} (hε : 0 ≤ ε) (hct : 0 ≤ c_t)
    {t t_hat : ℕ → ℝ} {k : ℕ} {s : ℝ} (hkε : ((k : ℝ) + c_t) * ε ≤ 1)
    (ht_nonneg : ∀ j ≤ k, 0 ≤ t j)
    (ht_err : ∀ j ≤ k, FloatingPoint.IsFloatRound (c_t * ε) (t j) (t_hat j))
    (hsum : IsFloatSum ε t_hat k s) :
    |s - ∑ j ∈ Finset.range (k + 1), t j| ≤
      ((k : ℝ) + c_t) * ε * (1 + (k : ℝ) * ε) * ∑ j ∈ Finset.range (k + 1), t j := by
  have hbase := isFloatSum_error_le hε hct ht_nonneg ht_err hsum
  have hA_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), t j :=
    Finset.sum_nonneg fun j hj ↦ ht_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hbase_abs : |s - ∑ j ∈ Finset.range (k + 1), t j| ≤
      ((1 + ε) ^ k * (1 + c_t * ε) - 1) * ∑ j ∈ Finset.range (k + 1), t j := by
    simpa [abs_of_nonneg hA_nonneg] using hbase.abs_sub_le
  refine hbase_abs.trans (mul_le_mul_of_nonneg_right ?_ hA_nonneg)
  have hpow := one_add_pow_mul_le_keich hε hct hkε
  linarith

/-- Quadratic upper bound $(1 + \varepsilon)^k \le 1 + k \varepsilon (1 + k \varepsilon)$ valid for
all $0 \le \varepsilon$ and $k \varepsilon \le 1$. -/
private lemma one_add_pow_le_one_add_mul_sq {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : (k : ℝ) * ε ≤ 1) : (1 + ε) ^ k ≤ 1 + (k : ℝ) * ε * (1 + (k : ℝ) * ε) := by
  simpa using one_add_pow_mul_le_keich hε le_rfl (by simpa using hk)

/-! ### 2. Floating-Point Direct Linear Convolution and Binary-Doubling Induction -/

/-- Floating-point evaluation of a single step-scaled discrete linear convolution
$(\bar{g}_1 \circledast \bar{g}_2)(x_k) = h \sum_{j=0}^k \bar{g}_1(x_j) \bar{g}_2(x_{k - j})$
for $k \in \{0, \ldots, N\}$ (lines 460–462). -/
def IsFloatDiscreteConv (ε h_hat : ℝ) (g₁_hat g₂_hat res : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∃ t_hat : ℕ → ℝ,
    (∀ j ≤ k, IsFloatMul3 ε h_hat (g₁_hat j) (g₂_hat (k - j)) (t_hat j)) ∧
    IsFloatSum ε t_hat k (res k)

/-- Definitional expansion of `IsFloatDiscreteConv`. -/
theorem isFloatDiscreteConv_def (ε h_hat : ℝ) (g₁_hat g₂_hat res : ℕ → ℝ) (N : ℕ) :
    IsFloatDiscreteConv ε h_hat g₁_hat g₂_hat res N =
      (∀ k ≤ N, ∃ t_hat : ℕ → ℝ,
        (∀ j ≤ k, IsFloatMul3 ε h_hat (g₁_hat j) (g₂_hat (k - j)) (t_hat j)) ∧
        IsFloatSum ε t_hat k (res k)) := by
  unfold IsFloatDiscreteConv; rfl

/-- Characterization of `IsFloatDiscreteConv`. -/
@[simp, grind =]
theorem isFloatDiscreteConv_iff (ε h_hat : ℝ) (g₁_hat g₂_hat res : ℕ → ℝ) (N : ℕ) :
    IsFloatDiscreteConv ε h_hat g₁_hat g₂_hat res N ↔
      ∀ k ≤ N, ∃ t_hat : ℕ → ℝ,
        (∀ j ≤ k, IsFloatMul3 ε h_hat (g₁_hat j) (g₂_hat (k - j)) (t_hat j)) ∧
        IsFloatSum ε t_hat k (res k) := by
  unfold IsFloatDiscreteConv; exact Iff.rfl

/-- Relative error propagation across one step-scaled discrete linear convolution: if
$\tilde{g}_1, \tilde{g}_2$ have relative error at most $c_a \varepsilon$ on $\{0, \ldots, N\}$,
then $\mathrm{fl}[\tilde{g}_1 \circledast \tilde{g}_2]$ has relative error at most
$(1 + \varepsilon)^{N + 3} (1 + c_a \varepsilon)^2 - 1$ on $\{0, \ldots, N\}$. -/
theorem isFloatDiscreteConv_error_le {ε c_a h h_hat : ℝ}
    (hε : 0 ≤ ε) (hca : 0 ≤ c_a) (hh : 0 ≤ h)
    (hh_err : FloatingPoint.IsFloatRound ε h h_hat)
    {g₁ g₁_hat g₂ g₂_hat res : ℕ → ℝ} {N : ℕ}
    (hg₁_nonneg : ∀ j ≤ N, 0 ≤ g₁ j) (hg₂_nonneg : ∀ j ≤ N, 0 ≤ g₂ j)
    (hg₁_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c_a * ε) (g₁ j) (g₁_hat j))
    (hg₂_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c_a * ε) (g₂ j) (g₂_hat j))
    (hconv : IsFloatDiscreteConv ε h_hat g₁_hat g₂_hat res N) :
    ∀ k ≤ N, FloatingPoint.IsFloatRound ((1 + ε) ^ (N + 3) * (1 + c_a * ε) ^ 2 - 1)
      (discreteConv h g₁ g₂ k) (res k) := by
  intro k hk
  rw [isFloatDiscreteConv_iff] at hconv
  rcases hconv k hk with ⟨t_hat, hmul_t, hsum_t⟩
  let t : ℕ → ℝ := fun j ↦ h * g₁ j * g₂ (k - j)
  have ht_nonneg : ∀ j ≤ k, 0 ≤ t j := fun j hj ↦ by
    dsimp [t]
    exact mul_nonneg (mul_nonneg hh (hg₁_nonneg j (le_trans hj hk)))
      (hg₂_nonneg (k - j) (le_trans (Nat.sub_le k j) hk))
  have h1_ge : (1 : ℝ) ≤ (1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + c_a * ε) ^ 2 := one_le_pow₀ (by nlinarith)
    nlinarith
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hsum_err := isFloatSum_error_le le_rfl zero_le_one ht_nonneg (fun j hj ↦ by
      have hm := isFloatMul3_error_le le_rfl hca hh (hg₁_nonneg j (le_trans hj hk))
        (hg₂_nonneg (k - j) (le_trans (Nat.sub_le k j) hk)) hh_err
        (hg₁_err j (le_trans hj hk)) (hg₂_err (k - j) (le_trans (Nat.sub_le k j) hk))
        (hmul_t j hj)
      simpa using hm) hsum_t
    have hsum_eq : (∑ j ∈ Finset.range (k + 1), t j) = discreteConv h g₁ g₂ k := by
      simp [t, discreteConv_apply, Finset.mul_sum, mul_assoc]
    simpa [hsum_eq] using hsum_err
  · let c_t : ℝ := ((1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1) / ε
    have hct_nonneg : 0 ≤ c_t := div_nonneg (sub_nonneg.mpr h1_ge) hε
    have hct_mul : c_t * ε = (1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1 :=
      div_mul_cancel₀ _ hε_pos.ne'
    have hsum_err := isFloatSum_error_le hε hct_nonneg ht_nonneg (fun j hj ↦ by
      rw [hct_mul]
      exact isFloatMul3_error_le hε hca hh (hg₁_nonneg j (le_trans hj hk))
        (hg₂_nonneg (k - j) (le_trans (Nat.sub_le k j) hk)) hh_err
        (hg₁_err j (le_trans hj hk)) (hg₂_err (k - j) (le_trans (Nat.sub_le k j) hk))
        (hmul_t j hj)) hsum_t
    have hsum_eq : (∑ j ∈ Finset.range (k + 1), t j) = discreteConv h g₁ g₂ k := by
      simp [t, discreteConv_apply, Finset.mul_sum, mul_assoc]
    rw [hsum_eq, hct_mul] at hsum_err
    refine isFloatRound_mono ?_ hsum_err
    have hpow_mono : (1 + ε) ^ k ≤ (1 + ε) ^ N := pow_le_pow_right₀ (by linarith) hk
    have hfac_nonneg : 0 ≤ (1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 := by positivity
    calc
      (1 + ε) ^ k * (1 + ((1 + ε) ^ 3 * (1 + c_a * ε) ^ 2 - 1)) - 1
          = (1 + ε) ^ k * ((1 + ε) ^ 3 * (1 + c_a * ε) ^ 2) - 1 := by ring
      _ ≤ (1 + ε) ^ N * ((1 + ε) ^ 3 * (1 + c_a * ε) ^ 2) - 1 := by gcongr
      _ = (1 + ε) ^ (N + 3) * (1 + c_a * ε) ^ 2 - 1 := by rw [pow_add]; ring

/-- Base-case coefficient bound ($l = 1$, lines 497–506): for $0 \le c \le 1$, $N \ge 2^{10}$,
$\varepsilon > 0$, and $16 N \varepsilon < 1 / 10$,
$(1 + \varepsilon)^{N + 3} (1 + c \varepsilon)^2 - 1 \le 2 N \varepsilon$. -/
private lemma directConv_base_coeff_le {c ε : ℝ} {N : ℕ}
    (hε_pos : 0 < ε) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hN : 1024 ≤ N)
    (hsmall : 16 * (N : ℝ) * ε < 1 / 10) :
    (1 + ε) ^ (N + 3) * (1 + c * ε) ^ 2 - 1 ≤ 2 * (N : ℝ) * ε := by
  have hN_real : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNε_pos : 0 < (N : ℝ) * ε := by positivity
  have hNε : (N : ℝ) * ε < 1 / 160 := by linarith
  have hε_lt : ε < 1 / 160000 := by nlinarith
  have hx_le : ((N + 3 : ℕ) : ℝ) * ε ≤ 1 := by push_cast; linarith
  have hpow : (1 + ε) ^ (N + 3) ≤
      1 + ((N + 3 : ℕ) : ℝ) * ε * (1 + ((N + 3 : ℕ) : ℝ) * ε) :=
    one_add_pow_le_one_add_mul_sq hε_pos.le hx_le
  have hpow' : (1 + ε) ^ (N + 3) ≤ 1 + (11 / 10) * (N : ℝ) * ε := by
    push_cast at hpow
    have hN3 : (N : ℝ) + 3 ≤ 2 * (N : ℝ) := by linarith
    have hN3_sq : ((N : ℝ) + 3) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
    have hmul_ε : ((N : ℝ) + 3) ^ 2 * ε ≤ 4 * (N : ℝ) ^ 2 * ε :=
      mul_le_mul_of_nonneg_right hN3_sq hε_pos.le
    have h4N2 : 4 * (N : ℝ) ^ 2 * ε ≤ (1 / 40) * (N : ℝ) := by nlinarith
    have hsq : ((N : ℝ) + 3) ^ 2 * ε ≤ (1 / 40) * (N : ℝ) := by linarith
    have hsq_ε : ((N : ℝ) + 3) ^ 2 * ε ^ 2 ≤ (1 / 40) * (N : ℝ) * ε := by
      have heq1 : ((N : ℝ) + 3) ^ 2 * ε ^ 2 = (((N : ℝ) + 3) ^ 2 * ε) * ε := by ring
      have heq2 : (1 / 40) * (N : ℝ) * ε = ((1 / 40) * (N : ℝ)) * ε := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hsq hε_pos.le
    have hlin : ((N : ℝ) + 3) * ε ≤ (1027 / 1024) * (N : ℝ) * ε := by nlinarith
    have hprod_eq : ((N : ℝ) + 3) * ε * (1 + ((N : ℝ) + 3) * ε) =
        ((N : ℝ) + 3) * ε + ((N : ℝ) + 3) ^ 2 * ε ^ 2 := by ring
    linarith
  have hsq' : (1 + c * ε) ^ 2 ≤ 1 + 3 * ε := by
    have hdiff : 1 + 3 * ε - (1 + c * ε) ^ 2 = ε * (3 - 2 * c - c ^ 2 * ε) := by ring
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hc2ε : c ^ 2 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hc2 hε_pos.le
    have hnonneg : 0 ≤ ε * (3 - 2 * c - c ^ 2 * ε) := mul_nonneg hε_pos.le (by linarith)
    linarith
  have hprod : (1 + (11 / 10) * (N : ℝ) * ε) * (1 + 3 * ε) - 1 ≤ 2 * (N : ℝ) * ε := by
    have hexp : (1 + (11 / 10) * (N : ℝ) * ε) * (1 + 3 * ε) - 1 =
        (11 / 10) * (N : ℝ) * ε + 3 * ε + (33 / 10) * ((N : ℝ) * ε) * ε := by ring
    have h3ε : 3 * ε ≤ (3 / 1024) * (N : ℝ) * ε := by nlinarith
    have hcross : (33 / 10) * ((N : ℝ) * ε) * ε ≤ (1 / 10) * (N : ℝ) * ε := by nlinarith
    linarith
  have hmul_le : (1 + ε) ^ (N + 3) * (1 + c * ε) ^ 2 ≤
      (1 + (11 / 10) * (N : ℝ) * ε) * (1 + 3 * ε) := by
    gcongr
  linarith

/-- Inductive-step coefficient bound ($q \to q + 1$, lines 513–520): for $q \ge 1$,
$N \ge 2^{10}$, $\varepsilon > 0$, and $2^{2q + 2} N \varepsilon < 1 / 10$,
$(1 + \varepsilon)^{N + 3} (1 + (2^{q + 1} - 2) N \varepsilon)^2 - 1 \le
(2^{q + 2} - 2) N \varepsilon$. -/
private lemma directConv_step_coeff_le {ε : ℝ} {N q : ℕ}
    (hε_pos : 0 < ε) (hN : 1024 ≤ N) (hq : 1 ≤ q)
    (hsmall : (2 : ℝ) ^ (2 * q + 2) * (N : ℝ) * ε < 1 / 10) :
    (1 + ε) ^ (N + 3) * (1 + (((2 : ℝ) ^ (q + 1) - 2) * (N : ℝ)) * ε) ^ 2 - 1 ≤
      (((2 : ℝ) ^ (q + 2) - 2) * (N : ℝ)) * ε := by
  have hN_real : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2q1_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
    have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hpow
  have h2q2_eq : (2 : ℝ) ^ (2 * q + 2) = ((2 : ℝ) ^ (q + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have h2q2_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * q + 2) := by
    rw [h2q2_eq]; nlinarith
  have hNε_pos : 0 < (N : ℝ) * ε := by positivity
  have hNε_lt : (N : ℝ) * ε < 1 / 160 := by nlinarith
  have hε_lt : ε < 1 / 160000 := by nlinarith
  set x : ℝ := ((N + 3 : ℕ) : ℝ) * ε
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt : x < 1 / 80 := by dsimp [x]; push_cast; linarith
  have hpow : (1 + ε) ^ (N + 3) ≤ 1 + x + x ^ 2 := by
    have h1 := one_add_pow_le_one_add_mul_sq hε_pos.le (by linarith : x ≤ 1)
    linarith [show x * (1 + x) = x + x ^ 2 by ring]
  set y : ℝ := (((2 : ℝ) ^ (q + 1) - 2) * (N : ℝ)) * ε
  have hy_pos : 0 < y := by dsimp [y]; nlinarith
  have hy_lt_2q1 : y < (2 : ℝ) ^ (q + 1) * ((N : ℝ) * ε) := by
    dsimp [y]; nlinarith
  have hy_lt : y < 1 / 40 := by
    have h1 : (2 : ℝ) ^ (q + 1) * ((N : ℝ) * ε) * 4 ≤
        (2 : ℝ) ^ (2 * q + 2) * (N : ℝ) * ε := by
      rw [h2q2_eq]; nlinarith
    linarith
  have hy_sq_lt : y ^ 2 < (1 / 10) * ((N : ℝ) * ε) := by
    have hy_sq_le : y ^ 2 ≤ ((2 : ℝ) ^ (q + 1) * ((N : ℝ) * ε)) ^ 2 := by nlinarith
    have hrhs : ((2 : ℝ) ^ (q + 1) * ((N : ℝ) * ε)) ^ 2 =
        ((2 : ℝ) ^ (2 * q + 2) * (N : ℝ) * ε) * ((N : ℝ) * ε) := by
      rw [h2q2_eq]; ring
    nlinarith
  have hx_le_Nε : x ≤ (1027 / 1024) * ((N : ℝ) * ε) := by
    dsimp [x]; push_cast; nlinarith
  have hx_sq_le : x ^ 2 ≤ (1 / 70) * ((N : ℝ) * ε) := by nlinarith
  have h1x_le : 1 + x + x ^ 2 ≤ 81 / 80 := by nlinarith
  have h2y_eq : 2 * y = (((2 : ℝ) ^ (q + 2) - 4) * (N : ℝ)) * ε := by
    dsimp [y]; rw [pow_succ]; ring
  calc
    (1 + ε) ^ (N + 3) * (1 + y) ^ 2 - 1
        ≤ (1 + x + x ^ 2) * (1 + y) ^ 2 - 1 := by
          gcongr
    _ = x + x ^ 2 + 2 * y + 2 * y * (x + x ^ 2) + (1 + x + x ^ 2) * y ^ 2 := by ring
    _ ≤ (1027 / 1024) * ((N : ℝ) * ε) + (1 / 70) * ((N : ℝ) * ε) +
          (((2 : ℝ) ^ (q + 2) - 4) * (N : ℝ)) * ε +
          (1 / 20) * ((1027 / 1024 + 1 / 70) * ((N : ℝ) * ε)) +
          (81 / 80) * ((1 / 10) * ((N : ℝ) * ε)) := by
          nlinarith
    _ ≤ (((2 : ℝ) ^ (q + 2) - 2) * (N : ℝ)) * ε := by linarith

/-- Floating-point binary-doubling sequence $\mathrm{fl}[\bar{g}^{\circledast 2^\ell}]$ computed
iteratively via `IsFloatDiscreteConv` (Equation (4) and Equation (12), lines 221–223, 460–462). -/
def IsFloatBinaryDoublingConv (ε h_hat : ℝ) (g_hat : ℕ → ℝ) (N : ℕ) :
    ℕ → (ℕ → ℝ) → Prop
  | 0, u_hat => u_hat = g_hat
  | ℓ + 1, u_hat =>
      ∃ u_prev : ℕ → ℝ, IsFloatBinaryDoublingConv ε h_hat g_hat N ℓ u_prev ∧
        IsFloatDiscreteConv ε h_hat u_prev u_prev u_hat N

/-- Definitional expansion of `IsFloatBinaryDoublingConv`. -/
theorem isFloatBinaryDoublingConv_def (ε h_hat : ℝ) (g_hat : ℕ → ℝ) (N ℓ : ℕ)
    (u_hat : ℕ → ℝ) :
    IsFloatBinaryDoublingConv ε h_hat g_hat N ℓ u_hat =
      match ℓ with
      | 0 => u_hat = g_hat
      | ℓ + 1 =>
          ∃ u_prev : ℕ → ℝ, IsFloatBinaryDoublingConv ε h_hat g_hat N ℓ u_prev ∧
            IsFloatDiscreteConv ε h_hat u_prev u_prev u_hat N := by
  cases ℓ <;> rw [IsFloatBinaryDoublingConv]

/-- Base case $\ell = 0$ of `IsFloatBinaryDoublingConv`. -/
@[simp, grind =]
theorem isFloatBinaryDoublingConv_zero (ε h_hat : ℝ) (g_hat : ℕ → ℝ) (N : ℕ)
    (u_hat : ℕ → ℝ) :
    IsFloatBinaryDoublingConv ε h_hat g_hat N 0 u_hat ↔ u_hat = g_hat := by
  rw [IsFloatBinaryDoublingConv]

/-- Inductive step $\ell + 1$ of `IsFloatBinaryDoublingConv`. -/
@[simp, grind =]
theorem isFloatBinaryDoublingConv_succ (ε h_hat : ℝ) (g_hat : ℕ → ℝ) (N ℓ : ℕ)
    (u_hat : ℕ → ℝ) :
    IsFloatBinaryDoublingConv ε h_hat g_hat N (ℓ + 1) u_hat ↔
      ∃ u_prev : ℕ → ℝ, IsFloatBinaryDoublingConv ε h_hat g_hat N ℓ u_prev ∧
        IsFloatDiscreteConv ε h_hat u_prev u_prev u_hat N := by
  rw [IsFloatBinaryDoublingConv]

/-- Inductive rounding error bound for binary-doubling powers $\bar{f}^{\circledast 2^\ell}$
(Equation (12), lines 493–521): for $\ell \ge 1$ with $0 \le c \le 1$ and
$2^{2\ell + 2} N \varepsilon < 1 / 10$,
$|\mathrm{fl}[\bar{f}^{\circledast 2^\ell}(x_k)] - \bar{f}^{\circledast 2^\ell}(x_k)| \le
\bar{f}^{\circledast 2^\ell}(x_k) (2^{\ell + 1} - 2) N \varepsilon$. -/
theorem directConv_pow2_rounding_error {c ε h h_hat : ℝ} {fBar fBar_hat : ℕ → ℝ} {N : ℕ}
    (hε_pos : 0 < ε) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hN : 1024 ≤ N) (hh : 0 ≤ h)
    (hh_err : FloatingPoint.IsFloatRound ε h h_hat)
    (hf_nonneg : ∀ j ≤ N, 0 ≤ fBar j)
    (hf_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (fBar j) (fBar_hat j))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hsmall : (2 : ℝ) ^ (2 * ℓ + 2) * (N : ℝ) * ε < 1 / 10)
    {u_hat : ℕ → ℝ} (hbd : IsFloatBinaryDoublingConv ε h_hat fBar_hat N ℓ u_hat) :
    ∀ k ≤ N, FloatingPoint.IsFloatRound (((2 : ℝ) ^ (ℓ + 1) - 2) * (N : ℝ) * ε)
      (binaryDoublingConv h fBar ℓ k) (u_hat k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction d generalizing u_hat with
  | zero =>
    rw [isFloatBinaryDoublingConv_succ] at hbd
    rcases hbd with ⟨u₀, hu₀, hconv⟩
    rw [isFloatBinaryDoublingConv_zero] at hu₀
    subst u₀
    have hstep := isFloatDiscreteConv_error_le hε_pos.le hc0 hh hh_err
      hf_nonneg hf_nonneg hf_err hf_err hconv
    have hsmall1 : 16 * (N : ℝ) * ε < 1 / 10 := by
      have h16 : (2 : ℝ) ^ (2 * (1 + 0) + 2) = 16 := by norm_num
      rwa [h16] at hsmall
    intro k hk
    refine isFloatRound_mono ?_ (hstep k hk)
    have hbase := directConv_base_coeff_le hε_pos hc0 hc hN hsmall1
    have h2 : ((2 : ℝ) ^ (1 + 0 + 1) - 2) * (N : ℝ) * ε = 2 * (N : ℝ) * ε := by norm_num
    rw [h2]
    exact hbase
  | succ d ih =>
    set q := 1 + d
    have hq : 1 ≤ q := Nat.le_add_right 1 d
    have hadd : 1 + (d + 1) = q + 1 := by omega
    rw [hadd] at hbd hsmall ⊢
    rw [isFloatBinaryDoublingConv_succ] at hbd
    rcases hbd with ⟨u_prev, hbd_prev, hconv⟩
    have hsmall_prev : (2 : ℝ) ^ (2 * q + 2) * (N : ℝ) * ε < 1 / 10 := by
      have hmono : (2 : ℝ) ^ (2 * q + 2) ≤ (2 : ℝ) ^ (2 * (q + 1) + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
      nlinarith
    have hprev_err := ih (by omega) hsmall_prev hbd_prev
    have hprev_nonneg : ∀ j ≤ N, 0 ≤ binaryDoublingConv h fBar q j := fun j hj ↦ by
      rw [binaryDoublingConv_eq_iteratedDiscreteConv]
      exact iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf_nonneg i (le_trans hi hj)) _
    have hca_nonneg : 0 ≤ ((2 : ℝ) ^ (q + 1) - 2) * (N : ℝ) := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
        have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hp
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hstep := isFloatDiscreteConv_error_le hε_pos.le hca_nonneg hh hh_err
      hprev_nonneg hprev_nonneg hprev_err hprev_err hconv
    intro k hk
    refine isFloatRound_mono ?_ (hstep k hk)
    exact directConv_step_coeff_le hε_pos hN hq hsmall_prev

/-- Floating-point evaluation of `fastDiscreteConvPow` (lines 219–229 and 524–528). -/
def IsFloatFastDiscreteConvPow (ε h_hat : ℝ) (fBar_hat : ℕ → ℝ) (N : ℕ) :
    ℕ → (ℕ → ℝ) → Prop
  | n, u_hat =>
      if _hle : n ≤ 1 then u_hat = fBar_hat
      else
        let m := Nat.log 2 n
        if 2 ^ m = n then IsFloatBinaryDoublingConv ε h_hat fBar_hat N m u_hat
        else
          have : n - 2 ^ m < n := Nat.sub_lt (by omega) (Nat.two_pow_pos m)
          ∃ u_pow2 u_rem : ℕ → ℝ,
            IsFloatBinaryDoublingConv ε h_hat fBar_hat N m u_pow2 ∧
            IsFloatFastDiscreteConvPow ε h_hat fBar_hat N (n - 2 ^ m) u_rem ∧
            IsFloatDiscreteConv ε h_hat u_pow2 u_rem u_hat N
termination_by n _ => n

/-- Definitional unfolding of `IsFloatFastDiscreteConvPow`. -/
theorem isFloatFastDiscreteConvPow_def (ε h_hat : ℝ) (fBar_hat : ℕ → ℝ) (N n : ℕ)
    (u_hat : ℕ → ℝ) :
    IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat =
      if _hle : n ≤ 1 then u_hat = fBar_hat
      else
        let m := Nat.log 2 n
        if 2 ^ m = n then IsFloatBinaryDoublingConv ε h_hat fBar_hat N m u_hat
        else
          ∃ u_pow2 u_rem : ℕ → ℝ,
            IsFloatBinaryDoublingConv ε h_hat fBar_hat N m u_pow2 ∧
            IsFloatFastDiscreteConvPow ε h_hat fBar_hat N (n - 2 ^ m) u_rem ∧
            IsFloatDiscreteConv ε h_hat u_pow2 u_rem u_hat N := by
  rw [IsFloatFastDiscreteConvPow]

/-- General $n$-fold direct convolution rounding bound (lines 524–528): for $n \ge 2$ with
$0 \le c \le 1$ and $\bar{m} = \lceil \log_2 n \rceil = \mathrm{Nat.clog}\;2\;n$, if
$2^{2\bar{m}+2} N \varepsilon < 1/10$, then
$|\mathrm{fl}[\bar{f}^{\circledast n}(x_k)] - \bar{f}^{\circledast n}(x_k)| \le
\bar{f}^{\circledast n}(x_k) (2^{\bar{m}+1} - 2) N \varepsilon$ for all $k \le N$. -/
theorem directConv_iterated_rounding_error {c ε h h_hat : ℝ} {fBar fBar_hat : ℕ → ℝ} {N : ℕ}
    (hε_pos : 0 < ε) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hN : 1024 ≤ N) (hh : 0 ≤ h)
    (hh_err : FloatingPoint.IsFloatRound ε h h_hat)
    (hf_nonneg : ∀ j ≤ N, 0 ≤ fBar j)
    (hf_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (fBar j) (fBar_hat j))
    {n : ℕ} (hn : 2 ≤ n)
    (hsmall : (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10)
    {u_hat : ℕ → ℝ} (hfast : IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat) :
    ∀ k ≤ N, FloatingPoint.IsFloatRound (((2 : ℝ) ^ (Nat.clog 2 n + 1) - 2) * (N : ℝ) * ε)
      (iteratedDiscreteConv h fBar n k) (u_hat k) := by
  induction n using Nat.strongRecOn generalizing u_hat with
  | ind n ih =>
    rw [isFloatFastDiscreteConvPow_def] at hfast
    have hnot_le : ¬ n ≤ 1 := by omega
    simp only [hnot_le, ↓reduceDIte] at hfast
    set m := Nat.log 2 n
    have hm_pos : 1 ≤ m := Nat.log_pos (by omega) hn
    split_ifs at hfast with hpow
    · have hclog_eq : Nat.clog 2 n = m := by
        rw [← hpow, Nat.clog_pow 2 m (by omega)]
      have hbd := directConv_pow2_rounding_error hε_pos hc0 hc hN hh hh_err hf_nonneg hf_err
        hm_pos (by rwa [hclog_eq] at hsmall) hfast
      rw [hclog_eq]
      intro k hk
      rw [← hpow, ← binaryDoublingConv_eq_iteratedDiscreteConv]
      exact hbd k hk
    · rcases hfast with ⟨u_pow2, u_rem, hbd_pow2, hfast_rem, hconv⟩
      have hpow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hclog_eq : Nat.clog 2 n = m + 1 := by
        apply le_antisymm
        · exact (Nat.clog_le_iff_le_pow (by omega)).mpr hn_lt.le
        · by_contra hlt
          have hle_m : Nat.clog 2 n ≤ m := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
          have hle_pow : n ≤ 2 ^ m := (Nat.clog_le_iff_le_pow (by omega)).mp hle_m
          exact absurd (le_antisymm hpow_le hle_pow) hpow
      have hsmall_m : (2 : ℝ) ^ (2 * m + 2) * (N : ℝ) * ε < 1 / 10 := by
        have hmono : (2 : ℝ) ^ (2 * m + 2) ≤ (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
        nlinarith
      have hpow2_err := directConv_pow2_rounding_error hε_pos hc0 hc hN hh hh_err hf_nonneg
        hf_err hm_pos hsmall_m hbd_pow2
      have hn'_pos : 1 ≤ n - 2 ^ m := Nat.sub_pos_of_lt (lt_of_le_of_ne hpow_le hpow)
      have hn'_lt : n - 2 ^ m < n := Nat.sub_lt (by omega) (Nat.two_pow_pos m)
      have hn'_lt_pow : n - 2 ^ m < 2 ^ m := by
        have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
        omega
      set n' := n - 2 ^ m
      have hrem_err : ∀ k ≤ N,
          FloatingPoint.IsFloatRound (((2 : ℝ) ^ (m + 1) - 2) * (N : ℝ) * ε)
            (iteratedDiscreteConv h fBar n' k) (u_rem k) := by
        rcases eq_or_lt_of_le hn'_pos with hn'1 | hn'2
        · rw [isFloatFastDiscreteConvPow_def] at hfast_rem
          have hle1 : n' ≤ 1 := by omega
          simp only [hle1, ↓reduceDIte] at hfast_rem
          subst u_rem
          have hn'1' : n' = 1 := hn'1.symm
          intro k hk
          rw [hn'1', iteratedDiscreteConv_one]
          refine isFloatRound_mono ?_ (hf_err k hk)
          have hN_real : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast hp
          have h1 : c * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hc hε_pos.le
          have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ (m + 1) - 2) * (N : ℝ) := by nlinarith
          have h3 : 1 * ε ≤ (((2 : ℝ) ^ (m + 1) - 2) * (N : ℝ)) * ε :=
            mul_le_mul_of_nonneg_right h2 hε_pos.le
          linarith
        · have hclog_n' : Nat.clog 2 n' ≤ m :=
            (Nat.clog_le_iff_le_pow (by omega)).mpr hn'_lt_pow.le
          have hsmall_n' : (2 : ℝ) ^ (2 * Nat.clog 2 n' + 2) * (N : ℝ) * ε < 1 / 10 := by
            have hmono : (2 : ℝ) ^ (2 * Nat.clog 2 n' + 2) ≤ (2 : ℝ) ^ (2 * m + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
            nlinarith
          have hih := ih n' hn'_lt hn'2 hsmall_n' hfast_rem
          intro k hk
          refine isFloatRound_mono ?_ (hih k hk)
          have hmono : (2 : ℝ) ^ (Nat.clog 2 n' + 1) ≤ (2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
          nlinarith
      have hpow2_nonneg : ∀ j ≤ N, 0 ≤ binaryDoublingConv h fBar m j := fun j hj ↦ by
        rw [binaryDoublingConv_eq_iteratedDiscreteConv]
        exact iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf_nonneg i (le_trans hi hj)) _
      have hrem_nonneg : ∀ j ≤ N, 0 ≤ iteratedDiscreteConv h fBar n' j := fun j hj ↦
        iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf_nonneg i (le_trans hi hj)) _
      have hca_nonneg : 0 ≤ ((2 : ℝ) ^ (m + 1) - 2) * (N : ℝ) := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast hp
        have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      have hstep := isFloatDiscreteConv_error_le hε_pos.le hca_nonneg hh hh_err
        hpow2_nonneg hrem_nonneg hpow2_err hrem_err hconv
      have hdisc_eq : discreteConv h (binaryDoublingConv h fBar m)
          (iteratedDiscreteConv h fBar n') = iteratedDiscreteConv h fBar n := by
        rw [binaryDoublingConv_eq_iteratedDiscreteConv,
          ← iteratedDiscreteConv_add h fBar Nat.one_le_two_pow hn'_pos,
          Nat.add_sub_of_le hpow_le]
      intro k hk
      rw [hclog_eq, ← hdisc_eq]
      refine isFloatRound_mono ?_ (hstep k hk)
      exact directConv_step_coeff_le hε_pos hN hm_pos hsmall_m

/-! ### 3. Lemma 2 and Theorem 2: Direct-Convolution Rounding and Total Error -/

/-- Floating-point evaluation
$\mathrm{fl}[\bar{\alpha}_N] = \mathrm{fl}[\sum_{j=0}^N \mathrm{fl}[w_j]
\mathrm{fl}[\bar{f}^{\circledast n}(x_j)]]$ of the closed Newton--Cotes failure probability
estimator (Equation (5) and Lemma 2, lines 234–236 and 523–545). -/
def IsFloatApproxFailureProb (ε : ℝ) (w_hat u_hat : ℕ → ℝ) (N : ℕ) (res : ℝ) : Prop :=
  ∃ t_hat : ℕ → ℝ,
    (∀ j ≤ N, IsFloatMul2 ε (w_hat j) (u_hat j) (t_hat j)) ∧
    IsFloatSum ε t_hat N res

/-- Definitional expansion of `IsFloatApproxFailureProb`. -/
theorem isFloatApproxFailureProb_def (ε : ℝ) (w_hat u_hat : ℕ → ℝ) (N : ℕ) (res : ℝ) :
    IsFloatApproxFailureProb ε w_hat u_hat N res =
      (∃ t_hat : ℕ → ℝ,
        (∀ j ≤ N, IsFloatMul2 ε (w_hat j) (u_hat j) (t_hat j)) ∧
        IsFloatSum ε t_hat N res) := by
  unfold IsFloatApproxFailureProb; rfl

/-- Characterization of `IsFloatApproxFailureProb`. -/
@[simp, grind =]
theorem isFloatApproxFailureProb_iff (ε : ℝ) (w_hat u_hat : ℕ → ℝ) (N : ℕ) (res : ℝ) :
    IsFloatApproxFailureProb ε w_hat u_hat N res ↔
      ∃ t_hat : ℕ → ℝ,
        (∀ j ≤ N, IsFloatMul2 ε (w_hat j) (u_hat j) (t_hat j)) ∧
        IsFloatSum ε t_hat N res := by
  unfold IsFloatApproxFailureProb; exact Iff.rfl

/-- Final quadrature rounding coefficient bound (lines 531–545): for
$\bar{m} = \lceil \log_2 n \rceil$ with $n \ge 2$, $N \ge 2^{10}$, $\varepsilon > 0$, and
$2^{2\bar{m} + 2} N \varepsilon < 1 / 10$,
$(1 + \varepsilon)^{N + 2} (1 + (2^{\bar{m} + 1} - 2) N \varepsilon) - 1 \le 4 n N \varepsilon$. -/
private lemma directConv_quadrature_coeff_le {ε : ℝ} {N n : ℕ}
    (hε_pos : 0 < ε) (hN : 1024 ≤ N) (hn : 2 ≤ n)
    (hsmall : (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10) :
    (1 + ε) ^ (N + 2) *
        (1 + (((2 : ℝ) ^ (Nat.clog 2 n + 1) - 2) * (N : ℝ)) * ε) - 1 ≤
      4 * (n : ℝ) * (N : ℝ) * ε := by
  set mBar := Nat.clog 2 n
  have hmBar_pos : 1 ≤ mBar := Nat.clog_pos (by omega) hn
  have h2m_lt : 2 ^ mBar < 2 * n := by
    have h1 : 2 ^ (mBar - 1) < n := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have h2 : 2 ^ mBar = 2 * 2 ^ (mBar - 1) := by
      conv_lhs => rw [show mBar = (mBar - 1) + 1 by omega, pow_succ']
    omega
  have h2m1_le : (2 : ℝ) ^ (mBar + 1) ≤ 4 * (n : ℝ) := by
    have hp : 2 ^ (mBar + 1) ≤ 4 * n := by rw [pow_succ']; omega
    exact_mod_cast hp
  have hN_real : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2m1_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (mBar + 1) := by
    have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (mBar + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hp
  have h2m2_eq : (2 : ℝ) ^ (2 * mBar + 2) = ((2 : ℝ) ^ (mBar + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have h2m2_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * mBar + 2) := by
    rw [h2m2_eq]; nlinarith
  have hNε_pos : 0 < (N : ℝ) * ε := by positivity
  have hNε_lt : (N : ℝ) * ε < 1 / 160 := by nlinarith
  have hε_lt : ε < 1 / 160000 := by nlinarith
  set x : ℝ := ((N + 2 : ℕ) : ℝ) * ε
  have hx_lt : x < 1 / 80 := by dsimp [x]; push_cast; linarith
  have hpow : (1 + ε) ^ (N + 2) ≤ 1 + x + x ^ 2 := by
    have h1 := one_add_pow_le_one_add_mul_sq hε_pos.le (by linarith : x ≤ 1)
    linarith [show x * (1 + x) = x + x ^ 2 by ring]
  set y : ℝ := (((2 : ℝ) ^ (mBar + 1) - 2) * (N : ℝ)) * ε
  have hy_pos : 0 < y := by dsimp [y]; nlinarith
  have hy_lt : y < 1 / 40 := by
    have h1 : (2 : ℝ) ^ (mBar + 1) * ((N : ℝ) * ε) * 4 ≤
        (2 : ℝ) ^ (2 * mBar + 2) * (N : ℝ) * ε := by
      rw [h2m2_eq]; nlinarith
    dsimp [y]; nlinarith
  have hx_le : x + x ^ 2 ≤ (103 / 100) * ((N : ℝ) * ε) := by
    dsimp [x]; push_cast; nlinarith
  calc
    (1 + ε) ^ (N + 2) * (1 + y) - 1
        ≤ (1 + x + x ^ 2) * (1 + y) - 1 := by gcongr
    _ = (x + x ^ 2) + y + (x + x ^ 2) * y := by ring
    _ ≤ (103 / 100) * ((N : ℝ) * ε) + (((2 : ℝ) ^ (mBar + 1) - 2) * (N : ℝ)) * ε +
          ((103 / 100) * ((N : ℝ) * ε)) * (1 / 40) := by nlinarith
    _ ≤ (2 : ℝ) ^ (mBar + 1) * ((N : ℝ) * ε) := by linarith
    _ ≤ (4 * (n : ℝ)) * ((N : ℝ) * ε) := by gcongr
    _ = 4 * (n : ℝ) * (N : ℝ) * ε := by ring

/-- **Lemma 2 (`\label{lem:roundingErrorDirectConv}`, lines 464–547)**:
when $\bar{\alpha}_N$ is computed by direct discrete linear convolution in floating-point arithmetic
with machine epsilon $\varepsilon > 0$, $n \ge 2$, $N \ge 2^{10}$, $0 \le c \le 1$, and
$2^{2\bar{m} + 2} N \varepsilon < 1 / 10$ where $\bar{m} = \lceil \log_2 n \rceil$,
$|\mathrm{fl}[\bar{\alpha}_N] - \bar{\alpha}_N| \le 4 \bar{\alpha}_N n N \varepsilon$. -/
theorem roundingErrorDirectConv {c ε h h_hat : ℝ} {fBar fBar_hat w w_hat u_hat : ℕ → ℝ}
    {n N : ℕ} {alpha_hat : ℝ}
    (hε_pos : 0 < ε) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hn : 2 ≤ n) (hN : 1024 ≤ N) (hh : 0 ≤ h)
    (hh_err : FloatingPoint.IsFloatRound ε h h_hat)
    (hf_nonneg : ∀ j ≤ N, 0 ≤ fBar j)
    (hf_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (fBar j) (fBar_hat j))
    (hw_nonneg : ∀ j ≤ N, 0 ≤ w j)
    (hw_err : ∀ j ≤ N, FloatingPoint.IsFloatRound ε (w j) (w_hat j))
    (hsmall : (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10)
    (hfast : IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat)
    (hquad : IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat) :
    |alpha_hat - approxFailureProb w h fBar n N| ≤
      4 * approxFailureProb w h fBar n N * (n : ℝ) * (N : ℝ) * ε := by
  have hu_err := directConv_iterated_rounding_error hε_pos hc0 hc hN hh hh_err
    hf_nonneg hf_err hn hsmall hfast
  set c_u : ℝ := ((2 : ℝ) ^ (Nat.clog 2 n + 1) - 2) * (N : ℝ)
  have hcu_nonneg : 0 ≤ c_u := by
    have hmBar_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) hn
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n + 1) := by
      have hp : (2 : ℕ) ^ 2 ≤ 2 ^ (Nat.clog 2 n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hp
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    dsimp [c_u]; nlinarith
  rw [isFloatApproxFailureProb_iff] at hquad
  rcases hquad with ⟨t_hat, hmul_t, hsum_t⟩
  let t : ℕ → ℝ := fun j ↦ w j * iteratedDiscreteConv h fBar n j
  have ht_nonneg : ∀ j ≤ N, 0 ≤ t j := fun j hj ↦
    mul_nonneg (hw_nonneg j hj)
      (iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf_nonneg i (le_trans hi hj)) n)
  let c_t : ℝ := ((1 + ε) ^ 2 * (1 + c_u * ε) - 1) / ε
  have h1_ge : (1 : ℝ) ≤ (1 + ε) ^ 2 * (1 + c_u * ε) := by
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 1 + c_u * ε := by nlinarith
    nlinarith
  have hct_nonneg : 0 ≤ c_t := div_nonneg (sub_nonneg.mpr h1_ge) hε_pos.le
  have hct_mul : c_t * ε = (1 + ε) ^ 2 * (1 + c_u * ε) - 1 :=
    div_mul_cancel₀ _ hε_pos.ne'
  have hsum_err := isFloatSum_error_le hε_pos.le hct_nonneg ht_nonneg (fun j hj ↦ by
    rw [hct_mul]
    have hm := isFloatMul2_error_le hε_pos.le hε_pos.le
      (hw_nonneg j hj)
      (iteratedDiscreteConv_nonneg hh (fun i hi ↦ hf_nonneg i (le_trans hi hj)) n)
      (hw_err j hj) (hu_err j hj) (hmul_t j hj)
    refine isFloatRound_mono ?_ hm
    have hident : (1 + ε) * (1 + ε) * (1 + c_u * ε) - 1 =
        (1 + ε) ^ 2 * (1 + c_u * ε) - 1 := by ring
    exact le_of_eq hident) hsum_t
  have halpha_nonneg : 0 ≤ approxFailureProb w h fBar n N :=
    approxFailureProb_nonneg hw_nonneg hh hf_nonneg n
  have hsum_eq : (∑ j ∈ Finset.range (N + 1), t j) = approxFailureProb w h fBar n N := rfl
  have hsum_abs : |alpha_hat - approxFailureProb w h fBar n N| ≤
      ((1 + ε) ^ N * (1 + ((1 + ε) ^ 2 * (1 + c_u * ε) - 1)) - 1) *
        approxFailureProb w h fBar n N := by
    have hsub := hsum_err.abs_sub_le
    rw [hsum_eq, hct_mul, abs_of_nonneg halpha_nonneg] at hsub
    exact hsub
  refine hsum_abs.trans ?_
  have hcoeff_eq : (1 + ε) ^ N * (1 + ((1 + ε) ^ 2 * (1 + c_u * ε) - 1)) - 1 =
      (1 + ε) ^ (N + 2) * (1 + c_u * ε) - 1 := by
    rw [pow_add]; ring
  rw [hcoeff_eq]
  have hbound := directConv_quadrature_coeff_le hε_pos hN hn hsmall
  calc
    ((1 + ε) ^ (N + 2) * (1 + c_u * ε) - 1) * approxFailureProb w h fBar n N
        ≤ (4 * (n : ℝ) * (N : ℝ) * ε) * approxFailureProb w h fBar n N :=
          mul_le_mul_of_nonneg_right hbound halpha_nonneg
    _ = 4 * approxFailureProb w h fBar n N * (n : ℝ) * (N : ℝ) * ε := by ring

/-- **Theorem 2 (explicit constant version, lines 550–562)**:
combining Theorem 1 (`errorEstimate_explicit`) and Lemma 2 (`roundingErrorDirectConv`) for a
composite $(d + 1)$-point closed Newton--Cotes rule with $d \ge 1$,
$\mathrm{order}(d) \le 2p$, $d \mid N$, $N \ge 2^{10}$, $n \ge 2$, $0 \le c \le 1$, and
$(4n)^2 N \varepsilon < 1 / 10$. -/
theorem errorWithRounding_explicit {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ c ε h_hat : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l)
    {w_hat u_hat : ℕ → ℝ} {f : ℝ → ℝ} (hf : f ∈ c0Space p γ)
    (hf_nonneg : ∀ x ∈ Set.Icc 0 γ, 0 ≤ f x)
    {n N : ℕ} (hn : 2 ≤ n) (hN : 1024 ≤ N) (hdN : d ∣ N)
    (hε_pos : 0 < ε) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hh_err : FloatingPoint.IsFloatRound ε (meshStep γ N) h_hat)
    {fBar_hat : ℕ → ℝ}
    (hf_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ N j) (fBar_hat j))
    (hw_err : ∀ j ≤ N,
      FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ N j) (w_hat j))
    (hsmall : (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε < 1 / 10)
    (hfast : IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat)
    {alpha_hat : ℝ}
    (hquad : IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat) :
    |alpha_hat - failureProb f n γ| ≤
      (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
        (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
          closedNewtonCotesErrorConst d γ *
            maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
            (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) +
      4 * failureProb f n γ * (n : ℝ) * (N : ℝ) * ε := by
  have hN1 : 1 ≤ N := by omega
  have hclog_small : (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10 := by
    set mBar := Nat.clog 2 n
    have hmBar_pos : 1 ≤ mBar := Nat.clog_pos (by omega) hn
    have h2m_lt : 2 ^ mBar < 2 * n := by
      have h1 : 2 ^ (mBar - 1) < n := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
      have h2 : 2 ^ mBar = 2 * 2 ^ (mBar - 1) := by
        conv_lhs => rw [show mBar = (mBar - 1) + 1 by omega, pow_succ']
      omega
    have h2m1_le : (2 : ℝ) ^ (mBar + 1) ≤ 4 * (n : ℝ) := by
      have hp : 2 ^ (mBar + 1) ≤ 4 * n := by rw [pow_succ']; omega
      exact_mod_cast hp
    have h2m2_eq : (2 : ℝ) ^ (2 * mBar + 2) = ((2 : ℝ) ^ (mBar + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    have h2m1_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (mBar + 1) := by positivity
    have hsq_le : (2 : ℝ) ^ (2 * mBar + 2) ≤ (4 * (n : ℝ)) ^ 2 := by
      rw [h2m2_eq]; nlinarith
    have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
    nlinarith
  have hf_mesh_nonneg : ∀ j ≤ N, 0 ≤ sampleOnMesh f γ N j := fun j hj ↦
    hf_nonneg _ (meshNode_mem_Icc hγ.le hj)
  have hw_nonneg : ∀ j ≤ N, 0 ≤ compositeClosedNewtonCotesWeight d γ N j := fun j _ ↦
    compositeClosedNewtonCotesWeight_nonneg hγ.le hw j
  have hround := roundingErrorDirectConv hε_pos hc0 hc hn hN (meshStep_nonneg hγ.le N) hh_err
    hf_mesh_nonneg hf_err hw_nonneg hw_err hclog_small hfast hquad
  have hquad_err := errorEstimate_explicit hp hd hr hγ hw hf hf_nonneg hn hN1 hdN
  set alphaBar := approxFailureProb (compositeClosedNewtonCotesWeight d γ N) (meshStep γ N)
    (sampleOnMesh f γ N) n N
  set alpha := failureProb f n γ
  set E_disc := γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
    closedNewtonCotesErrorConst d γ *
      maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
      (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))
  have halphaBar_le : alphaBar ≤ alpha + |alphaBar - alpha| := by
    linarith [le_abs_self (alphaBar - alpha)]
  have htri : |alpha_hat - alpha| ≤ |alpha_hat - alphaBar| + |alphaBar - alpha| := by
    rw [show alpha_hat - alpha = (alpha_hat - alphaBar) + (alphaBar - alpha) by ring]
    exact abs_add_le _ _
  have h4nNε_nonneg : 0 ≤ 4 * (n : ℝ) * (N : ℝ) * ε := by positivity
  calc
    |alpha_hat - alpha| ≤ |alpha_hat - alphaBar| + |alphaBar - alpha| := htri
    _ ≤ 4 * alphaBar * (n : ℝ) * (N : ℝ) * ε + |alphaBar - alpha| := add_le_add_left hround _
    _ ≤ 4 * (alpha + |alphaBar - alpha|) * (n : ℝ) * (N : ℝ) * ε + |alphaBar - alpha| := by
          nlinarith
    _ = (1 + 4 * (n : ℝ) * (N : ℝ) * ε) * |alphaBar - alpha| +
          4 * alpha * (n : ℝ) * (N : ℝ) * ε := by ring
    _ ≤ (1 + 4 * (n : ℝ) * (N : ℝ) * ε) * E_disc +
          4 * alpha * (n : ℝ) * (N : ℝ) * ε := by
          gcongr

/-- **Theorem 2 (`\label{thm:errorWithRounding}`, lines 550–559)**:
existential constant form matching Theorem 1. -/
theorem errorWithRounding {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hr : closedNewtonCotesOrder d ≤ 2 * p) {γ : ℝ} (hγ : 0 < γ)
    (hw : ∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ {c ε h_hat : ℝ} {w_hat u_hat fBar_hat : ℕ → ℝ} {f : ℝ → ℝ}
      {n N : ℕ} {alpha_hat : ℝ},
      f ∈ c0Space p γ → (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) →
      2 ≤ n → 1024 ≤ N → d ∣ N → 0 < ε → 0 ≤ c → c ≤ 1 →
      FloatingPoint.IsFloatRound ε (meshStep γ N) h_hat →
      (∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ N j) (fBar_hat j)) →
      (∀ j ≤ N,
        FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ N j) (w_hat j)) →
      (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε < 1 / 10 →
      IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat →
      IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat →
      |alpha_hat - failureProb f n γ| ≤
        (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
          (γ * C₁ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
            C₃ * maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
              (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) +
        4 * failureProb f n γ * (n : ℝ) * (N : ℝ) * ε :=
  ⟨trapezoidalConvC1 p γ, trapezoidalConvC1_pos p γ,
    closedNewtonCotesErrorConst d γ, closedNewtonCotesErrorConst_pos hd hγ,
    fun hf hf_nonneg hn hN hdN hε hc0 hc hh_err hf_err hw_err hsmall hfast hquad ↦
      errorWithRounding_explicit hp hd hr hγ hw hf hf_nonneg hn hN hdN
        hε hc0 hc hh_err hf_err hw_err hsmall hfast hquad⟩

/-! ### 4. Exact-Arithmetic Satisfaction and Non-Vacuity Witnesses -/

/-- Exact product $a \cdot b$ satisfies `IsFloatMul2` for any $\varepsilon \ge 0$. -/
theorem isFloatMul2_exact {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    IsFloatMul2 ε a b (a * b) :=
  FloatingPoint.isFloatRound_self hε (a * b)

/-- Exact three-factor product $h \cdot a \cdot b$ satisfies `IsFloatMul3` for any
$\varepsilon \ge 0$. -/
theorem isFloatMul3_exact {ε : ℝ} (hε : 0 ≤ ε) (h a b : ℝ) :
    IsFloatMul3 ε h a b (h * a * b) :=
  ⟨h * a, isFloatMul2_exact hε h a, isFloatMul2_exact hε (h * a) b⟩

/-- Exact partial sum $\sum_{j=0}^k t_j$ satisfies `IsFloatSum` for any $\varepsilon \ge 0$. -/
theorem isFloatSum_exact {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ → ℝ) (k : ℕ) :
    IsFloatSum ε t k (∑ j ∈ Finset.range (k + 1), t j) := by
  induction k with
  | zero => rw [isFloatSum_zero, Finset.sum_range_one]
  | succ k ih =>
    rw [isFloatSum_succ, Finset.sum_range_succ]
    exact ⟨∑ j ∈ Finset.range (k + 1), t j, ih, FloatingPoint.isFloatRound_self hε _⟩

/-- Exact step-scaled discrete convolution `discreteConv h g₁ g₂` satisfies
`IsFloatDiscreteConv` for any $\varepsilon \ge 0$. -/
theorem isFloatDiscreteConv_exact {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (g₁ g₂ : ℕ → ℝ) (N : ℕ) :
    IsFloatDiscreteConv ε h g₁ g₂ (discreteConv h g₁ g₂) N := by
  intro k _
  refine ⟨fun j ↦ h * g₁ j * g₂ (k - j),
    fun j _ ↦ isFloatMul3_exact hε h (g₁ j) (g₂ (k - j)), ?_⟩
  have hsum : (∑ j ∈ Finset.range (k + 1), h * g₁ j * g₂ (k - j)) = discreteConv h g₁ g₂ k := by
    simp [discreteConv_apply, Finset.mul_sum, mul_assoc]
  rw [← hsum]
  exact isFloatSum_exact hε (fun j ↦ h * g₁ j * g₂ (k - j)) k

/-- Exact binary-doubling convolution `binaryDoublingConv h g` satisfies
`IsFloatBinaryDoublingConv` for any $\varepsilon \ge 0$. -/
theorem isFloatBinaryDoublingConv_exact {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (g : ℕ → ℝ) (N ℓ : ℕ) :
    IsFloatBinaryDoublingConv ε h g N ℓ (binaryDoublingConv h g ℓ) := by
  induction ℓ with
  | zero => rw [isFloatBinaryDoublingConv_zero, binaryDoublingConv_zero]
  | succ ℓ ih =>
    rw [isFloatBinaryDoublingConv_succ, binaryDoublingConv_succ]
    exact ⟨binaryDoublingConv h g ℓ, ih,
      isFloatDiscreteConv_exact hε h (binaryDoublingConv h g ℓ) (binaryDoublingConv h g ℓ) N⟩

/-- Exact fast discrete convolution power `fastDiscreteConvPow h fBar` satisfies
`IsFloatFastDiscreteConvPow` for any $\varepsilon \ge 0$. -/
theorem isFloatFastDiscreteConvPow_exact {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (fBar : ℕ → ℝ)
    (N n : ℕ) :
    IsFloatFastDiscreteConvPow ε h fBar N n (fastDiscreteConvPow h fBar n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [isFloatFastDiscreteConvPow_def, fastDiscreteConvPow_def]
    split_ifs with hle
    · rfl
    · dsimp only
      split_ifs with hpow
      · exact isFloatBinaryDoublingConv_exact hε h fBar N (Nat.log 2 n)
      · have hsub_lt : n - 2 ^ Nat.log 2 n < n :=
          Nat.sub_lt (by omega) (Nat.two_pow_pos (Nat.log 2 n))
        exact ⟨binaryDoublingConv h fBar (Nat.log 2 n),
          fastDiscreteConvPow h fBar (n - 2 ^ Nat.log 2 n),
          isFloatBinaryDoublingConv_exact hε h fBar N (Nat.log 2 n),
          ih (n - 2 ^ Nat.log 2 n) hsub_lt,
          isFloatDiscreteConv_exact hε h (binaryDoublingConv h fBar (Nat.log 2 n))
            (fastDiscreteConvPow h fBar (n - 2 ^ Nat.log 2 n)) N⟩

/-- Exact failure-probability approximation `approxFailureProb w h fBar n N` satisfies
`IsFloatApproxFailureProb` for any $\varepsilon \ge 0$. -/
theorem isFloatApproxFailureProb_exact {ε : ℝ} (hε : 0 ≤ ε) (w : ℕ → ℝ) (h : ℝ)
    (fBar : ℕ → ℝ) (n N : ℕ) :
    IsFloatApproxFailureProb ε w (iteratedDiscreteConv h fBar n) N
      (approxFailureProb w h fBar n N) := by
  refine ⟨fun j ↦ w j * iteratedDiscreteConv h fBar n j,
    fun j _ ↦ isFloatMul2_exact hε (w j) (iteratedDiscreteConv h fBar n j), ?_⟩
  rw [approxFailureProb_def]
  exact isFloatSum_exact hε (fun j ↦ w j * iteratedDiscreteConv h fBar n j) N

/-- Non-vacuity witness for Lemma 2 (`roundingErrorDirectConv`): concrete parameters
$n = 2$, $N = 1024$, $\varepsilon = 2^{-53}$, $h = 1 / 1024$, $c = 1$, and non-zero
$\bar{f}$ and $w$ satisfying all hypotheses of `roundingErrorDirectConv` with
$\bar{\alpha}_N > 0$. -/
theorem exists_roundingErrorDirectConv_witness :
    ∃ (c ε h h_hat : ℝ) (fBar fBar_hat w w_hat u_hat : ℕ → ℝ) (n N : ℕ) (alpha_hat : ℝ),
      n = 2 ∧ N = 1024 ∧ ε = (2 : ℝ)⁻¹ ^ 53 ∧ h = 1 / 1024 ∧ c = 1 ∧
      fBar ≠ 0 ∧ w ≠ 0 ∧
      0 < ε ∧ 0 ≤ c ∧ c ≤ 1 ∧ 2 ≤ n ∧ 1024 ≤ N ∧ 0 ≤ h ∧
      FloatingPoint.IsFloatRound ε h h_hat ∧
      (∀ j ≤ N, 0 ≤ fBar j) ∧
      (∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (fBar j) (fBar_hat j)) ∧
      (∀ j ≤ N, 0 ≤ w j) ∧
      (∀ j ≤ N, FloatingPoint.IsFloatRound ε (w j) (w_hat j)) ∧
      (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10 ∧
      IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat ∧
      IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat ∧
      0 < approxFailureProb w h fBar n N ∧
      |alpha_hat - approxFailureProb w h fBar n N| ≤
        4 * approxFailureProb w h fBar n N * (n : ℝ) * (N : ℝ) * ε := by
  let c : ℝ := 1
  let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  let h : ℝ := 1 / 1024
  let fBar : ℕ → ℝ := fun _ ↦ 1
  let w : ℕ → ℝ := fun _ ↦ 1
  let n : ℕ := 2
  let N : ℕ := 1024
  let u_hat : ℕ → ℝ := iteratedDiscreteConv h fBar n
  let alpha_hat : ℝ := approxFailureProb w h fBar n N
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hc0 : 0 ≤ c := zero_le_one
  have hc1 : c ≤ 1 := le_rfl
  have hn : 2 ≤ n := by decide
  have hN : 1024 ≤ N := by decide
  have hh : 0 ≤ h := by dsimp [h]; norm_num
  have hh_err : FloatingPoint.IsFloatRound ε h h := FloatingPoint.isFloatRound_self hε_pos.le h
  have hf_nonneg : ∀ j ≤ N, 0 ≤ fBar j := fun _ _ ↦ zero_le_one
  have hf_err : ∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (fBar j) (fBar j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self (mul_nonneg hc0 hε_pos.le) (fBar j)
  have hw_nonneg : ∀ j ≤ N, 0 ≤ w j := fun _ _ ↦ zero_le_one
  have hw_err : ∀ j ≤ N, FloatingPoint.IsFloatRound ε (w j) (w j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self hε_pos.le (w j)
  have hsmall : (2 : ℝ) ^ (2 * Nat.clog 2 n + 2) * (N : ℝ) * ε < 1 / 10 := by
    have hclog : Nat.clog 2 2 = 1 := by decide
    dsimp [n, N, ε]; rw [hclog]; norm_num
  have hfast : IsFloatFastDiscreteConvPow ε h fBar N n u_hat := by
    dsimp [u_hat]; rw [← fastDiscreteConvPow_eq_iteratedDiscreteConv]
    exact isFloatFastDiscreteConvPow_exact hε_pos.le h fBar N n
  have hquad : IsFloatApproxFailureProb ε w u_hat N alpha_hat :=
    isFloatApproxFailureProb_exact hε_pos.le w h fBar n N
  have halpha_pos : 0 < approxFailureProb w h fBar n N := by
    rw [approxFailureProb_apply]
    have h0_le : w 0 * iteratedDiscreteConv h fBar n 0 ≤
        ∑ j ∈ Finset.range (N + 1), w j * iteratedDiscreteConv h fBar n j :=
      Finset.single_le_sum (f := fun j ↦ w j * iteratedDiscreteConv h fBar n j)
        (fun j hj ↦ mul_nonneg (hw_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (iteratedDiscreteConv_nonneg hh
            (fun i hi ↦ hf_nonneg i (le_trans hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
            n))
        (Finset.mem_range.mpr (Nat.succ_pos N))
    have hterm0 : w 0 * iteratedDiscreteConv h fBar n 0 = 1 / 1024 := by
      simp [w, n, fBar, h, iteratedDiscreteConv_two]
    linarith
  exact ⟨c, ε, h, h, fBar, fBar, w, w, u_hat, n, N, alpha_hat,
    rfl, rfl, rfl, rfl, rfl,
    (fun h0 ↦ by simpa [fBar] using congr_fun h0 0),
    (fun h0 ↦ by simpa [w] using congr_fun h0 0),
    hε_pos, hc0, hc1, hn, hN, hh, hh_err, hf_nonneg, hf_err, hw_nonneg, hw_err,
    hsmall, hfast, hquad, halpha_pos,
    roundingErrorDirectConv hε_pos hc0 hc1 hn hN hh hh_err hf_nonneg hf_err
      hw_nonneg hw_err hsmall hfast hquad⟩

/-- Exact two-fold causal self-convolution of $x \mapsto x^2$:
$(f * f)(x) = x^5 / 30$ for every $x \in \mathbb{R}$. -/
private lemma iteratedCausalConv_sq_two (x : ℝ) :
    iteratedCausalConv (fun t : ℝ ↦ t ^ 2) 2 x = x ^ 5 / 30 := by
  rw [iteratedCausalConv_two, causalConv_apply]
  let F : ℝ → ℝ := fun y ↦
    (1 / 3 : ℝ) * x ^ 2 * y ^ 3 - (1 / 2 : ℝ) * x * y ^ 4 + (1 / 5 : ℝ) * y ^ 5
  have hderiv : ∀ y ∈ Set.uIcc 0 x, HasDerivAt F (y ^ 2 * (x - y) ^ 2) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * x ^ 2 * y ^ 3) (x ^ 2 * y ^ 2) y :=
      ((hasDerivAt_pow 3 y).const_mul ((1 / 3 : ℝ) * x ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * x * y ^ 4) (2 * x * y ^ 3) y :=
      ((hasDerivAt_pow 4 y).const_mul ((1 / 2 : ℝ) * x)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ ↦ (1 / 5 : ℝ) * y ^ 5) (y ^ 4) y :=
      ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ)).congr_deriv (by ring)
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * (x - y) ^ 2) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous (fun y : ℝ ↦ y ^ 2 * (x - y) ^ 2)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; ring

/-- Non-vacuity witness for Theorem 2 (`errorWithRounding_explicit`): concrete parameters
$p = 1$, $d = 1$, $\gamma = 1$, $f(x) = x^2 \in C_0^2([0, 1])$, $n = 2$, $N = 1024$,
$\varepsilon = 2^{-53}$, and $c = 1$ satisfying all hypotheses of `errorWithRounding_explicit`
with $\alpha = \int_0^1 f^{*2}(x) \, dx = 1 / 180 > 0$. -/
theorem exists_errorWithRounding_witness :
    ∃ (p d : ℕ) (γ c ε h_hat : ℝ) (w_hat u_hat fBar_hat : ℕ → ℝ) (f : ℝ → ℝ)
      (n N : ℕ) (alpha_hat : ℝ),
      p = 1 ∧ d = 1 ∧ γ = 1 ∧ f = (fun x : ℝ ↦ x ^ 2) ∧
      n = 2 ∧ N = 1024 ∧ ε = (2 : ℝ)⁻¹ ^ 53 ∧ c = 1 ∧
      1 ≤ p ∧ 1 ≤ d ∧ closedNewtonCotesOrder d ≤ 2 * p ∧ 0 < γ ∧
      (∀ l : Fin (d + 1), 0 ≤ (Quadrature.closedNewtonCotesRule d).weights l) ∧
      f ∈ c0Space p γ ∧ (∀ x ∈ Set.Icc 0 γ, 0 ≤ f x) ∧
      2 ≤ n ∧ 1024 ≤ N ∧ d ∣ N ∧ 0 < ε ∧ 0 ≤ c ∧ c ≤ 1 ∧
      FloatingPoint.IsFloatRound ε (meshStep γ N) h_hat ∧
      (∀ j ≤ N, FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ N j) (fBar_hat j)) ∧
      (∀ j ≤ N,
        FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ N j) (w_hat j)) ∧
      (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε < 1 / 10 ∧
      IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat ∧
      IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat ∧
      0 < failureProb f n γ ∧
      |alpha_hat - failureProb f n γ| ≤
        (1 + 4 * (n : ℝ) * (N : ℝ) * ε) *
          (γ * trapezoidalConvC1 p γ * convErrorC2Bar f p γ N n * (N : ℝ) ^ (-(2 * p : ℤ)) +
            closedNewtonCotesErrorConst d γ *
              maxIteratedCausalConvDeriv f (closedNewtonCotesOrder d) n γ *
              (N : ℝ) ^ (-(closedNewtonCotesOrder d : ℤ))) +
        4 * failureProb f n γ * (n : ℝ) * (N : ℝ) * ε := by
  let p : ℕ := 1
  let d : ℕ := 1
  let γ : ℝ := 1
  let c : ℝ := 1
  let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let n : ℕ := 2
  let N : ℕ := 1024
  let h_hat : ℝ := meshStep γ N
  let fBar_hat : ℕ → ℝ := sampleOnMesh f γ N
  let w_hat : ℕ → ℝ := compositeClosedNewtonCotesWeight d γ N
  let u_hat : ℕ → ℝ := iteratedDiscreteConv h_hat fBar_hat n
  let alpha_hat : ℝ := approxFailureProb w_hat h_hat fBar_hat n N
  have hr : closedNewtonCotesOrder d ≤ 2 * p := by simp [d, p]
  have hf_c0 : f ∈ c0Space p γ := by
    refine mem_c0Space_of_contDiff one_pos (by fun_prop) fun k hk ↦ ?_
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · simp [f]
    · rw [iteratedDeriv_one]; simp [f]
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hh_err : FloatingPoint.IsFloatRound ε (meshStep γ N) h_hat :=
    FloatingPoint.isFloatRound_self hε_pos.le h_hat
  have hf_err : ∀ j ≤ N,
      FloatingPoint.IsFloatRound (c * ε) (sampleOnMesh f γ N j) (fBar_hat j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self (mul_nonneg zero_le_one hε_pos.le) (fBar_hat j)
  have hw_err : ∀ j ≤ N,
      FloatingPoint.IsFloatRound ε (compositeClosedNewtonCotesWeight d γ N j) (w_hat j) :=
    fun j _ ↦ FloatingPoint.isFloatRound_self hε_pos.le (w_hat j)
  have hsmall : (4 * (n : ℝ)) ^ 2 * (N : ℝ) * ε < 1 / 10 := by dsimp [n, N, ε]; norm_num
  have hfast : IsFloatFastDiscreteConvPow ε h_hat fBar_hat N n u_hat := by
    dsimp [u_hat]; rw [← fastDiscreteConvPow_eq_iteratedDiscreteConv]
    exact isFloatFastDiscreteConvPow_exact hε_pos.le h_hat fBar_hat N n
  have hquad : IsFloatApproxFailureProb ε w_hat u_hat N alpha_hat :=
    isFloatApproxFailureProb_exact hε_pos.le w_hat h_hat fBar_hat n N
  have halpha_pos : 0 < failureProb f n γ := by
    rw [failureProb_apply]
    have hconv : (fun x : ℝ ↦ iteratedCausalConv f n x) = fun x : ℝ ↦ x ^ 5 / 30 :=
      funext iteratedCausalConv_sq_two
    rw [hconv]
    let G : ℝ → ℝ := fun x ↦ x ^ 6 / 180
    have hderiv : ∀ x ∈ Set.uIcc 0 γ, HasDerivAt G (x ^ 5 / 30) x := fun x _ ↦
      ((hasDerivAt_pow 6 x).div_const 180).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 5 / 30) MeasureTheory.volume 0 γ :=
      (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 5 / 30)).intervalIntegrable 0 γ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [G, γ]; norm_num
  exact ⟨p, d, γ, c, ε, h_hat, w_hat, u_hat, fBar_hat, f, n, N, alpha_hat,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    le_rfl, le_rfl, hr, one_pos, closedNewtonCotesRule_weights_nonneg_one,
    hf_c0, (fun x _ ↦ sq_nonneg x), (by decide), (by decide), one_dvd N,
    hε_pos, zero_le_one, le_rfl,
    hh_err, hf_err, hw_err, hsmall, hfast, hquad, halpha_pos,
    errorWithRounding_explicit le_rfl le_rfl hr one_pos closedNewtonCotesRule_weights_nonneg_one
      hf_c0 (fun x _ ↦ sq_nonneg x) (by decide) (by decide) (one_dvd N)
      hε_pos zero_le_one le_rfl hh_err hf_err hw_err hsmall hfast hquad⟩

/-! ### 5. Machine-Checked Counterexamples for Source Discrepancies -/

/-- Discrepancy 1 counterexample (`main.tex`, line 451): the printed inequality
$|x - \mathrm{fl}[x]| \le (1 + \varepsilon) |x|$ holds for $x = 1$, $\varepsilon = 2^{-53}$,
and $\mathrm{fl}[x] = 0$ (since $|1 - 0| = 1 \le 1 + 2^{-53}$), whereas standard relative rounding
`FloatingPoint.IsFloatRound (2⁻¹ ^ 53) 1 0` fails. -/
theorem erratum_float_round_def :
    let x : ℝ := 1
    let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
    let fl_x : ℝ := 0
    |x - fl_x| ≤ (1 + ε) * |x| ∧ ¬ FloatingPoint.IsFloatRound ε x fl_x := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [isFloatRound_iff_abs_sub_le (by positivity)]
  norm_num

/-- Discrepancy 2 counterexample (`main.tex`, Equation (10), `\eqref{eq:multiplicationError}`,
lines 467, 472, 475): for $h = a = b = 1$, $c_a = 1 > 0$, $\varepsilon = 2^{-53} \le 2^{-53}$,
$\mathrm{fl}[h] = 1 + \varepsilon$, $\tilde{a} = \tilde{b} = 1 + \varepsilon$, and
$\mathrm{fl}[\mathrm{fl}[h]\tilde{a}\tilde{b}] = (1 + \varepsilon)^5$, all rounding hypotheses
hold, yet $|\mathrm{fl}[\mathrm{fl}[h]\tilde{a}\tilde{b}] - h a b| -
h a b [2 + 2 c_a + (1 + 4 c_a + c_a^2)\varepsilon + (2 c_a + 2 c_a^2)\varepsilon^2 +
c_a^2 \varepsilon^3]\varepsilon = \varepsilon (1 + \varepsilon)^4 > 0$, showing that the printed
Eq. (10) RHS omits the $(1 + \varepsilon)$ factor from $\mathrm{fl}[h]$. -/
theorem erratum_mul3_bound_omitted_factor :
    let h : ℝ := 1
    let a : ℝ := 1
    let b : ℝ := 1
    let c_a : ℝ := 1
    let ε : ℝ := (2 : ℝ)⁻¹ ^ 53
    let h_hat : ℝ := 1 + ε
    let a_hat : ℝ := 1 + ε
    let b_hat : ℝ := 1 + ε
    let res : ℝ := (1 + ε) ^ 5
    0 < c_a ∧ 0 < ε ∧ ε ≤ (2 : ℝ)⁻¹ ^ 53 ∧
    FloatingPoint.IsFloatRound ε h h_hat ∧
    FloatingPoint.IsFloatRound (c_a * ε) a a_hat ∧
    FloatingPoint.IsFloatRound (c_a * ε) b b_hat ∧
    IsFloatMul3 ε h_hat a_hat b_hat res ∧
    h * a * b * (2 + 2 * c_a + (1 + 4 * c_a + c_a ^ 2) * ε +
      (2 * c_a + 2 * c_a ^ 2) * ε ^ 2 + c_a ^ 2 * ε ^ 3) * ε < |res - h * a * b| := by
  dsimp only
  have hε : 0 < ((2 : ℝ)⁻¹ ^ 53) := by positivity
  have h1ε : (0 : ℝ) ≤ (1 + (2 : ℝ)⁻¹ ^ 53) ^ 5 - 1 := by
    have : (1 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ 53 := by linarith
    linarith [one_le_pow₀ (n := 5) this]
  refine ⟨zero_lt_one, hε, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FloatingPoint.isFloatRound_iff]
    exact ⟨(2 : ℝ)⁻¹ ^ 53, by rw [abs_of_pos hε], by ring⟩
  · rw [FloatingPoint.isFloatRound_iff]
    exact ⟨(2 : ℝ)⁻¹ ^ 53, by rw [one_mul, abs_of_pos hε], by ring⟩
  · rw [FloatingPoint.isFloatRound_iff]
    exact ⟨(2 : ℝ)⁻¹ ^ 53, by rw [one_mul, abs_of_pos hε], by ring⟩
  · rw [isFloatMul3_iff]
    refine ⟨(1 + (2 : ℝ)⁻¹ ^ 53) ^ 3, ?_, ?_⟩
    · rw [isFloatMul2_iff, FloatingPoint.isFloatRound_iff]
      exact ⟨(2 : ℝ)⁻¹ ^ 53, by rw [abs_of_pos hε], by ring⟩
    · rw [isFloatMul2_iff, FloatingPoint.isFloatRound_iff]
      exact ⟨(2 : ℝ)⁻¹ ^ 53, by rw [abs_of_pos hε], by ring⟩
  · rw [abs_of_nonneg (by simpa using h1ε)]
    have hgap :
        ((1 + (2 : ℝ)⁻¹ ^ 53) ^ 5 - 1 * 1 * 1) -
          1 * 1 * 1 * (2 + 2 * 1 + (1 + 4 * 1 + 1 ^ 2) * ((2 : ℝ)⁻¹ ^ 53) +
            (2 * 1 + 2 * 1 ^ 2) * ((2 : ℝ)⁻¹ ^ 53) ^ 2 + 1 ^ 2 * ((2 : ℝ)⁻¹ ^ 53) ^ 3) *
            ((2 : ℝ)⁻¹ ^ 53) =
        ((2 : ℝ)⁻¹ ^ 53) * (1 + (2 : ℝ)⁻¹ ^ 53) ^ 4 := by ring
    have hpos : 0 < ((2 : ℝ)⁻¹ ^ 53) * (1 + (2 : ℝ)⁻¹ ^ 53) ^ 4 := by positivity
    linarith

end Papers.arxiv_2405_01465
