module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10437.Compositions
public import Papers.arxiv_2402_10437.RoundingFormula
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Double-Sum Bounds and Excursion Asymptotics on Compositions

This module proves the asymptotic growth rates for excursion compositions
`ExcursionComposition t n D` and $D$-bounded compositions `Combinatorics.BoundedComposition t D`,
the closed-form lower and upper double-sum estimates for two excursions of depth greater than
$D \ge 2$, the vanishing of the asymptotic constant as $D \to \infty$, and cumulative growth rates.

## Source correspondence

Formalizes the asymptotic parts of Theorem `\ref{thm: main theorem}`, Section 1 remarks on
$D$-low-lying growth, cumulative counts, and the $D \to \infty$ constant limit,
Theorem `\ref{thm: 2n excursions}`, equations `\eqref{eq: lower and upper bounds}`,
Lemma `\ref{lem: growth of terms}`, and Theorem `\ref{thm: 2 excursions D-depth}` of
`arXiv:2402.10437v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_10437

open Filter
open scoped Asymptotics

/-! ### Private finite-range limit and algebraic helpers -/

private lemma tendsto_range_prod {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (m : ℕ)
    (h : ∀ i < m, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t ↦ ∏ i ∈ Finset.range m, f i t) atTop (nhds (∏ i ∈ Finset.range m, g i)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)).mul (h k (Nat.lt_succ_self k))

private lemma tendsto_range_sum {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (m : ℕ)
    (h : ∀ i < m, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ Finset.range m, f i t) atTop (nhds (∑ i ∈ Finset.range m, g i)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)).add (h k (Nat.lt_succ_self k))

private lemma pow_sub_eq_mul_inv_pow {α : ℝ} (hα : 0 < α) {a b : ℕ} (hba : b ≤ a) :
    α ^ (a - b) = α ^ a * (α⁻¹) ^ b := by
  rw [inv_pow, ← div_eq_mul_inv]
  exact eq_div_of_mul_eq (pow_pos hα b).ne' (by rw [← pow_add, Nat.sub_add_cancel hba])

private lemma sum_Icc_succ_top_nat {M : Type*} [AddCommMonoid M] {a k : ℕ} (ha : a ≤ k + 1)
    (f : ℕ → M) :
    ∑ i ∈ Finset.Icc a (k + 1), f i = ∑ i ∈ Finset.Icc a k, f i + f (k + 1) := by
  have hsucc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsucc, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_inv_pow {α : ℝ} (hα : 1 < α) {D t : ℕ} (hDt : D ≤ t) :
    ∑ r ∈ Finset.Icc (D + 1) t, (α⁻¹) ^ r = ((α⁻¹) ^ D - (α⁻¹) ^ t) / (α - 1) := by
  have hα0 : α ≠ 0 := (lt_trans zero_lt_one hα).ne'
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  induction t, hDt using Nat.le_induction with
  | base => simp [Finset.Icc_eq_empty_of_lt]
  | succ k hk ih =>
    rw [sum_Icc_succ_top_nat (by omega), ih, eq_div_iff hα1, add_mul, div_mul_cancel₀ _ hα1,
      mul_sub, mul_one, pow_succ, mul_assoc, inv_mul_cancel₀ hα0, mul_one]
    ring

private lemma sum_Icc_one_pow {α : ℝ} (hα : 1 < α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, α ^ (k - 1) = (α ^ m - 1) / (α - 1) := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top_nat (by omega), ih, Nat.add_sub_cancel]
    field_simp [hα1]; ring

private lemma sum_range_nat_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, (r : ℝ) * q ^ r ≤ q / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hid :
      (1 - q) ^ 2 * ∑ r ∈ Finset.range n, (r : ℝ) * q ^ r =
        q - (n : ℝ) * q ^ n + ((n : ℝ) - 1) * q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hrem : 0 ≤ (n : ℝ) * q ^ n * (1 - q) + q ^ (n + 1) := by positivity
  have hrew : q - (n : ℝ) * q ^ n + ((n : ℝ) - 1) * q ^ (n + 1) =
      q - ((n : ℝ) * q ^ n * (1 - q) + q ^ (n + 1)) := by ring
  refine (le_div_iff₀' (pow_pos h1q 2)).mpr ?_
  rw [hid, hrew]; linarith

/-! ### Depth `D = 1` asymptotics -/

/-- The normalized binomial coefficient `t.choose m / t ^ m` converges to `1 / m!` as
`t → ∞`. -/
theorem tendsto_choose_div_pow (m : ℕ) :
    Tendsto (fun t : ℕ ↦ (Nat.choose t m : ℝ) / (t : ℝ) ^ m) atTop
      (nhds (1 / (m.factorial : ℝ))) := by
  have hprod :
      Tendsto (fun t : ℕ ↦ (∏ i ∈ Finset.range m, (1 - (i : ℝ) / (t : ℝ))) /
        (m.factorial : ℝ)) atTop (nhds (1 / (m.factorial : ℝ))) := by
    have h1 : Tendsto (fun t : ℕ ↦ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (t : ℝ)))
        atTop (nhds (∏ _i ∈ Finset.range m, (1 : ℝ))) :=
      tendsto_range_prod m fun i _ ↦ by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Tendsto (fun t : ℕ ↦ (i : ℝ) / (t : ℝ)) atTop (nhds 0))
    simpa [Finset.prod_const_one] using h1.div_const (m.factorial : ℝ)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max m 1)] with t ht
  have hmt : m ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchoose :
      (Nat.choose t m : ℝ) =
        (∏ i ∈ Finset.range m, ((t : ℝ) - (i : ℝ))) / (m.factorial : ℝ) := by
    have hnat : m.factorial * Nat.choose t m = ∏ i ∈ Finset.range m, (t - i) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast : (m.factorial : ℝ) * (Nat.choose t m : ℝ) =
        ∏ i ∈ Finset.range m, ((t : ℝ) - (i : ℝ)) := by
      have h' := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
      push_cast at h'; rw [h']
      exact Finset.prod_congr rfl fun i hi ↦
        Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hi)) hmt)
    exact eq_div_of_mul_eq hfac0 (by linarith)
  rw [hchoose, div_right_comm]; congr 1
  rw [show (t : ℝ) ^ m = ∏ _i ∈ Finset.range m, (t : ℝ) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self ht0]

/-- For depth `D = 1` and any `n : ℕ`, the normalized count
`|ExcursionComposition t n 1| / t ^ (2 * n)` converges to `1 / (2 * n)!` as `t → ∞`. -/
theorem tendsto_card_excursionComposition_depth_one (n : ℕ) :
    Tendsto (fun t : ℕ ↦ (Fintype.card (ExcursionComposition t n 1) : ℝ) /
      (t : ℝ) ^ (2 * n)) atTop (nhds (1 / ((2 * n).factorial : ℝ))) := by
  simp_rw [card_excursionComposition_depth_one]
  exact tendsto_choose_div_pow (2 * n)

/-! ### Zero-excursion (`D`-bounded) asymptotics -/

/-- For `2 ≤ D`, the normalized count of `D`-bounded compositions
`|BoundedComposition t D| / alphaD D ^ t` converges to `coeffD D` as `t → ∞`. -/
theorem tendsto_card_boundedComposition_div_pow {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ (Fintype.card (Combinatorics.BoundedComposition t D) : ℝ) /
      (alphaD D) ^ t) atTop (nhds (coeffD D)) := by
  have hαpos : 0 < alphaD D := alphaD_pos hD
  have hpow : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * ((alphaD D)⁻¹) ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hαpos.le)
      (inv_lt_one_of_one_lt₀ (one_lt_alphaD hD))).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hpow)
    (by simpa using tendsto_const_nhds.add hpow) (fun t ↦ ?_) (fun t ↦ ?_)
  · have hpos : 0 < (alphaD D) ^ t := pow_pos hαpos t
    refine le_trans (le_of_eq (by field_simp [hpos.ne']))
      (div_le_div_of_nonneg_right (coeffD_mul_pow_sub_half_le_card_boundedComposition hD t)
        hpos.le)
  · have hpos : 0 < (alphaD D) ^ t := pow_pos hαpos t
    refine le_trans
      (div_le_div_of_nonneg_right (card_boundedComposition_le_coeffD_mul_pow_add_half hD t)
        hpos.le) (le_of_eq (by field_simp [hpos.ne']))

/-- For `2 ≤ D`, the normalized count of zero-excursion compositions
`|ExcursionComposition t 0 D| / alphaD D ^ t` converges to `coeffD D` as `t → ∞`. -/
theorem tendsto_card_excursionComposition_zero {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ (Fintype.card (ExcursionComposition t 0 D) : ℝ) /
      (alphaD D) ^ t) atTop (nhds (coeffD D)) := by
  simp_rw [card_excursionComposition_zero]
  exact tendsto_card_boundedComposition_div_pow hD

/-! ### Double-sum decomposition and coarse closed-form bounds -/

/-- The leading double-sum term `d_D ^ 2 * ∑_{r=D+1}^t ∑_{k=1}^{t-r+1} alphaD D ^ (t - r)`. -/
noncomputable def doubleSumMain (D t : ℕ) : ℝ :=
  (coeffD D) ^ 2 *
    ∑ r ∈ Finset.Icc (D + 1) t, ∑ _k ∈ Finset.Icc 1 (t - r + 1), (alphaD D) ^ (t - r)

/-- Definitional unfolding of `doubleSumMain`. -/
theorem doubleSumMain_def (D t : ℕ) :
    doubleSumMain D t = (coeffD D) ^ 2 *
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ _k ∈ Finset.Icc 1 (t - r + 1), (alphaD D) ^ (t - r) := by rfl

/-- The left cross double-sum term `d_D * ∑_{r=D+1}^t ∑_{k=1}^{t-r+1} alphaD D ^ (k - 1)`. -/
noncomputable def doubleSumLeft (D t : ℕ) : ℝ :=
  coeffD D *
    ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1), (alphaD D) ^ (k - 1)

/-- Definitional unfolding of `doubleSumLeft`. -/
theorem doubleSumLeft_def (D t : ℕ) :
    doubleSumLeft D t = coeffD D *
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1), (alphaD D) ^ (k - 1) := by rfl

/-- The right cross double-sum term
`d_D * ∑_{r=D+1}^t ∑_{k=1}^{t-r+1} alphaD D ^ (t + 1 - k - r)`. -/
noncomputable def doubleSumRight (D t : ℕ) : ℝ :=
  coeffD D *
    ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1), (alphaD D) ^ (t + 1 - k - r)

/-- Definitional unfolding of `doubleSumRight`. -/
theorem doubleSumRight_def (D t : ℕ) :
    doubleSumRight D t = coeffD D *
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1),
        (alphaD D) ^ (t + 1 - k - r) := by rfl

/-- The constant double-sum term `∑_{r=D+1}^t ∑_{k=1}^{t-r+1} (1 / 4)`. -/
noncomputable def doubleSumConst (D t : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc (D + 1) t, ∑ _k ∈ Finset.Icc 1 (t - r + 1), (1 / 4 : ℝ)

/-- Definitional unfolding of `doubleSumConst`. -/
theorem doubleSumConst_def (D t : ℕ) :
    doubleSumConst D t =
      ∑ r ∈ Finset.Icc (D + 1) t, ∑ _k ∈ Finset.Icc 1 (t - r + 1), (1 / 4 : ℝ) := by rfl

/-- The combined double-sum estimate parameterized by `a` (`a = ± 1 / 2` gives the coarse lower
and upper closed-form bounds on `|ExcursionComposition t 1 D|`). -/
noncomputable def excursionEstimate (a : ℝ) (D t : ℕ) : ℝ :=
  doubleSumMain D t + a * doubleSumLeft D t + a * doubleSumRight D t + doubleSumConst D t

/-- Definitional unfolding of `excursionEstimate`. -/
theorem excursionEstimate_def (a : ℝ) (D t : ℕ) :
    excursionEstimate a D t =
      doubleSumMain D t + a * doubleSumLeft D t + a * doubleSumRight D t +
        doubleSumConst D t := by rfl

/-- Expanding the product double sum with offset `a` satisfying `a ^ 2 = 1 / 4` yields
`excursionEstimate a D t`. -/
theorem sum_mul_add_eq_excursionEstimate (a : ℝ) (ha : a ^ 2 = 1 / 4) (D t : ℕ) :
    ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1),
        (coeffD D * (alphaD D) ^ (k - 1) + a) *
          (coeffD D * (alphaD D) ^ (t + 1 - k - r) + a) =
      excursionEstimate a D t := by
  rw [excursionEstimate_def, doubleSumMain_def, doubleSumLeft_def, doubleSumRight_def,
    doubleSumConst_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hr' := Finset.mem_Icc.mp hr; have hk' := Finset.mem_Icc.mp hk
  have hpow : (alphaD D) ^ (k - 1) * (alphaD D) ^ (t + 1 - k - r) = (alphaD D) ^ (t - r) := by
    rw [← pow_add]; congr 1; omega
  calc
    (coeffD D * (alphaD D) ^ (k - 1) + a) * (coeffD D * (alphaD D) ^ (t + 1 - k - r) + a)
        = (coeffD D) ^ 2 * ((alphaD D) ^ (k - 1) * (alphaD D) ^ (t + 1 - k - r)) +
            a * (coeffD D * (alphaD D) ^ (k - 1)) +
            a * (coeffD D * (alphaD D) ^ (t + 1 - k - r)) + a ^ 2 := by ring
    _ = _ := by rw [hpow, ha]

/-- Coarse closed-form lower bound on `|ExcursionComposition t 1 D|` for `2 ≤ D`. -/
theorem excursionEstimate_neg_half_le_card_excursionComposition_one {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    excursionEstimate (-(1 / 2)) D t ≤ (Fintype.card (ExcursionComposition t 1 D) : ℝ) := by
  rw [← sum_mul_add_eq_excursionEstimate (-(1 / 2)) (by norm_num) D t,
    card_excursionComposition_one_eq_sum]
  push_cast
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hnn : ∀ m : ℕ, 0 ≤ coeffD D * (alphaD D) ^ m + -(1 / 2 : ℝ) := fun m ↦ by
    have := one_le_pow₀ (n := m) (one_lt_alphaD hD).le
    nlinarith [half_lt_coeffD hD, coeffD_pos hD]
  have hle : ∀ m : ℕ, coeffD D * (alphaD D) ^ m + -(1 / 2 : ℝ) ≤
      (Fintype.card (Combinatorics.BoundedComposition m D) : ℝ) := fun m ↦ by
    simpa [sub_eq_add_neg] using coeffD_mul_pow_sub_half_le_card_boundedComposition hD m
  exact mul_le_mul (hle _) (hle _) (hnn _) (Nat.cast_nonneg _)

/-- Coarse closed-form upper bound on `|ExcursionComposition t 1 D|` for `2 ≤ D`. -/
theorem card_excursionComposition_one_le_excursionEstimate_half {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    (Fintype.card (ExcursionComposition t 1 D) : ℝ) ≤ excursionEstimate (1 / 2) D t := by
  rw [← sum_mul_add_eq_excursionEstimate (1 / 2) (by norm_num) D t,
    card_excursionComposition_one_eq_sum]
  push_cast
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hnn : ∀ m : ℕ, 0 ≤ coeffD D * (alphaD D) ^ m + (1 / 2 : ℝ) := fun m ↦ by
    have := mul_pos (coeffD_pos hD) (pow_pos (alphaD_pos hD) m); linarith
  exact mul_le_mul (card_boundedComposition_le_coeffD_mul_pow_add_half hD _)
    (card_boundedComposition_le_coeffD_mul_pow_add_half hD _) (Nat.cast_nonneg _) (hnn _)

/-! ### Growth rates of the four double-sum terms -/

/-- The asymptotic constant `d_D ^ 2 / (alphaD D ^ D * (alphaD D - 1))` governing the count of
single-excursion compositions of depth greater than `D`. -/
noncomputable def excursionAsymptoticConst (D : ℕ) : ℝ :=
  (coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1))

/-- Definitional unfolding of `excursionAsymptoticConst`. -/
theorem excursionAsymptoticConst_def (D : ℕ) :
    excursionAsymptoticConst D = (coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1)) := by rfl

/-- For `2 ≤ D`, the asymptotic constant `excursionAsymptoticConst D` is strictly positive. -/
theorem excursionAsymptoticConst_pos {D : ℕ} (hD : 2 ≤ D) : 0 < excursionAsymptoticConst D := by
  rw [excursionAsymptoticConst_def]
  exact div_pos (sq_pos_of_pos (coeffD_pos hD))
    (mul_pos (pow_pos (alphaD_pos hD) D) (sub_pos.mpr (one_lt_alphaD hD)))

/-- The normalized leading double-sum term `doubleSumMain D t / (t * alphaD D ^ t)` converges to
`excursionAsymptoticConst D` as `t → ∞`. -/
theorem tendsto_doubleSumMain_div {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ doubleSumMain D t / ((t : ℝ) * (alphaD D) ^ t)) atTop
      (nhds (excursionAsymptoticConst D)) := by
  set α := alphaD D; set d := coeffD D
  have hα : 1 < α := one_lt_alphaD hD
  have hαpos : 0 < α := alphaD_pos hD
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq0 : 0 ≤ α⁻¹ := inv_nonneg.mpr hαpos.le
  have hq1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hmain :
      Tendsto (fun t : ℕ ↦ d ^ 2 * (((α⁻¹) ^ D - (α⁻¹) ^ t) / (α - 1))) atTop
        (nhds (excursionAsymptoticConst D)) := by
    have hlim := ((tendsto_const_nhds (x := (α⁻¹) ^ D).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).div_const (α - 1)).const_mul (d ^ 2)
    have heq : d ^ 2 * (((α⁻¹) ^ D - 0) / (α - 1)) = excursionAsymptoticConst D := by
      rw [excursionAsymptoticConst_def]; dsimp only [d, α]
      rw [sub_zero, inv_pow]; field_simp [hαpos.ne', hα1.ne']
    rwa [heq] at hlim
  have htail :
      Tendsto (fun t : ℕ ↦
        d ^ 2 * (∑ r ∈ Finset.Icc (D + 1) t, ((r - 1 : ℕ) : ℝ) * (α⁻¹) ^ r) / (t : ℝ))
        atTop (nhds 0) := by
    set C : ℝ := d ^ 2 * (α⁻¹ / (1 - α⁻¹) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun t : ℕ ↦ C / (t : ℝ)) atTop (nhds 0)) (fun t ↦ ?_) (fun t ↦ ?_)
    · have := Finset.sum_nonneg fun r (_ : r ∈ Finset.Icc (D + 1) t) ↦
        mul_nonneg (Nat.cast_nonneg (r - 1)) (pow_nonneg hq0 r)
      positivity
    · have hsum_le :
          ∑ r ∈ Finset.Icc (D + 1) t, ((r - 1 : ℕ) : ℝ) * (α⁻¹) ^ r ≤ α⁻¹ / (1 - α⁻¹) ^ 2 :=
        calc
          ∑ r ∈ Finset.Icc (D + 1) t, ((r - 1 : ℕ) : ℝ) * (α⁻¹) ^ r
              ≤ ∑ r ∈ Finset.Icc (D + 1) t, (r : ℝ) * (α⁻¹) ^ r := Finset.sum_le_sum fun r _ ↦
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r 1)) (pow_nonneg hq0 r)
          _ ≤ ∑ r ∈ Finset.range (t + 1), (r : ℝ) * (α⁻¹) ^ r :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2))
                (fun r _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 r))
          _ ≤ α⁻¹ / (1 - α⁻¹) ^ 2 := sum_range_nat_mul_pow_le hq0 hq1 (t + 1)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg d))
        (Nat.cast_nonneg t)
  have hsub :
      Tendsto (fun t : ℕ ↦ d ^ 2 * (((α⁻¹) ^ D - (α⁻¹) ^ t) / (α - 1)) -
        d ^ 2 * (∑ r ∈ Finset.Icc (D + 1) t, ((r - 1 : ℕ) : ℝ) * (α⁻¹) ^ r) / (t : ℝ))
        atTop (nhds (excursionAsymptoticConst D)) := by simpa using hmain.sub htail
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (max D 1)] with t ht
  have hDt : D ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαt0 : α ^ t ≠ 0 := (pow_pos hαpos t).ne'
  have hrew :
      doubleSumMain D t = d ^ 2 * α ^ t *
        ((t : ℝ) * ∑ r ∈ Finset.Icc (D + 1) t, (α⁻¹) ^ r -
          ∑ r ∈ Finset.Icc (D + 1) t, ((r - 1 : ℕ) : ℝ) * (α⁻¹) ^ r) := by
    rw [doubleSumMain_def, mul_assoc]; congr 1
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show t - r + 1 + 1 - 1 = t - (r - 1) by omega, Nat.cast_sub (by omega : r - 1 ≤ t),
      pow_sub_eq_mul_inv_pow hαpos hr'.2]
    ring
  rw [hrew, sum_Icc_inv_pow hα hDt]; field_simp [ht0, hαt0]

/-- The leading double-sum term is asymptotically equivalent to
`excursionAsymptoticConst D * (t * alphaD D ^ t)`. -/
theorem doubleSumMain_isEquivalent {D : ℕ} (hD : 2 ≤ D) :
    Asymptotics.IsEquivalent atTop (doubleSumMain D)
      (fun t : ℕ ↦ excursionAsymptoticConst D * ((t : ℝ) * (alphaD D) ^ t)) := by
  have hc : 0 < excursionAsymptoticConst D := excursionAsymptoticConst_pos hD
  have hα : 0 < alphaD D := alphaD_pos hD
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := (tendsto_doubleSumMain_div hD).div_const (excursionAsymptoticConst D)
    rw [div_self hc.ne'] at hdiv
    exact hdiv.congr fun t ↦ by simp only [Pi.div_apply]; ring
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_ne_zero hc.ne' (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_pos hα t).ne')

private lemma doubleSumLeft_nonneg {D : ℕ} (hD : 2 ≤ D) (t : ℕ) : 0 ≤ doubleSumLeft D t := by
  rw [doubleSumLeft_def]
  exact mul_nonneg (coeffD_pos hD).le
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (alphaD_pos hD).le _)

private lemma doubleSumLeft_le {D : ℕ} (hD : 2 ≤ D) (t : ℕ) :
    doubleSumLeft D t ≤
      (coeffD D * alphaD D / ((alphaD D - 1) ^ 2 * (alphaD D) ^ D)) * (alphaD D) ^ t := by
  set α := alphaD D; set d := coeffD D
  have hα : 1 < α := one_lt_alphaD hD
  have hαpos : 0 < α := alphaD_pos hD
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hd : 0 < d := coeffD_pos hD
  by_cases hDt : D ≤ t
  · rw [doubleSumLeft_def]
    have hinner :
        ∑ r ∈ Finset.Icc (D + 1) t, ∑ k ∈ Finset.Icc 1 (t - r + 1), α ^ (k - 1) =
          (1 / (α - 1)) *
            (α ^ (t + 1) * ∑ r ∈ Finset.Icc (D + 1) t, (α⁻¹) ^ r - ((t - D : ℕ) : ℝ)) := by
      have h1 := Finset.sum_congr rfl fun r (_ : r ∈ Finset.Icc (D + 1) t) ↦
        sum_Icc_one_pow hα (t - r + 1)
      rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul, mul_one, show t + 1 - (D + 1) = t - D by omega, Finset.mul_sum]
      have hpowsum :
          ∑ r ∈ Finset.Icc (D + 1) t, α ^ (t - r + 1) =
            ∑ r ∈ Finset.Icc (D + 1) t, α ^ (t + 1) * (α⁻¹) ^ r :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr' := Finset.mem_Icc.mp hr
          rw [show t - r + 1 = t + 1 - r by omega, pow_sub_eq_mul_inv_pow hαpos (by omega)]
      rw [hpowsum, one_div_mul_eq_div]
    rw [hinner, sum_Icc_inv_pow hα hDt]
    have hstep1 :
        α ^ (t + 1) * (((α⁻¹) ^ D - (α⁻¹) ^ t) / (α - 1)) - ((t - D : ℕ) : ℝ) ≤
          α ^ (t + 1) * ((α⁻¹) ^ D / (α - 1)) := by
      have hinv_le : ((α⁻¹) ^ D - (α⁻¹) ^ t) / (α - 1) ≤ (α⁻¹) ^ D / (α - 1) :=
        div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (inv_nonneg.mpr hαpos.le) t)) hα1.le
      have hmul := mul_le_mul_of_nonneg_left hinv_le (pow_pos hαpos (t + 1)).le
      have : (0 : ℝ) ≤ ((t - D : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep1 (one_div_nonneg.mpr hα1.le)) hd.le) (le_of_eq ?_)
    dsimp only [d, α]; rw [inv_pow, pow_succ]; field_simp [hαpos.ne', hα1.ne']
  · rw [doubleSumLeft_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, mul_zero]
    positivity

/-- The left cross double-sum term satisfies `doubleSumLeft D = O(alphaD D ^ t)`. -/
theorem doubleSumLeft_isBigO {D : ℕ} (hD : 2 ≤ D) :
    (doubleSumLeft D) =O[atTop] (fun t : ℕ ↦ (alphaD D) ^ t) := by
  refine Asymptotics.IsBigO.of_bound
    (coeffD D * alphaD D / ((alphaD D - 1) ^ 2 * (alphaD D) ^ D)) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (doubleSumLeft_nonneg hD t),
    Real.norm_of_nonneg (pow_nonneg (alphaD_pos hD).le t)]
  exact doubleSumLeft_le hD t

/-- Reversing the inner summation index shows `doubleSumRight D t = doubleSumLeft D t`. -/
theorem doubleSumRight_eq_doubleSumLeft (D t : ℕ) :
    doubleSumRight D t = doubleSumLeft D t := by
  rw [doubleSumRight_def, doubleSumLeft_def]; congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' := Finset.mem_Icc.mp hr
  refine Finset.sum_nbij (fun k ↦ t - r + 2 - k) ?_ ?_ ?_ ?_
  · intro k hk; have hk' := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' := Finset.mem_Icc.mp hk₁; have hk₂' := Finset.mem_Icc.mp hk₂
    dsimp only at heq; omega
  · intro j hj; have hj' := Finset.mem_Icc.mp hj
    exact ⟨t - r + 2 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · intro k hk; have hk' := Finset.mem_Icc.mp hk; congr 1; omega

/-- The right cross double-sum term satisfies `doubleSumRight D = O(alphaD D ^ t)`. -/
theorem doubleSumRight_isBigO {D : ℕ} (hD : 2 ≤ D) :
    (doubleSumRight D) =O[atTop] (fun t : ℕ ↦ (alphaD D) ^ t) := by
  rw [show doubleSumRight D = doubleSumLeft D from funext (doubleSumRight_eq_doubleSumLeft D)]
  exact doubleSumLeft_isBigO hD

/-- The constant double-sum term is bounded above by `t ^ 2 / 4`. -/
theorem doubleSumConst_le (D t : ℕ) : doubleSumConst D t ≤ (t : ℝ) ^ 2 / 4 := by
  rw [doubleSumConst_def]
  calc
    ∑ r ∈ Finset.Icc (D + 1) t, ∑ _k ∈ Finset.Icc 1 (t - r + 1), (1 / 4 : ℝ)
        ≤ ∑ _r ∈ Finset.Icc (D + 1) t, (t : ℝ) * (1 / 4) :=
          Finset.sum_le_sum fun r hr ↦ by
            have hr' := Finset.mem_Icc.mp hr
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)
    _ = ((Finset.Icc (D + 1) t).card : ℝ) * ((t : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) * ((t : ℝ) * (1 / 4)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)) (by positivity)
    _ = (t : ℝ) ^ 2 / 4 := by ring

private lemma doubleSumConst_nonneg (D t : ℕ) : 0 ≤ doubleSumConst D t := by
  rw [doubleSumConst_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by norm_num

/-- The constant double-sum term satisfies `doubleSumConst D = O(t ^ 2)`. -/
theorem doubleSumConst_isBigO (D : ℕ) :
    (doubleSumConst D) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 4 : ℝ) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (doubleSumConst_nonneg D t), Real.norm_of_nonneg (sq_nonneg (t : ℝ))]
  linarith [doubleSumConst_le D t]

/-- The constant double-sum term vanishes upon division by `t * alphaD D ^ t`. -/
theorem tendsto_doubleSumConst_div {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ doubleSumConst D t / ((t : ℝ) * (alphaD D) ^ t)) atTop (nhds 0) := by
  have hαpos : 0 < alphaD D := alphaD_pos hD
  have hhi : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) * ((t : ℝ) * ((alphaD D)⁻¹) ^ t)) atTop (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (inv_nonneg.mpr hαpos.le)
      (inv_lt_one_of_one_lt₀ (one_lt_alphaD hD))).const_mul (1 / 4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun t ↦ div_nonneg (doubleSumConst_nonneg D t)
      (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg hαpos.le t))) (fun t ↦ ?_)
  by_cases ht : t = 0
  · subst ht; simp
  · have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have hαt : 0 < (alphaD D) ^ t := pow_pos hαpos t
    refine le_trans (div_le_div_of_nonneg_right (doubleSumConst_le D t) (mul_pos htpos hαt).le)
      (le_of_eq (by rw [inv_pow]; field_simp [htpos.ne', hαt.ne']))

/-! ### Asymptotics for two excursions of depth greater than `D` -/

private lemma tendsto_doubleSumLeft_div {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ doubleSumLeft D t / ((t : ℝ) * (alphaD D) ^ t)) atTop (nhds 0) := by
  set C : ℝ := coeffD D * alphaD D / ((alphaD D - 1) ^ 2 * (alphaD D) ^ D)
  have hαpos : 0 < alphaD D := alphaD_pos hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun t : ℕ ↦ C / (t : ℝ)) atTop (nhds 0))
    (fun t ↦ div_nonneg (doubleSumLeft_nonneg hD t)
      (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg hαpos.le t))) (fun t ↦ ?_)
  by_cases ht : t = 0
  · subst ht; simp
  · have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have hαt : 0 < (alphaD D) ^ t := pow_pos hαpos t
    refine le_trans (div_le_div_of_nonneg_right (doubleSumLeft_le hD t) (mul_pos htpos hαt).le)
      (le_of_eq (by dsimp only [C]; field_simp [htpos.ne', hαt.ne']))

/-- For any real parameter `a` and `2 ≤ D`, the normalized double-sum estimate
`excursionEstimate a D t / (t * alphaD D ^ t)` converges to `excursionAsymptoticConst D`. -/
theorem tendsto_excursionEstimate_div (a : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ excursionEstimate a D t / ((t : ℝ) * (alphaD D) ^ t)) atTop
      (nhds (excursionAsymptoticConst D)) := by
  have hleft : Tendsto (fun t : ℕ ↦ a * (doubleSumLeft D t / ((t : ℝ) * (alphaD D) ^ t)))
      atTop (nhds 0) := by simpa using (tendsto_doubleSumLeft_div hD).const_mul a
  have hright : Tendsto (fun t : ℕ ↦ a * (doubleSumRight D t / ((t : ℝ) * (alphaD D) ^ t)))
      atTop (nhds 0) := by simp_rw [doubleSumRight_eq_doubleSumLeft]; exact hleft
  have hsum :=
    (((tendsto_doubleSumMain_div hD).add hleft).add hright).add (tendsto_doubleSumConst_div hD)
  rw [add_zero, add_zero, add_zero] at hsum
  exact hsum.congr fun t ↦ by rw [excursionEstimate_def]; ring

/-- For `2 ≤ D`, the normalized count of single-excursion compositions
`|ExcursionComposition t 1 D| / (t * alphaD D ^ t)` converges to `excursionAsymptoticConst D`
as `t → ∞`. -/
theorem tendsto_card_excursionComposition_one {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦ (Fintype.card (ExcursionComposition t 1 D) : ℝ) /
      ((t : ℝ) * (alphaD D) ^ t)) atTop (nhds (excursionAsymptoticConst D)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_excursionEstimate_div (-(1 / 2)) hD) (tendsto_excursionEstimate_div (1 / 2) hD)
    (fun t ↦ div_le_div_of_nonneg_right
      (excursionEstimate_neg_half_le_card_excursionComposition_one hD t)
      (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg (alphaD_pos hD).le t)))
    (fun t ↦ div_le_div_of_nonneg_right
      (card_excursionComposition_one_le_excursionEstimate_half hD t)
      (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg (alphaD_pos hD).le t)))

/-! ### Limit of the asymptotic constant and cumulative growth rates -/

/-- The asymptotic constant `excursionAsymptoticConst D` tends to `0` as `D → ∞`. -/
theorem tendsto_excursionAsymptoticConst_atTop :
    Tendsto excursionAsymptoticConst atTop (nhds 0) := by
  have hhi : Tendsto (fun D : ℕ ↦ (2 : ℝ) * ((2 / 3 : ℝ) ^ D)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (eventually_ge_atTop 2 |>.mono fun D hD ↦ (excursionAsymptoticConst_pos hD).le) ?_
  filter_upwards [eventually_ge_atTop 2] with D hD
  rw [excursionAsymptoticConst_def]
  have hd1 : (coeffD D) ^ 2 ≤ 1 := by nlinarith [coeffD_pos hD, coeffD_lt_one hD]
  have hden_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ D * (1 / 2) := by positivity
  have hden_le : (3 / 2 : ℝ) ^ D * (1 / 2) ≤ (alphaD D) ^ D * (alphaD D - 1) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) (three_div_two_le_alphaD hD) D)
      (by linarith [three_div_two_le_alphaD hD]) (by norm_num) (pow_nonneg (alphaD_pos hD).le D)
  calc
    (coeffD D) ^ 2 / ((alphaD D) ^ D * (alphaD D - 1))
        ≤ 1 / ((alphaD D) ^ D * (alphaD D - 1)) :=
          div_le_div_of_nonneg_right hd1 (lt_of_lt_of_le hden_pos hden_le).le
    _ ≤ 1 / ((3 / 2 : ℝ) ^ D * (1 / 2)) := one_div_le_one_div_of_le hden_pos hden_le
    _ = 2 * (2 / 3 : ℝ) ^ D := by rw [div_pow, div_pow]; field_simp

/-- Closed-form cumulative count of depth-`1` excursion compositions of length up to `t` via the
hockey-stick identity. -/
theorem sum_card_excursionComposition_depth_one (t n : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, Fintype.card (ExcursionComposition j n 1) =
      if n = 0 then t else Nat.choose (t + 1) (2 * n + 1) := by
  simp_rw [card_excursionComposition_depth_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    induction t with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * n + 1)]
    | succ k ih =>
      rw [sum_Icc_succ_top_nat (by omega), ih, add_comm]
      exact (Nat.choose_succ_succ (k + 1) (2 * n)).symm

/-- Cumulative asymptotic growth rate for depth-`1` excursion compositions of length up to `t`. -/
theorem tendsto_sum_card_excursionComposition_depth_one (n : ℕ) :
    Tendsto (fun t : ℕ ↦
      (∑ j ∈ Finset.Icc 1 t, (Fintype.card (ExcursionComposition j n 1) : ℝ)) /
        (t : ℝ) ^ (2 * n + 1)) atTop (nhds (1 / ((2 * n + 1).factorial : ℝ))) := by
  have hcast : ∀ t : ℕ, ∑ j ∈ Finset.Icc 1 t, (Fintype.card (ExcursionComposition j n 1) : ℝ) =
      ((if n = 0 then t else Nat.choose (t + 1) (2 * n + 1) : ℕ) : ℝ) := fun t ↦ by
    rw [← Nat.cast_sum, sum_card_excursionComposition_depth_one]
  simp_rw [hcast]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact tendsto_const_nhds.congr'
      (eventually_ge_atTop 1 |>.mono fun t ht ↦ (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)
  · simp only [hn, ↓reduceIte]
    set m : ℕ := 2 * n + 1
    have h2 : Tendsto (fun t : ℕ ↦ (1 + 1 / (t : ℝ)) ^ m) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (nhds 0))).pow m
    have hmul : Tendsto (fun t : ℕ ↦ ((Nat.choose (t + 1) m : ℝ) / ((t + 1 : ℕ) : ℝ) ^ m) *
        (1 + 1 / (t : ℝ)) ^ m) atTop (nhds (1 / (m.factorial : ℝ))) := by
      simpa using ((tendsto_choose_div_pow m).comp (tendsto_add_atTop_nat 1)).mul h2
    refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun t ht ↦ ?_)
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : (1 + 1 / (t : ℝ)) = ((t + 1 : ℕ) : ℝ) / (t : ℝ) := by push_cast; field_simp [ht0]
    rw [hrat, div_pow]; field_simp [ht0, ht1]

private lemma tendsto_sum_div_mul_pow {a : ℕ → ℝ} {α L : ℝ} (hα : 1 < α)
    (ha : Tendsto (fun t : ℕ ↦ a t / ((t : ℝ) * α ^ t)) atTop (nhds L)) :
    Tendsto (fun t : ℕ ↦ (∑ j ∈ Finset.Icc 1 t, a j) / ((t : ℝ) * α ^ t)) atTop
      (nhds (L * (α / (α - 1)))) := by
  set q : ℝ := α⁻¹; set b : ℕ → ℝ := fun j ↦ a j / ((j : ℝ) * α ^ j)
  have hαpos : 0 < α := lt_trans zero_lt_one hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq0 : 0 ≤ q := inv_nonneg.mpr hαpos.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hα
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hq_ratio : α / (α - 1) = 1 / (1 - q) := by
    change α / (α - 1) = 1 / (1 - α⁻¹); field_simp [hαpos.ne', hα1.ne']
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  set B : ℝ := |L| + 1 + ∑ j ∈ Finset.range N₀, |b j|
  have hB_nn : 0 ≤ B := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hb_bound : ∀ j : ℕ, |b j| ≤ B := fun j ↦ by
    by_cases hj : N₀ ≤ j
    · have hdist : |b j - L| < 1 := by simpa [Real.dist_eq] using hN₀ j hj
      have := abs_sub_abs_le_abs_sub (b j) L
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N₀) ↦ abs_nonneg (b i)
      linarith
    · have := Finset.single_le_sum (fun i _ ↦ abs_nonneg (b i))
        (Finset.mem_range.mpr (by omega : j < N₀))
      have : 0 ≤ |L| + 1 := by positivity
      linarith
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, q ^ k = (1 - q ^ M) / (1 - q) := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; field_simp [h1q.ne']; ring
  rw [hq_ratio, Metric.tendsto_atTop]; intro ε hε
  have hq_lim : Tendsto (fun M : ℕ ↦ (B + |L|) * (q ^ M / (1 - q))) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).div_const (1 - q)).const_mul
      (B + |L|)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 2) (half_pos hε)
  have hM_bound : (B + |L|) * (q ^ M / (1 - q)) < ε / 2 := by
    have h := hM M le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hhead : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range M,
      b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k) atTop
      (nhds (∑ k ∈ Finset.range M, L * 1 * q ^ k)) := by
    refine tendsto_range_sum M fun k _ ↦ ((ha.comp (tendsto_sub_atTop_nat k)).mul ?_).mul
      tendsto_const_nhds
    have h1 : Tendsto (fun t : ℕ ↦ 1 - (k : ℝ) / (t : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun t : ℕ ↦ (k : ℝ) / (t : ℝ)) atTop (nhds 0))
    refine h1.congr' (eventually_ge_atTop (max k 1) |>.mono fun t ht ↦ ?_)
    dsimp only
    rw [Nat.cast_sub (le_trans (le_max_left _ _) ht), sub_div,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ M) 1, fun t ht ↦ ?_⟩
  have hN₁t : N₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hMt : M ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : (∑ j ∈ Finset.Icc 1 t, a j) / ((t : ℝ) * α ^ t) =
      ∑ k ∈ Finset.range t, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_nbij (fun j ↦ t - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; dsimp only at heq; omega)
      (fun k hk ↦ ⟨t - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
        by omega⟩, by dsimp only; have := Finset.mem_range.mp hk; omega⟩)
      fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show t - (t - j) = j by omega]
    change a j / ((t : ℝ) * α ^ t) =
      (a j / ((j : ℝ) * α ^ j)) * ((j : ℝ) / (t : ℝ)) * (α⁻¹) ^ (t - j)
    have hpow : α ^ j * α ^ (t - j) = α ^ t := by rw [← pow_add, Nat.add_sub_cancel' hj'.2]
    rw [inv_pow]; field_simp [ht0, hj0, (pow_pos hαpos j).ne', (pow_pos hαpos t).ne']
    rw [← hpow]; ring
  have htail_err : |∑ k ∈ Finset.Ico M t, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k| ≤
      B * (q ^ M / (1 - q)) := by
    have hsum_Ico : ∑ k ∈ Finset.Ico M t, q ^ k = (q ^ M - q ^ t) / (1 - q) := by
      have h := Finset.sum_range_add_sum_Ico (fun k ↦ q ^ k) hMt
      rw [hgeom M, hgeom t] at h
      linarith [show (1 - q ^ t) / (1 - q) - (1 - q ^ M) / (1 - q) =
        (q ^ M - q ^ t) / (1 - q) by ring]
    calc
      |∑ k ∈ Finset.Ico M t, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k|
          ≤ ∑ k ∈ Finset.Ico M t, |b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico M t, B * q ^ k := Finset.sum_le_sum fun k _ ↦ by
            have hrat_nn : 0 ≤ ((t - k : ℕ) : ℝ) / (t : ℝ) :=
              div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hrat_le : ((t - k : ℕ) : ℝ) / (t : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (Nat.sub_le t k))
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0 k), abs_of_nonneg hrat_nn]
            have h1 : |b (t - k)| * (((t - k : ℕ) : ℝ) / (t : ℝ)) ≤ B := by
              simpa using mul_le_mul (hb_bound _) hrat_le hrat_nn hB_nn
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 k)
      _ = B * ((q ^ M - q ^ t) / (1 - q)) := by rw [← Finset.mul_sum, hsum_Ico]
      _ ≤ B * (q ^ M / (1 - q)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq0 t)) h1q.le) hB_nn
  have htarget : L * (1 / (1 - q)) = (∑ k ∈ Finset.range M, L * 1 * q ^ k) +
      L * (q ^ M / (1 - q)) := by
    simp only [mul_one, ← Finset.mul_sum, hgeom]; field_simp [h1q.ne']; ring
  have hhead_err : |(∑ k ∈ Finset.range M, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k) -
      ∑ k ∈ Finset.range M, L * 1 * q ^ k| < ε / 2 := by simpa [Real.dist_eq] using hN₁ t hN₁t
  rw [Real.dist_eq, hrew, ← Finset.sum_range_add_sum_Ico _ hMt, htarget]
  set H := ∑ k ∈ Finset.range M, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k
  set T := ∑ k ∈ Finset.Ico M t, b (t - k) * (((t - k : ℕ) : ℝ) / (t : ℝ)) * q ^ k
  set H₀ := ∑ k ∈ Finset.range M, L * 1 * q ^ k
  rw [show H + T - (H₀ + L * (q ^ M / (1 - q))) = (H - H₀) + (T - L * (q ^ M / (1 - q))) by ring]
  have hrem_abs : |L * (q ^ M / (1 - q))| = |L| * (q ^ M / (1 - q)) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hq0 M) h1q.le)]
  linarith [abs_add_le (H - H₀) (T - L * (q ^ M / (1 - q))), abs_sub T (L * (q ^ M / (1 - q)))]

/-- Cumulative asymptotic growth rate for single-excursion compositions of depth greater than
`D ≥ 2` and length up to `t`. -/
theorem tendsto_sum_card_excursionComposition_one {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (fun t : ℕ ↦
      (∑ j ∈ Finset.Icc 1 t, (Fintype.card (ExcursionComposition j 1 D) : ℝ)) /
        ((t : ℝ) * (alphaD D) ^ t)) atTop
      (nhds (excursionAsymptoticConst D * (alphaD D / (alphaD D - 1)))) :=
  tendsto_sum_div_mul_pow (one_lt_alphaD hD) (tendsto_card_excursionComposition_one hD)

end Papers.arxiv_2402_10437
