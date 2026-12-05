module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.L1EstAux
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired Bernstein Tails and Light-Branch Bias Bounds for `ℓ₁` Estimation

This module completes Section 3.4 of Trinh and Yu (`arXiv:2403.09033`, Lemma 7, `main.tex:655-663`):

- **Per-symbol bias analysis** (`abs_l1SplitSym_bias_le`): establishes the uniform bias bound for
  the smooth 3-branch estimator `l1SplitSym` across all `ε ∈ (0, 1)`, combining 2D Chebyshev
  estimation in the light regime, 1D paired U-statistic estimation with scale-invariant
  Cauchy–Schwarz truncation tails in the heavy-close regime, and plug-in estimation in the
  heavy-far regime;
- **Sublinear `ℓ₁` upper bound** (`lemma7_l1_upper`): for `k ≥ 2 ^ 3200`, `α = 1 / 8`,
  `γ = 2 ^ 60`, and every `ε ∈ (0, 1)`, `l1DistanceEstimator k N` with
  `N = ⌈(γ / ε²) * (k / log k)⌉` achieves `|E(x, y) - ‖P₁ - P₂‖₁| < ε` with failure probability
  `≤ exp (-k ^ α)`;
- **Combined Lemma 7** (`lemma7_l1_estimation`): packages `lemma7_l1_upper` and `lemma7_l1_lower`.
-/

open scoped BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Weighted Cauchy–Schwarz, empirical moments, and paired Bernstein tails -/

theorem weighted_cauchy_schwarz {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i : ι, w i * |f i * g i| ≤
      Real.sqrt (∑ i : ι, w i * (f i) ^ 2) * Real.sqrt (∑ i : ι, w i * (g i) ^ 2) := by
  have h1 : ∀ i : ι, w i * |f i * g i| =
      (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) := fun i => by
    rw [abs_mul]
    calc w i * (|f i| * |g i|) = (Real.sqrt (w i) * Real.sqrt (w i)) * (|f i| * |g i|) := by
          rw [Real.mul_self_sqrt (hw i)]
      _ = (Real.sqrt (w i) * |f i|) * (Real.sqrt (w i) * |g i|) := by ring
  have h2 : ∀ i : ι, (Real.sqrt (w i) * |f i|) ^ 2 = w i * (f i) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have h3 : ∀ i : ι, (Real.sqrt (w i) * |g i|) ^ 2 = w i * (g i) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : ι => Real.sqrt (w i) * |f i|) (fun i : ι => Real.sqrt (w i) * |g i|)
  simp_rw [← h1, h2, h3] at hcs
  have hnn1 : 0 ≤ ∑ i : ι, w i * (f i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ i : ι, w i * (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  rw [← Real.sqrt_mul hnn1]
  exact Real.le_sqrt_of_sq_le hcs

theorem paired_cauchy_schwarz {α : Type*} [Fintype α] {M : ℕ}
    (P Q : PMF α) (f g : (Fin M → α) → (Fin M → α) → ℝ) :
    ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal * |f x y * g x y| ≤
      Real.sqrt (∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * (f x y) ^ 2) *
      Real.sqrt (∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * (g x y) ^ 2) := by
  have h1 := weighted_cauchy_schwarz
    (w := fun xy : (Fin M → α) × (Fin M → α) => (iid P M xy.1).toReal * (iid Q M xy.2).toReal)
    (f := fun xy => f xy.1 xy.2) (g := fun xy => g xy.1 xy.2)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simpa only [Fintype.sum_prod_type] using h1

theorem sum_paired_iid_factor {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (P Q : PMF α) (a : α) (f g : ℕ → ℝ) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          (f (occurrenceCount x a) * g (occurrenceCount y a)) =
      (∑ r ∈ Finset.range (M + 1), binomialProb M r (P a).toReal * f r) *
      (∑ s ∈ Finset.range (M + 1), binomialProb M s (Q a).toReal * g s) := by
  have h1 : ∀ x : Fin M → α,
      ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
          (f (occurrenceCount x a) * g (occurrenceCount y a)) =
        ((iid P M x).toReal * f (occurrenceCount x a)) *
          ∑ y : Fin M → α, (iid Q M y).toReal * g (occurrenceCount y a) := fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_mul, sum_iid_mul_fn_occurrenceCount P a M f,
    sum_iid_mul_fn_occurrenceCount Q a M g]

theorem sum_paired_iid_left {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (P Q : PMF α) (a : α) (f : ℕ → ℝ) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * f (occurrenceCount x a) =
      ∑ r ∈ Finset.range (M + 1), binomialProb M r (P a).toReal * f r := by
  have h := sum_paired_iid_factor (M := M) P Q a f (fun _ => 1)
  simp only [mul_one, sum_binomialProb_eq_one] at h
  exact h

theorem sum_paired_iid_right {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (P Q : PMF α) (a : α) (g : ℕ → ℝ) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * g (occurrenceCount y a) =
      ∑ s ∈ Finset.range (M + 1), binomialProb M s (Q a).toReal * g s := by
  have h := sum_paired_iid_factor (M := M) P Q a (fun _ => 1) g
  simp only [one_mul, mul_one, sum_binomialProb_eq_one] at h
  exact h

theorem sum_paired_iid_emp_mean {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 1 ≤ M) (P Q : PMF α) (a : α) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          (((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) =
      (P a).toReal - (Q a).toReal := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsplit : ∀ x y : Fin M → α,
      (iid P M x).toReal * (iid Q M y).toReal *
        (((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) =
      (iid P M x).toReal * (iid Q M y).toReal * ((occurrenceCount x a : ℝ) / (M : ℝ)) -
      (iid P M x).toReal * (iid Q M y).toReal * ((occurrenceCount y a : ℝ) / (M : ℝ)) :=
    fun _ _ => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [sum_paired_iid_left P Q a (f := fun r => (r : ℝ) / (M : ℝ)),
    sum_paired_iid_right P Q a (g := fun s => (s : ℝ) / (M : ℝ))]
  have hmP : ∑ r ∈ Finset.range (M + 1), binomialProb M r (P a).toReal * ((r : ℝ) / (M : ℝ)) =
      (P a).toReal := by
    have h1 : ∀ r, binomialProb M r (P a).toReal * ((r : ℝ) / (M : ℝ)) =
        (binomialProb M r (P a).toReal * (r : ℝ)) / (M : ℝ) := fun _ => by ring
    simp_rw [h1, ← Finset.sum_div, binomialProb_mean]
    field_simp [hMpos.ne']
  have hmQ : ∑ s ∈ Finset.range (M + 1), binomialProb M s (Q a).toReal * ((s : ℝ) / (M : ℝ)) =
      (Q a).toReal := by
    have h1 : ∀ s, binomialProb M s (Q a).toReal * ((s : ℝ) / (M : ℝ)) =
        (binomialProb M s (Q a).toReal * (s : ℝ)) / (M : ℝ) := fun _ => by ring
    simp_rw [h1, ← Finset.sum_div, binomialProb_mean]
    field_simp [hMpos.ne']
  rw [hmP, hmQ]

private lemma pmf_toReal_pair_bounds {α : Type*} (P Q : PMF α) (a : α) :
    0 ≤ (P a).toReal ∧ (P a).toReal ≤ 1 ∧ 0 ≤ (Q a).toReal ∧ (Q a).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a),
    ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one Q a)⟩

theorem sum_paired_iid_emp_var_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 1 ≤ M) (P Q : PMF α) (a : α) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          ((((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) -
            ((P a).toReal - (Q a).toReal)) ^ 2 ≤
      ((P a).toReal + (Q a).toReal) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set p := (P a).toReal
  set q := (Q a).toReal
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  have hexp : ∀ x y : Fin M → α,
      (iid P M x).toReal * (iid Q M y).toReal *
        ((((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) - (p - q)) ^ 2 =
      (iid P M x).toReal * (iid Q M y).toReal *
        (((occurrenceCount x a : ℝ) - (M : ℝ) * p) ^ 2 / (M : ℝ) ^ 2) +
      (iid P M x).toReal * (iid Q M y).toReal *
        (((occurrenceCount y a : ℝ) - (M : ℝ) * q) ^ 2 / (M : ℝ) ^ 2) -
      2 * ((iid P M x).toReal * (iid Q M y).toReal *
        ((((occurrenceCount x a : ℝ) - (M : ℝ) * p) / (M : ℝ)) *
          (((occurrenceCount y a : ℝ) - (M : ℝ) * q) / (M : ℝ)))) := fun x y => by
    field_simp [hMpos.ne']; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_paired_iid_left P Q a (f := fun r => ((r : ℝ) - (M : ℝ) * p) ^ 2 / (M : ℝ) ^ 2),
    sum_paired_iid_right P Q a (g := fun s => ((s : ℝ) - (M : ℝ) * q) ^ 2 / (M : ℝ) ^ 2),
    sum_paired_iid_factor P Q a (f := fun r => ((r : ℝ) - (M : ℝ) * p) / (M : ℝ))
      (g := fun s => ((s : ℝ) - (M : ℝ) * q) / (M : ℝ))]
  have hmean0 : ∀ (R : PMF α),
      ∑ r ∈ Finset.range (M + 1), binomialProb M r (R a).toReal *
        (((r : ℝ) - (M : ℝ) * (R a).toReal) / (M : ℝ)) = 0 := fun R => by
    have h1 : ∀ r, binomialProb M r (R a).toReal * (((r : ℝ) - (M : ℝ) * (R a).toReal) / (M : ℝ)) =
        (binomialProb M r (R a).toReal * (r : ℝ) -
          binomialProb M r (R a).toReal * ((M : ℝ) * (R a).toReal)) / (M : ℝ) := fun _ => by ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, binomialProb_mean,
      sum_binomialProb_eq_one, one_mul, sub_self, zero_div]
  have hvar : ∀ (R : PMF α),
      ∑ r ∈ Finset.range (M + 1), binomialProb M r (R a).toReal *
        (((r : ℝ) - (M : ℝ) * (R a).toReal) ^ 2 / (M : ℝ) ^ 2) =
        (R a).toReal * (1 - (R a).toReal) / (M : ℝ) := fun R => by
    have h1 : ∀ r, binomialProb M r (R a).toReal *
          (((r : ℝ) - (M : ℝ) * (R a).toReal) ^ 2 / (M : ℝ) ^ 2) =
        (binomialProb M r (R a).toReal * ((r : ℝ) - (M : ℝ) * (R a).toReal) ^ 2) / (M : ℝ) ^ 2 :=
      fun _ => by ring
    simp_rw [h1, ← Finset.sum_div, binomialProb_central_sq]
    field_simp [hMpos.ne']
  rw [hvar P, hvar Q, hmean0 P]
  have hle : p * (1 - p) + q * (1 - q) ≤ p + q := by nlinarith
  calc p * (1 - p) / (M : ℝ) + q * (1 - q) / (M : ℝ) - 2 * (0 * _)
      = (p * (1 - p) + q * (1 - q)) / (M : ℝ) := by ring
    _ ≤ (p + q) / (M : ℝ) := div_le_div_of_nonneg_right hle hMpos.le

theorem abs_sum_paired_iid_emp_sub_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 1 ≤ M) (P Q : PMF α) (a : α) :
    abs ((∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          (|(pairedPosCount x y a : ℝ) - (pairedNegCount x y a : ℝ)| / (M : ℝ))) -
      |(P a).toReal - (Q a).toReal|) ≤
      Real.sqrt (((P a).toReal + (Q a).toReal) / (M : ℝ)) := by
  set p := (P a).toReal
  set q := (Q a).toReal
  have htot : ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal = 1 := by
    simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
  have hrew : (∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          (|(pairedPosCount x y a : ℝ) - (pairedNegCount x y a : ℝ)| / (M : ℝ))) - |p - q| =
      ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
        (|((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)| - |p - q|) := by
    have h1 : |p - q| = ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * |p - q| := by
      simp_rw [← Finset.sum_mul, htot, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pairedPosCount_sub_pairedNegCount, abs_div,
      abs_of_pos (Nat.cast_pos.mpr hM : (0 : ℝ) < M)]
    ring
  rw [hrew]
  calc |∑ x : Fin M → α, ∑ y : Fin M → α, _|
      ≤ ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
          |((((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) - (p -
            q)) * 1| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          mul_one]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ ≤ Real.sqrt (∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
            ((((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) - (p - q)) ^ 2) *
          Real.sqrt (∑ x : Fin M → α, ∑ y : Fin M → α,
            (iid P M x).toReal * (iid Q M y).toReal * (1 : ℝ) ^ 2) :=
        paired_cauchy_schwarz P Q _ _
    _ ≤ Real.sqrt ((p + q) / (M : ℝ)) * Real.sqrt 1 := by
        have h1 : ∑ x : Fin M → α, ∑ y : Fin M → α,
            (iid P M x).toReal * (iid Q M y).toReal * (1 : ℝ) ^ 2 = 1 := by
          simp_rw [one_pow, mul_one]; exact htot
        rw [h1]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sum_paired_iid_emp_var_le hM P Q a))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt ((p + q) / (M : ℝ)) := by rw [Real.sqrt_one, mul_one]

theorem abs_sum_paired_iid_emp_sub_far_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 1 ≤ M) (P Q : PMF α) (a : α) {δ : ℝ} (hδ : 0 < δ)
    (hfar : δ ≤ |(P a).toReal - (Q a).toReal|) :
    abs ((∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal *
          (|(pairedPosCount x y a : ℝ) - (pairedNegCount x y a : ℝ)| / (M : ℝ))) -
      |(P a).toReal - (Q a).toReal|) ≤
      2 * Real.sqrt (((P a).toReal + (Q a).toReal) / (M : ℝ)) *
        Real.sqrt (∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
          (if δ ≤ |(((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) -
              ((P a).toReal - (Q a).toReal)| then (1 : ℝ) else 0)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set p := (P a).toReal
  set q := (Q a).toReal
  set Z : (Fin M → α) → (Fin M → α) → ℝ :=
    fun x y => ((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)
  have hZabs : ∀ x y, |(pairedPosCount x y a : ℝ) - (pairedNegCount x y a : ℝ)| / (M : ℝ) =
      |Z x y| := fun x y => by
    rw [pairedPosCount_sub_pairedNegCount, ← abs_of_pos hMpos, ← abs_div]
  simp_rw [hZabs]
  have hmean := sum_paired_iid_emp_mean hM P Q a
  have hge : |p - q| ≤ ∑ x : Fin M → α, ∑ y : Fin M → α,
      (iid P M x).toReal * (iid Q M y).toReal * |Z x y| := by
    rw [← hmean]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have htot : ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal = 1 := by
    simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
  have hsub_ub : (∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * |Z x y|) - |p - q| ≤
      2 * ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
        |(Z x y - (p - q)) * (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)| := by
    rcases le_total 0 (p - q) with hpq | hpq
    · conv_lhs => rw [abs_of_nonneg hpq, ← hmean]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_sub]
      have hrew : 2 * ((iid P M x).toReal * (iid Q M y).toReal *
          |(Z x y - (p - q)) * (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)|) =
          (iid P M x).toReal * (iid Q M y).toReal *
          (2 * |(Z x y - (p - q)) * (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)|) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      change |Z x y| - Z x y ≤ _
      rw [abs_of_nonneg hpq] at hfar
      by_cases hZ : 0 ≤ Z x y
      · rw [abs_of_nonneg hZ, sub_self]; positivity
      · push Not at hZ
        have hbig : δ ≤ |Z x y - (p - q)| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        simp only [hbig, ↓reduceIte, mul_one]
        rw [abs_of_nonpos (by linarith : Z x y ≤ 0),
          abs_of_nonpos (by linarith : Z x y - (p - q) ≤ 0)]
        linarith
    · conv_lhs => rw [abs_of_nonpos hpq, ← hmean]
      rw [sub_neg_eq_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      have hrew : 2 * ((iid P M x).toReal * (iid Q M y).toReal *
          |(Z x y - (p - q)) * (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)|) =
          (iid P M x).toReal * (iid Q M y).toReal *
          (2 * |(Z x y - (p - q)) * (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)|) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      change |Z x y| + Z x y ≤ _
      rw [abs_of_nonpos hpq] at hfar
      by_cases hZ : Z x y ≤ 0
      · rw [abs_of_nonpos hZ, neg_add_cancel]; positivity
      · push Not at hZ
        have hbig : δ ≤ |Z x y - (p - q)| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        simp only [hbig, ↓reduceIte, mul_one]
        rw [abs_of_pos hZ, abs_of_nonneg (by linarith : 0 ≤ Z x y - (p - q))]
        linarith
  refine hsub_ub.trans ?_
  have hcs := paired_cauchy_schwarz P Q (fun x y => Z x y - (p - q))
    (fun x y => if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0)
  have hite_sq : ∀ x y, (if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0) ^ 2 =
      if δ ≤ |Z x y - (p - q)| then (1 : ℝ) else 0 := fun x y => by split_ifs <;> norm_num
  simp_rw [hite_sq] at hcs
  calc 2 * _ ≤ 2 * (Real.sqrt _ * Real.sqrt _) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 2 * Real.sqrt _ * Real.sqrt _ := (mul_assoc _ _ _).symm
    _ ≤ 2 * Real.sqrt ((p + q) / (M : ℝ)) * Real.sqrt _ := by
        gcongr; exact sum_paired_iid_emp_var_le hM P Q a

private lemma paired_iid_union_bound {α : Type*} [Fintype α] (M : ℕ) (P Q : PMF α)
    (E : (Fin M → α) → (Fin M → α) → Prop) (A : (Fin M → α) → Prop) (B : (Fin M → α) → Prop)
    [∀ x y, Decidable (E x y)] [DecidablePred A] [DecidablePred B]
    (himp : ∀ x y, ¬ A x → ¬ B y → ¬ E x y) :
    ∑ x : Fin M → α, ∑ y : Fin M → α,
        (iid P M x).toReal * (iid Q M y).toReal * (if E x y then (1 : ℝ) else 0) ≤
      (∑ x : Fin M → α, ∑ y : Fin M → α,
          (iid P M x).toReal * (iid Q M y).toReal * (if A x then (1 : ℝ) else 0)) +
      (∑ x : Fin M → α, ∑ y : Fin M → α,
          (iid P M x).toReal * (iid Q M y).toReal * (if B y then (1 : ℝ) else 0)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  by_cases hA : A x <;> by_cases hB : B y
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · simp [hA, hB, himp x y hA hB]

theorem paired_bernstein_diff_tail_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 1 ≤ M) (P Q : PMF α) (a : α) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
        (if δ ≤ |(((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) -
            ((P a).toReal - (Q a).toReal)| then (1 : ℝ) else 0) ≤
      4 * Real.exp (-(M : ℝ) * (δ / 2) ^ 2 / (8 * ((P a).toReal + (Q a).toReal + δ / 2))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  set p := (P a).toReal
  set q := (Q a).toReal
  have hunion := paired_iid_union_bound M P Q
    (fun x y => δ ≤ |(((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) - (p - q)|)
    (fun x => (M : ℝ) * (δ / 2) ≤ |(occurrenceCount x a : ℝ) - (M : ℝ) * p|)
    (fun y => (M : ℝ) * (δ / 2) ≤ |(occurrenceCount y a : ℝ) - (M : ℝ) * q|)
    (fun x y h1 h2 => by
      have h1' := not_le.mp h1; have h2' := not_le.mp h2
      rw [not_le]
      have hrew : (((occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ)) / (M : ℝ)) - (p - q) =
          (((occurrenceCount x a : ℝ) - (M : ℝ) * p) -
            ((occurrenceCount y a : ℝ) - (M : ℝ) * q)) / (M : ℝ) := by
              field_simp [hMpos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]
      have htri := abs_sub ((occurrenceCount x a : ℝ) - (M : ℝ) * p)
        ((occurrenceCount y a : ℝ) - (M : ℝ) * q)
      linarith)
  rw [sum_paired_iid_left P Q a
      (f := fun r => if (M : ℝ) * (δ / 2) ≤ |(r : ℝ) - (M : ℝ) * p| then (1 : ℝ) else 0),
    sum_paired_iid_right P Q a
      (g := fun s => if (M : ℝ) * (δ / 2) ≤ |(s : ℝ) - (M : ℝ) * q| then (1 : ℝ) else 0)] at hunion
  have hP : ∑ r ∈ Finset.range (M + 1), binomialProb M r p *
        (if (M : ℝ) * (δ / 2) ≤ |(r : ℝ) - (M : ℝ) * p| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(M : ℝ) * (δ / 2) ^ 2 / (8 * (p + q + δ / 2))) :=
    (binomialProb_abs_sub_ge_le M hp0 hp1 (half_pos hδ)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simp only [neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
          (by norm_num))
  have hQ : ∑ s ∈ Finset.range (M + 1), binomialProb M s q *
        (if (M : ℝ) * (δ / 2) ≤ |(s : ℝ) - (M : ℝ) * q| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(M : ℝ) * (δ / 2) ^ 2 / (8 * (p + q + δ / 2))) :=
    (binomialProb_abs_sub_ge_le M hq0 hq1 (half_pos hδ)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simp only [neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
          (by norm_num))
  linarith

theorem paired_bernstein_sum_upper_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (P Q : PMF α) (a : α) (hpq : 0 < (P a).toReal + (Q a).toReal) :
    ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
        (if 8 * (M : ℝ) * ((P a).toReal + (Q a).toReal) ≤
            (occurrenceCount x a : ℝ) + (occurrenceCount y a : ℝ) then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(M : ℝ) * ((P a).toReal + (Q a).toReal) / 3) := by
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  set p := (P a).toReal
  set q := (Q a).toReal
  set δ : ℝ := (7 / 2 : ℝ) * (p + q)
  have hδ : 0 < δ := by positivity
  have hunion := paired_iid_union_bound M P Q
    (fun x y => 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x a : ℝ) + (occurrenceCount y a : ℝ))
    (fun x => (M : ℝ) * δ ≤ (occurrenceCount x a : ℝ) - (M : ℝ) * p)
    (fun y => (M : ℝ) * δ ≤ (occurrenceCount y a : ℝ) - (M : ℝ) * q)
    (fun x y h1 h2 => by
      have h1' := not_le.mp h1; have h2' := not_le.mp h2
      dsimp only [δ] at h1' h2'; linarith)
  rw [sum_paired_iid_left P Q a
      (f := fun r => if (M : ℝ) * δ ≤ (r : ℝ) - (M : ℝ) * p then (1 : ℝ) else 0),
    sum_paired_iid_right P Q a
      (g := fun s => if (M : ℝ) * δ ≤ (s : ℝ) - (M : ℝ) * q then (1 : ℝ) else 0)] at hunion
  have hexp_cmp : ∀ t : ℝ, 0 ≤ t → t ≤ p + q →
      -(M : ℝ) * δ ^ 2 / (8 * (t + δ)) ≤ -(M : ℝ) * (p + q) / 3 := fun t _ ht => by
    rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
    calc (M : ℝ) * (p + q) / 3
        ≤ (M : ℝ) * δ ^ 2 / (8 * ((p + q) + δ)) := by
          dsimp only [δ]
          have h1 : (p + q) / 3 ≤
            ((7 / 2 : ℝ) * (p + q)) ^ 2 / (8 * ((p + q) + (7 / 2 : ℝ) * (p + q))) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
          linarith [show (M : ℝ) * ((p + q) / 3) = (M : ℝ) * (p + q) / 3 by ring,
            show (M : ℝ) * (((7 / 2 : ℝ) * (p + q)) ^ 2 / (8 * (p + q + (7 / 2 : ℝ) * (p + q)))) =
              (M : ℝ) * ((7 / 2 : ℝ) * (p + q)) ^ 2 / (8 * (p + q + (7 / 2 : ℝ) * (p + q))) by ring]
      _ ≤ (M : ℝ) * δ ^ 2 / (8 * (t + δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hP := (binomialProb_sub_ge_le M hp0 hp1 hδ).trans
    (Real.exp_le_exp.mpr (hexp_cmp p hp0 (by linarith)))
  have hQ := (binomialProb_sub_ge_le M hq0 hq1 hδ).trans
    (Real.exp_le_exp.mpr (hexp_cmp q hq0 (by linarith)))
  linarith

theorem paired_bernstein_sum_lower_le {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (P Q : PMF α) (a : α) (hpq : 0 < (P a).toReal + (Q a).toReal) :
    ∑ x : Fin M → α, ∑ y : Fin M → α, (iid P M x).toReal * (iid Q M y).toReal *
        (if (occurrenceCount x a : ℝ) + (occurrenceCount y a : ℝ) ≤
            (M : ℝ) * ((P a).toReal + (Q a).toReal) / 4 then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(M : ℝ) * ((P a).toReal + (Q a).toReal) / 80) := by
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  set p := (P a).toReal
  set q := (Q a).toReal
  set δ : ℝ := (3 / 8 : ℝ) * (p + q)
  have hδ : 0 < δ := by positivity
  have hunion := paired_iid_union_bound M P Q
    (fun x y => (occurrenceCount x a : ℝ) + (occurrenceCount y a : ℝ) ≤ (M : ℝ) * (p + q) / 4)
    (fun x => (M : ℝ) * δ ≤ (M : ℝ) * p - (occurrenceCount x a : ℝ))
    (fun y => (M : ℝ) * δ ≤ (M : ℝ) * q - (occurrenceCount y a : ℝ))
    (fun x y h1 h2 => by
      have h1' := not_le.mp h1; have h2' := not_le.mp h2
      dsimp only [δ] at h1' h2'; linarith)
  rw [sum_paired_iid_left P Q a
      (f := fun r => if (M : ℝ) * δ ≤ (M : ℝ) * p - (r : ℝ) then (1 : ℝ) else 0),
    sum_paired_iid_right P Q a
      (g := fun s => if (M : ℝ) * δ ≤ (M : ℝ) * q - (s : ℝ) then (1 : ℝ) else 0)] at hunion
  have hexp_cmp : ∀ t : ℝ, 0 ≤ t → t ≤ p + q →
      -(M : ℝ) * δ ^ 2 / (8 * (t + δ)) ≤ -(M : ℝ) * (p + q) / 80 := fun t _ ht => by
    rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
    calc (M : ℝ) * (p + q) / 80
        ≤ (M : ℝ) * δ ^ 2 / (8 * ((p + q) + δ)) := by
          dsimp only [δ]
          have h1 : (p + q) / 80 ≤
            ((3 / 8 : ℝ) * (p + q)) ^ 2 / (8 * ((p + q) + (3 / 8 : ℝ) * (p + q))) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
          linarith [show (M : ℝ) * ((p + q) / 80) = (M : ℝ) * (p + q) / 80 by ring,
            show (M : ℝ) * (((3 / 8 : ℝ) * (p + q)) ^ 2 / (8 * (p + q + (3 / 8 : ℝ) * (p + q)))) =
              (M : ℝ) * ((3 / 8 : ℝ) * (p + q)) ^ 2 / (8 * (p + q + (3 / 8 : ℝ) * (p + q))) by ring]
      _ ≤ (M : ℝ) * δ ^ 2 / (8 * (t + δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hP := (binomialProb_sub_le_le M hp0 hp1 hδ).trans
    (Real.exp_le_exp.mpr (hexp_cmp p hp0 (by linarith)))
  have hQ := (binomialProb_sub_le_le M hq0 hq1 hδ).trans
    (Real.exp_le_exp.mpr (hexp_cmp q hq0 (by linarith)))
  linarith

/-! ### Part 2: Branch-by-branch second-half bias bounds -/

theorem exp_neg_mul_log_le_zpow {k : ℕ} (hk : 2 ≤ k) {c : ℝ} {n : ℕ}
    (hcn : (n : ℝ) ≤ c) : Real.exp (-c * Real.log (k : ℝ)) ≤ (k : ℝ) ^ (-(n : ℤ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  calc Real.exp (-c * Real.log (k : ℝ))
      ≤ Real.exp (-(n : ℝ) * Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (k : ℝ) ^ (-(n : ℝ)) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    _ = (k : ℝ) ^ (-(n : ℤ)) := by rw [← Real.rpow_intCast]; norm_cast

private lemma l1_light_gate_ind_le {M : ℕ} {b : ℝ} (hMpos : (0 : ℝ) < M) (hb : 0 < b)
    (r₂ s₂ : ℕ) :
    1 - l1GateLight M b r₂ s₂ ≤
      (if Nat.floor (2 * (M : ℝ) * b) < r₂ then (1 : ℝ) else 0) +
        (if Nat.floor (2 * (M : ℝ) * b) < s₂ then (1 : ℝ) else 0) := by
  set R : ℕ := Nat.floor (2 * (M : ℝ) * b)
  have hR_le : (R : ℝ) ≤ 2 * (M : ℝ) * b := Nat.floor_le (by positivity)
  have h1 := l1Ramp_bounds ((r₂ : ℝ) / (M : ℝ) / (4 * b))
  have h2 := l1Ramp_bounds ((s₂ : ℝ) / (M : ℝ) / (4 * b))
  have hg0 : 0 ≤ l1GateLight M b r₂ s₂ := by rw [l1GateLight_eq]; exact mul_nonneg h1.1 h2.1
  by_cases hr : R < r₂
  · simp only [hr, ↓reduceIte]; split_ifs <;> linarith only [hg0]
  · by_cases hs : R < s₂
    · simp only [hr, hs, ↓reduceIte]; linarith only [hg0]
    · push Not at hr hs
      have hr_le : (r₂ : ℝ) / (M : ℝ) / (4 * b) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity), div_le_iff₀ hMpos]
        have : (r₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
        linarith only [this, hR_le]
      have hs_le : (s₂ : ℝ) / (M : ℝ) / (4 * b) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity), div_le_iff₀ hMpos]
        have : (s₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
        linarith only [this, hR_le]
      have hg1 : l1GateLight M b r₂ s₂ = 1 := by
        rw [l1GateLight_eq, l1Ramp_eq_one hr_le, l1Ramp_eq_one hs_le, mul_one]
      rw [hg1, sub_self]; positivity

private lemma l1_light_branch_poly_tail {k M L : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (P Q : PMF (Fin k)) (a : Fin k) (hpq : (P a).toReal + (Q a).toReal ≤ b / 2) :
    ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          |l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)|) ≤
      b * (k : ℝ) ^ (-500 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  set p := (P a).toReal
  set q := (Q a).toReal
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  have hpb : p / b ≤ 1 := (div_le_one hb).mpr (by linarith only [hpq, hq0, hb])
  have hqb : q / b ≤ 1 := (div_le_one hb).mpr (by linarith only [hpq, hp0, hb])
  set R : ℕ := Nat.floor (2 * (M : ℝ) * b)
  have hR_ge : 2 * (M : ℝ) * b - 1 ≤ (R : ℝ) := (Nat.sub_one_lt_floor _).le
  have h2LR : 2 * L ≤ R := by
    have : 2 * (L : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge, hMb, hlog, hL]
    exact_mod_cast this
  have htail_exp : ∀ j ≤ 2 * L, ∀ t : ℝ, 0 ≤ t → t ≤ b / 2 →
      Real.exp (2 * (M : ℝ) * t - ((R - j : ℕ) : ℝ)) ≤ (k : ℝ) ^ (-1000 : ℤ) := by
    intro j hj t _ ht
    have hsub : ((R - j : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
    rw [hsub]
    have hj_le : (j : ℝ) ≤ Real.log (k : ℝ) / 400 := by
      have : (j : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hj
      linarith only [this, hL]
    have h1 : 2 * (M : ℝ) * t - ((R : ℝ) - (j : ℝ)) ≤ -1000 * Real.log (k : ℝ) := by
      have hMt : 2 * (M : ℝ) * t ≤ (M : ℝ) * b := by
        have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (M : ℝ))
        linarith only [this]
      linarith only [hMt, hR_ge, hj_le, hMb, hlog]
    exact (Real.exp_le_exp.mpr h1).trans (exp_neg_mul_log_le_zpow hk (n := 1000) le_rfl)
  have hpt : ∀ x₂ y₂ : Fin M → Fin k,
      (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
        |l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)| ≤
      b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
        (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
          (((if R < occurrenceCount x₂ a then fallingEst M i (occurrenceCount x₂ a) else 0) *
              fallingEst M j (occurrenceCount y₂ a)) +
            (fallingEst M i (occurrenceCount x₂ a) *
              (if R < occurrenceCount y₂ a then fallingEst M j (occurrenceCount y₂ a) else 0)))
                := by
    intro x₂ y₂
    have hg_le := l1_light_gate_ind_le hMpos hb (occurrenceCount x₂ a) (occurrenceCount y₂ a)
    have hpoly_abs : |l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)| ≤
        b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
            fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a) := by
      rw [l1PolyLight_eq, abs_mul, abs_of_pos hb]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_))) hb.le
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hb _),
        abs_of_nonneg (fallingEst_nonneg _ _ _), abs_of_nonneg (fallingEst_nonneg _ _ _)]
    refine (mul_le_mul hg_le hpoly_abs (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_comm _ (b * _), mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hsum_step : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          |l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)|) ≤
      b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
        (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
          ((∑ r ∈ Finset.range (M + 1), binomialProb M r p *
              (if R < r then fallingEst M i r else 0)) *
            (∑ s ∈ Finset.range (M + 1), binomialProb M s q * fallingEst M j s) +
          (∑ r ∈ Finset.range (M + 1), binomialProb M r p * fallingEst M i r) *
            (∑ s ∈ Finset.range (M + 1), binomialProb M s q *
              (if R < s then fallingEst M j s else 0))) := by
    refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
      mul_le_mul_of_nonneg_left (hpt x₂ y₂)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq ?_
    have hpull : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
            (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
              (((if R < occurrenceCount x₂ a then fallingEst M i (occurrenceCount x₂ a) else 0) *
                  fallingEst M j (occurrenceCount y₂ a)) +
                (fallingEst M i (occurrenceCount x₂ a) *
                  (if R < occurrenceCount y₂ a then
                    fallingEst M j (occurrenceCount y₂ a) else 0)))) =
        b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
                ((if R < occurrenceCount x₂ a then fallingEst M i (occurrenceCount x₂ a) else 0) *
                  fallingEst M j (occurrenceCount y₂ a)) +
              (iid P M x₂).toReal * (iid Q M y₂).toReal *
                (fallingEst M i (occurrenceCount x₂ a) *
                  (if R < occurrenceCount y₂ a then
                    fallingEst M j (occurrenceCount y₂ a) else 0))) :=
      fun _ _ => by
        rw [← mul_assoc, mul_comm _ b, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    let term : ℕ → ℕ → (Fin M → Fin k) → (Fin M → Fin k) → ℝ := fun i j x₂ y₂ =>
      (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
        ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((if R < occurrenceCount x₂ a then fallingEst M i (occurrenceCount x₂ a) else 0) *
              fallingEst M j (occurrenceCount y₂ a)) +
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (fallingEst M i (occurrenceCount x₂ a) *
              (if R < occurrenceCount y₂ a then
                fallingEst M j (occurrenceCount y₂ a) else 0)))
    change ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1), term i j x₂ y₂ = _
    trans ∑ i ∈ Finset.range (2 * L + 1), ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        ∑ j ∈ Finset.range (2 * L + 1), term i j x₂ y₂
    · trans ∑ x₂ : Fin M → Fin k, ∑ i ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
          ∑ j ∈ Finset.range (2 * L + 1), term i j x₂ y₂
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ j ∈ Finset.range (2 * L + 1), ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          term i j x₂ y₂
      · trans ∑ x₂ : Fin M → Fin k, ∑ j ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
            term i j x₂ y₂
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [term]
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [sum_paired_iid_factor P Q a (f := fun r => if R < r then fallingEst M i r else 0)
            (g := fun s => fallingEst M j s),
          sum_paired_iid_factor P Q a (f := fun r => fallingEst M i r)
            (g := fun s => if R < s then fallingEst M j s else 0)]
  refine hsum_step.trans ?_
  have hcoeff_bd : ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
      (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
        ((∑ r ∈ Finset.range (M + 1), binomialProb M r p *
            (if R < r then fallingEst M i r else 0)) *
          (∑ s ∈ Finset.range (M + 1), binomialProb M s q * fallingEst M j s) +
        (∑ r ∈ Finset.range (M + 1), binomialProb M r p * fallingEst M i r) *
          (∑ s ∈ Finset.range (M + 1), binomialProb M s q *
            (if R < s then fallingEst M j s else 0))) ≤
      (2 * (k : ℝ) ^ (-1000 : ℤ)) *
        ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          |absSubPoly2DCoeff L i j| * (1 : ℝ) ^ (i + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    rw [sum_binomialProb_mul_fallingEst (by omega), sum_binomialProb_mul_fallingEst (by omega)]
    have htP := (sum_binomialProb_fallingEst_tail_le (by omega) (by omega) hp0 hp1).trans
      (mul_le_mul_of_nonneg_left
        (htail_exp i (by omega) p hp0 (by linarith only [hpq, hq0])) (pow_nonneg hp0 i))
    have htQ := (sum_binomialProb_fallingEst_tail_le (by omega) (by omega) hq0 hq1).trans
      (mul_le_mul_of_nonneg_left
        (htail_exp j (by omega) q hq0 (by linarith only [hpq, hp0])) (pow_nonneg hq0 j))
    have hsum2 : (∑ r ∈ Finset.range (M + 1), binomialProb M r p *
            (if R < r then fallingEst M i r else 0)) * q ^ j +
          p ^ i * (∑ s ∈ Finset.range (M + 1), binomialProb M s q *
            (if R < s then fallingEst M j s else 0)) ≤
        2 * (k : ℝ) ^ (-1000 : ℤ) * (p ^ i * q ^ j) := by
      have h1 := mul_le_mul_of_nonneg_right htP (pow_nonneg hq0 j)
      have h2 := mul_le_mul_of_nonneg_left htQ (pow_nonneg hp0 i)
      linarith only [h1, h2]
    have hrat : p ^ i * q ^ j / b ^ (i + j) ≤ 1 := by
      rw [pow_add, show p ^ i * q ^ j / (b ^ i * b ^ j) = (p / b) ^ i * (q / b) ^ j by
        rw [div_pow, div_pow]; ring]
      have h1 : (p / b) ^ i ≤ 1 := pow_le_one₀ (by positivity) hpb
      have h2 : (q / b) ^ j ≤ 1 := pow_le_one₀ (by positivity) hqb
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    calc (|absSubPoly2DCoeff L i j| / b ^ (i + j)) * _
        ≤ (|absSubPoly2DCoeff L i j| / b ^ (i + j)) *
            (2 * (k : ℝ) ^ (-1000 : ℤ) * (p ^ i * q ^ j)) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = (2 * (k : ℝ) ^ (-1000 : ℤ)) *
          (|absSubPoly2DCoeff L i j| * (p ^ i * q ^ j / b ^ (i + j))) := by ring
      _ ≤ (2 * (k : ℝ) ^ (-1000 : ℤ)) * (|absSubPoly2DCoeff L i j| * (1 : ℝ) ^ (i + j)) := by
          rw [one_pow]; gcongr
  have hnorm1 : ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
      |absSubPoly2DCoeff L i j| * (1 : ℝ) ^ (i + j) ≤ 4 * (7 : ℝ) ^ (4 * L) := by
    have h := sum_abs_absSubPoly2DCoeff_le L (R := 1) (by norm_num)
    rw [show (4 * (1 : ℝ) + 3) = 7 by norm_num] at h
    exact h
  have h7_le : (7 : ℝ) ^ (4 * L) ≤ (k : ℝ) ^ (3 / 100 : ℝ) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h7 : (7 : ℝ) ≤ Real.exp 6 := by
      calc (7 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    calc (7 : ℝ) ^ (4 * L) ≤ (Real.exp 6) ^ (4 * L) := pow_le_pow_left₀ (by norm_num) h7 (4 * L)
      _ = Real.exp (((4 * L : ℕ) : ℝ) * 6) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((3 / 100 : ℝ) * Real.log (k : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith only [hL]
      _ = (k : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  have hsmall : (2 * (k : ℝ) ^ (-1000 : ℤ)) * (4 * (k : ℝ) ^ (3 / 100 : ℝ)) ≤
      (k : ℝ) ^ (-500 : ℤ) := by
    have h8 : (8 : ℝ) ≤ (k : ℝ) ^ (400 : ℝ) := by
      have h1 : (8 : ℝ) ≤ Real.exp 3 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc (8 : ℝ) ≤ Real.exp 3 := h1
        _ ≤ Real.exp (400 * Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hlog])
        _ = (k : ℝ) ^ (400 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    have hpow : (k : ℝ) ^ (400 : ℝ) * (k : ℝ) ^ (-1000 : ℤ) * (k : ℝ) ^ (3 / 100 : ℝ) ≤
        (k : ℝ) ^ (-500 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hk_pos,
        ← Real.rpow_add hk_pos]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    calc (2 * (k : ℝ) ^ (-1000 : ℤ)) * (4 * (k : ℝ) ^ (3 / 100 : ℝ))
        = 8 * (k : ℝ) ^ (-1000 : ℤ) * (k : ℝ) ^ (3 / 100 : ℝ) := by ring
      _ ≤ (k : ℝ) ^ (400 : ℝ) * (k : ℝ) ^ (-1000 : ℤ) * (k : ℝ) ^ (3 / 100 : ℝ) := by gcongr
      _ ≤ (k : ℝ) ^ (-500 : ℤ) := hpow
  calc b * _ ≤ b * ((2 * (k : ℝ) ^ (-1000 : ℤ)) * (4 * (k : ℝ) ^ (3 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hcoeff_bd.trans (mul_le_mul_of_nonneg_left (hnorm1.trans (by gcongr)) (by positivity)))
          hb.le
    _ ≤ b * (k : ℝ) ^ (-500 : ℤ) := mul_le_mul_of_nonneg_left hsmall hb.le

private lemma l1_light_branch_emp_tail {k M : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hlog : 1600 ≤ Real.log (k : ℝ))
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (P Q : PMF (Fin k)) (a : Fin k) (hpq : (P a).toReal + (Q a).toReal ≤ b / 2) :
    ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) ≤
      2 * b * (k : ℝ) ^ (-500 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  set p := (P a).toReal
  set q := (Q a).toReal
  obtain ⟨hp0, hp1, hq0, hq1⟩ := pmf_toReal_pair_bounds P Q a
  set R : ℕ := Nat.floor (2 * (M : ℝ) * b)
  have hR_ge : 2 * (M : ℝ) * b - 1 ≤ (R : ℝ) := (Nat.sub_one_lt_floor _).le
  have hg_bd_all : ∀ x₂ y₂ : Fin M → Fin k,
      0 ≤ 1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) ∧
        1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) ≤ 1 := fun x₂ y₂ => by
    rw [l1GateLight_eq]
    have h1 := l1Ramp_bounds ((occurrenceCount x₂ a : ℝ) / (M : ℝ) / (4 * b))
    have h2 := l1Ramp_bounds ((occurrenceCount y₂ a : ℝ) / (M : ℝ) / (4 * b))
    exact ⟨by linarith only [(mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)],
      by linarith only [mul_nonneg h1.1 h2.1]⟩
  have habs : ∀ x₂ y₂ : Fin M → Fin k,
      (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
        (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) =
      |(1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
        (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ))| := fun x₂ y₂ => by
    rw [pairedPosCount_sub_pairedNegCount, abs_mul, abs_of_nonneg (hg_bd_all x₂ y₂).1, abs_div,
      abs_of_pos hMpos]
  simp_rw [habs]
  refine (paired_cauchy_schwarz P Q _ _).trans ?_
  have hprob_le : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) ^ 2 ≤
      2 * (k : ℝ) ^ (-1000 : ℤ) := by
    have hsq_le : ∀ x₂ y₂ : Fin M → Fin k,
        (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) ^ 2 ≤
        (if R < occurrenceCount x₂ a then (1 : ℝ) else 0) +
          (if R < occurrenceCount y₂ a then (1 : ℝ) else 0) := fun x₂ y₂ => by
      have hg := hg_bd_all x₂ y₂
      have hsq : (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) ^ 2 ≤
          1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hg.2 hg.1).trans_eq (mul_one _)
      exact hsq.trans (l1_light_gate_ind_le hMpos hb _ _)
    refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
      mul_le_mul_of_nonneg_left (hsq_le x₂ y₂)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [sum_paired_iid_left P Q a (f := fun r => if R < r then (1 : ℝ) else 0),
      sum_paired_iid_right P Q a (g := fun s => if R < s then (1 : ℝ) else 0)]
    have htail1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ b / 2 →
        ∑ r ∈ Finset.range (M + 1), binomialProb M r t * (if R < r then (1 : ℝ) else 0) ≤
          (k : ℝ) ^ (-1000 : ℤ) := fun t ht0 ht1 htb => by
      have h1 := sum_binomialProb_fallingEst_tail_le (N := M) (j := 0) (R := R) (Nat.zero_le M)
        (Nat.zero_le R) ht0 ht1
      simp only [fallingEst_zero, pow_zero, one_mul, Nat.sub_zero] at h1
      have hMt : 2 * (M : ℝ) * t ≤ (M : ℝ) * b := by
        have := mul_le_mul_of_nonneg_left htb (by positivity : 0 ≤ 2 * (M : ℝ))
        linarith only [this]
      have hexp : 2 * (M : ℝ) * t - (R : ℝ) ≤ -1000 * Real.log (k : ℝ) := by
        linarith only [hMt, hR_ge, hMb, hlog]
      exact h1.trans ((Real.exp_le_exp.mpr hexp).trans
        (exp_neg_mul_log_le_zpow hk (n := 1000) le_rfl))
    linarith only [htail1 p hp0 hp1 (by linarith only [hpq, hq0]),
      htail1 q hq0 hq1 (by linarith only [hpq, hp0])]
  have hsq_emp : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤ b ^ 2 := by
    have htot : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal = 1 := by
      simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
    have h2sq : ∀ x₂ y₂ : Fin M → Fin k,
        (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤
        2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) - (p - q)) ^ 2 +
          2 * (p - q) ^ 2 := fun x₂ y₂ => by
      have hsq := sq_nonneg ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) /
        (M : ℝ)) - 2 * (p - q))
      linarith only [hsq,
        show (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 +
          ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
            2 * (p - q)) ^ 2 =
          2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
            (p - q)) ^ 2 + 2 * (p - q) ^ 2 by ring]
    have hstep : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) ^ 2 ≤
        2 * ((p + q) / (M : ℝ)) + 2 * (p - q) ^ 2 := by
      refine (Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun y₂ _ =>
        mul_le_mul_of_nonneg_left (h2sq x₂ y₂)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
      have hrew2 : ∀ x₂ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (2 * ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              (p - q)) ^ 2 + 2 * (p - q) ^ 2) =
          2 * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((((occurrenceCount x₂ a : ℝ) - (occurrenceCount y₂ a : ℝ)) / (M : ℝ)) -
              (p - q)) ^ 2) +
          2 * ((iid P M x₂).toReal * (iid Q M y₂).toReal * (p - q) ^ 2) := fun _ _ => by ring
      simp_rw [hrew2, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hconst : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₂).toReal * (iid Q M y₂).toReal * (p - q) ^ 2 = (p - q) ^ 2 := by
        simp_rw [← Finset.sum_mul, htot, one_mul]
      rw [hconst]
      linarith only [sum_paired_iid_emp_var_le (by omega : 1 ≤ M) P Q a]
    refine hstep.trans ?_
    have hpq_sq : (p - q) ^ 2 ≤ (b / 2) ^ 2 := by
      have habs' : |p - q| ≤ b / 2 := abs_le.mpr ⟨by linarith only [hp0, hpq],
        by linarith only [hq0, hpq]⟩
      have := pow_le_pow_left₀ (abs_nonneg (p - q)) habs' 2
      rwa [sq_abs] at this
    have h1M : (p + q) / (M : ℝ) ≤ b ^ 2 / 4 := by
      rw [div_le_iff₀ hMpos]
      have hMb2 : (2 : ℝ) ≤ (M : ℝ) * b := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) * 1600 := by norm_num
        linarith only [hMb, hlog, this]
      have hmul := mul_le_mul_of_nonneg_right hMb2 (by linarith only [hb] : 0 ≤ b / 4)
      linarith only [hpq, hmul, show (M : ℝ) * (b ^ 2 / 4) = ((M : ℝ) * b) * (b / 4) by ring]
    linarith only [h1M, hpq_sq, show (b / 2) ^ 2 = b ^ 2 / 4 by ring]
  have hsqrt_k : Real.sqrt (2 * (k : ℝ) ^ (-1000 : ℤ)) ≤ 2 * (k : ℝ) ^ (-500 : ℤ) := by
    have hsq : 2 * (k : ℝ) ^ (-1000 : ℤ) ≤ (2 * (k : ℝ) ^ (-500 : ℤ)) ^ 2 := by
      rw [mul_pow, ← zpow_natCast ((k : ℝ) ^ (-500 : ℤ)) 2, ← zpow_mul]
      norm_num
      linarith only [inv_nonneg.mpr (pow_nonneg hk_pos.le 1000)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  calc Real.sqrt _ * Real.sqrt _
      ≤ Real.sqrt (2 * (k : ℝ) ^ (-1000 : ℤ)) * Real.sqrt (b ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hprob_le) (Real.sqrt_le_sqrt hsq_emp)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ (2 * (k : ℝ) ^ (-500 : ℤ)) * b := by rw [Real.sqrt_sq hb.le]; gcongr
    _ = 2 * b * (k : ℝ) ^ (-500 : ℤ) := by ring

theorem l1_light_branch_bias_small {k M L : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (P Q : PMF (Fin k)) (a : Fin k) (hpq : (P a).toReal + (Q a).toReal ≤ b / 2) :
    abs ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
          (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
      |(P a).toReal - (Q a).toReal|) ≤
      (1 / (L : ℝ)) * Real.sqrt (b * ((P a).toReal + (Q a).toReal)) +
        b / (8 * (L : ℝ) ^ 2) + 3 * b * (k : ℝ) ^ (-500 : ℤ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  set p := (P a).toReal
  set q := (Q a).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hpb : p / b ≤ 1 := (div_le_one hb).mpr (by linarith only [hpq, hq0, hb])
  have hqb : q / b ≤ 1 := (div_le_one hb).mpr (by linarith only [hpq, hp0, hb])
  -- Step 1: Exact expectation of `l1PolyLight` = `b * absSubPoly2DEval L (p / b) (q / b)`.
  have hE_poly : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal *
        l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) =
      b * absSubPoly2DEval L (p / b) (q / b) := by
    simp_rw [l1PolyLight_eq]
    have hpull : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
            (absSubPoly2DCoeff L i j / b ^ (i + j)) *
              fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a)) =
        b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a))) :=
      fun x₂ y₂ => by
        rw [← mul_assoc, mul_comm _ b, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hsw : ∀ i, ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, ∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a))) =
        ∑ j ∈ Finset.range (2 * L + 1), (absSubPoly2DCoeff L i j / b ^ (i + j)) *
          ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a)) :=
      fun i => by
        trans ∑ x₂ : Fin M → Fin k, ∑ j ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
            (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a)))
        · exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => (Finset.mul_sum _ _ _).symm
    have hsw0 : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
            (absSubPoly2DCoeff L i j / b ^ (i + j)) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a))) =
        ∑ i ∈ Finset.range (2 * L + 1), ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          ∑ j ∈ Finset.range (2 * L + 1),
            (absSubPoly2DCoeff L i j / b ^ (i + j)) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a))) := by
      trans ∑ x₂ : Fin M → Fin k, ∑ i ∈ Finset.range (2 * L + 1), ∑ y₂ : Fin M → Fin k,
          ∑ j ∈ Finset.range (2 * L + 1),
            (absSubPoly2DCoeff L i j / b ^ (i + j)) * ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (fallingEst M i (occurrenceCount x₂ a) * fallingEst M j (occurrenceCount y₂ a)))
      · exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    rw [hsw0]
    simp_rw [hsw]
    rw [absSubPoly2DEval_eq_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    rw [sum_paired_iid_factor P Q a, sum_binomialProb_mul_fallingEst (by omega),
      sum_binomialProb_mul_fallingEst (by omega), div_pow, div_pow, pow_add]
    field_simp [hb.ne']; ring
  -- Step 2: Chebyshev approximation error `|E[polyL] - |p - q|| ≤ √(b (p + q)) / L + b / (8 L²)`.
  have happrox : abs (b * absSubPoly2DEval L (p / b) (q / b) - |p - q|) ≤
      (1 / (L : ℝ)) * Real.sqrt (b * (p + q)) + b / (8 * (L : ℝ) ^ 2) := by
    have hpq_eq : |p - q| = b * |p / b - q / b| := by
      rw [← sub_div, abs_div, abs_of_pos hb]; field_simp [hb.ne']
    rw [hpq_eq, ← mul_sub, abs_mul, abs_of_pos hb]
    have h2d := abs_absSubPoly2DEval_sub_abs_le hL1 (div_nonneg hp0 hb.le) hpb
      (div_nonneg hq0 hb.le) hqb
    have hcoef1 : 2 * Real.sqrt 2 / (Real.pi * (L : ℝ)) ≤ 1 / (L : ℝ) := by
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have h2pi : 2 * Real.sqrt 2 ≤ Real.pi := by linarith only [hsq2, hpi]
      calc 2 * Real.sqrt 2 / (Real.pi * (L : ℝ))
          ≤ Real.pi / (Real.pi * (L : ℝ)) := div_le_div_of_nonneg_right h2pi (by positivity)
        _ = 1 / (L : ℝ) := by field_simp [hpi.ne', hLpos.ne']
    have hcoef2 : 1 / (Real.pi ^ 2 * (L : ℝ) ^ 2) ≤ 1 / (8 * (L : ℝ) ^ 2) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hpi2 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [hpi]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hpi2 (sq_nonneg _))
    have hsqrt_b : b * Real.sqrt (p / b + q / b) = Real.sqrt (b * (p + q)) := by
      have h1 : b * Real.sqrt (p / b + q / b) = Real.sqrt (b ^ 2 * (p / b + q / b)) := by
        rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
      rw [h1]
      congr 1
      field_simp [hb.ne']
    calc b * abs (absSubPoly2DEval L (p / b) (q / b) - |p / b - q / b|)
        ≤ b * ((2 * Real.sqrt 2 / (Real.pi * (L : ℝ))) * Real.sqrt (p / b + q / b) +
            1 / (Real.pi ^ 2 * (L : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h2d hb.le
      _ ≤ b * ((1 / (L : ℝ)) * Real.sqrt (p / b + q / b) + 1 / (8 * (L : ℝ) ^ 2)) := by
          gcongr
      _ = (1 / (L : ℝ)) * (b * Real.sqrt (p / b + q / b)) + b / (8 * (L : ℝ) ^ 2) := by ring
      _ = (1 / (L : ℝ)) * Real.sqrt (b * (p + q)) + b / (8 * (L : ℝ) ^ 2) := by rw [hsqrt_b]
  -- Step 3: Truncation tails via `l1_light_branch_poly_tail` and `l1_light_branch_emp_tail`.
  have hpoly_tail := l1_light_branch_poly_tail hk hM h4L hlog hL hb hMb P Q a hpq
  have hemp_tail := l1_light_branch_emp_tail hk hM hlog hb hMb P Q a hpq
  -- Combine exact expectation + approximation + truncation tails.
  have hsplit_eq : (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
              l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
            (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
        |p - q| =
      (b * absSubPoly2DEval L (p / b) (q / b) - |p - q|) -
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a))) +
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) := by
    rw [← hE_poly]
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
              l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
            (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) =
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) -
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) +
          (iid P M x₂).toReal * (iid Q M y₂).toReal *
            ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hsplit_eq]
  have hg_nn_all : ∀ x₂ y₂ : Fin M → Fin k,
      0 ≤ 1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) := fun x₂ y₂ => by
    rw [l1GateLight_eq]
    have h1 := l1Ramp_bounds ((occurrenceCount x₂ a : ℝ) / (M : ℝ) / (4 * b))
    have h2 := l1Ramp_bounds ((occurrenceCount y₂ a : ℝ) / (M : ℝ) / (4 * b))
    linarith only [(mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)]
  have h1 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a))| ≤
      b * (k : ℝ) ^ (-500 : ℤ) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₂ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₂ _ => ?_))).trans hpoly_tail
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (hg_nn_all x₂ y₂)]
  have h2 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
      2 * b * (k : ℝ) ^ (-500 : ℤ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun x₂ _ => Finset.sum_nonneg fun y₂ _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg (hg_nn_all x₂ y₂) (by positivity)))]
    exact hemp_tail
  have htri : abs (b * absSubPoly2DEval L (p / b) (q / b) - |p - q| -
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a))) +
        (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))))) ≤
      abs (b * absSubPoly2DEval L (p / b) (q / b) - |p - q|) +
        |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a))| +
        |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          ((1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith only [htri, happrox, h1, h2]

theorem l1_light_branch_bias_any {k M L : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M)
    (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800) (hb : 0 < b)
    (P Q : PMF (Fin k)) (a : Fin k) :
    abs ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
            l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
          (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
            (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
      |(P a).toReal - (Q a).toReal|) ≤
      8 * b * (k : ℝ) ^ (1 / 25 : ℝ) + Real.sqrt (((P a).toReal + (Q a).toReal) / (M : ℝ)) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hk_pow_le : (k : ℝ) ^ (3 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  have hsplit : (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
              l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
            (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) -
        |(P a).toReal - (Q a).toReal| =
      (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
          (l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) -
            |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) +
      ((∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) -
        |(P a).toReal - (Q a).toReal|) := by
    have hpt : ∀ x₂ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
              l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
            (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) =
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
            (l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) -
              |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) +
        (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have h1 : |∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
        (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
          (l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) -
            |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
      8 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
    have htot : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₂).toReal * (iid Q M y₂).toReal = 1 := by
      simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
    have hpt1 : ∀ x₂ y₂ : Fin M → Fin k,
        |(iid P M x₂).toReal * (iid Q M y₂).toReal *
          (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
            (l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) -
              |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))| ≤
        (iid P M x₂).toReal * (iid Q M y₂).toReal * (8 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by
      intro x₂ y₂
      rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      by_cases hg : l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) = 0
      · rw [hg, zero_mul, abs_zero]; positivity
      · have hr : (occurrenceCount x₂ a : ℝ) ≤ 4 * (M : ℝ) * b := by
          have hlt : (occurrenceCount x₂ a : ℝ) / (M : ℝ) / (4 * b) < 1 := by
            by_contra hge; push Not at hge
            exact hg (by rw [l1GateLight_eq, l1Ramp_eq_zero hge, zero_mul])
          linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hlt)]
        have hs : (occurrenceCount y₂ a : ℝ) ≤ 4 * (M : ℝ) * b := by
          have hlt : (occurrenceCount y₂ a : ℝ) / (M : ℝ) / (4 * b) < 1 := by
            by_contra hge; push Not at hge
            exact hg (by rw [l1GateLight_eq, l1Ramp_eq_zero hge, mul_zero])
          linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hlt)]
        have hpL := abs_l1PolyLight_le (r₂ := occurrenceCount x₂ a) (s₂ := occurrenceCount y₂ a)
          hk hM h4L hL hb (by linarith only [hr, mul_pos hMpos hb])
          (by linarith only [hs, mul_pos hMpos hb])
        have hemp : |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ) ≤
          4 * b := by
          rw [pairedPosCount_sub_pairedNegCount, div_le_iff₀ hMpos, abs_le]
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (occurrenceCount x₂ a)],
            by linarith [Nat.cast_nonneg (α := ℝ) (occurrenceCount y₂ a)]⟩
        have hg_bd : |l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)| ≤ 1 := by
          rw [l1GateLight_eq]
          have ha := l1Ramp_bounds ((occurrenceCount x₂ a : ℝ) / (M : ℝ) / (4 * b))
          have hb' := l1Ramp_bounds ((occurrenceCount y₂ a : ℝ) / (M : ℝ) / (4 * b))
          rw [abs_of_nonneg (mul_nonneg ha.1 hb'.1)]
          exact (mul_le_mul ha.2 hb'.2 hb'.1 zero_le_one).trans_eq (one_mul 1)
        rw [abs_mul]
        calc |l1GateLight M b _ _| * |l1PolyLight M L b _ _ - _|
            ≤ 1 * (|l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a)| +
                |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)) := by
              refine mul_le_mul hg_bd ?_ (abs_nonneg _) (by norm_num)
              have hnn : 0 ≤ |(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| /
                  (M : ℝ) := div_nonneg (abs_nonneg _) hMpos.le
              have := abs_sub (l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a))
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))
              rwa [abs_of_nonneg hnn] at this
          _ ≤ 4 * b * (k : ℝ) ^ (1 / 25 : ℝ) + 4 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
              rw [one_mul]
              exact add_le_add
                (hpL.trans (mul_le_mul_of_nonneg_left hk_pow_le (by positivity)))
                (hemp.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * b) hk1_le))
          _ = 8 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x₂ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₂ _ => hpt1 x₂ y₂)).trans_eq ?_)
    simp_rw [← Finset.sum_mul, htot, one_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 (abs_sum_paired_iid_emp_sub_le (by omega) P Q a))


end

end Papers.arxiv_2403_09033
