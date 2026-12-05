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

public import Papers.arxiv_2403_09033.AbsApprox
public import Papers.arxiv_2403_09033.PairedEstimators
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth-Ramp Sample-Split `ℓ₁` Estimator and Bounded-Differences Infrastructure

This module builds the auxiliary concentration, smooth-ramp, estimator, and bounded-differences
machinery for the sublinear `ℓ₁`-distance estimator of Section 3.4 of Trinh and Yu
(`arXiv:2403.09033`, Lemma 7 upper bound):

- **Binomial Bernstein tails** (`binomialProb_sub_ge_le`, `binomialProb_sub_le_le`,
  `binomialProb_abs_sub_ge_le`): elementary MGF proof of
  `P(|r - M p| ≥ M δ) ≤ 2 exp (-M δ² / (8 (p + δ)))`;
- **4-block McDiarmid wrapper** (`quad_iid_abs_sub_mean_ge_le`, `sum_paired_iid_halves_eq_quad`);
- **Smooth-ramp 3-branch estimator** (`l1SplitSym`, `l1SplitTotal`, `l1DistanceEstimator`) working
  uniformly across all `ε ∈ (0, 1)` by combining 2D light-regime Chebyshev estimation
  (`l1PolyLight`), 1D heavy-close paired U-statistic estimation (`l1PolyClose`), and the
  heavy-far plug-in estimator `|A - B| / M`;
- **Uniform bounded differences** (`l1SplitTotal_bounded_diffs`): all four sample halves
  `(x₁, y₁, x₂, y₂)` have coordinate sensitivity `≤ 2000 * k^(1/25) / M`.
-/

open scoped BigOperators
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Binomial Bernstein tails and 4-block McDiarmid wrapper -/

private lemma exp_le_quad_of_nonneg_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h1pos : 0 < 1 - t := by linarith
  have hexp_inv : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hexp_inv]
  calc (Real.exp (-t))⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ h1pos h1
    _ ≤ 1 + t + 2 * t ^ 2 := by
        rw [inv_le_comm₀ h1pos (by positivity)]
        have hmul : (1 - t) * (1 + t + 2 * t ^ 2) = 1 + t ^ 2 * (1 - 2 * t) := by ring
        have hge : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
          rw [hmul]; nlinarith [sq_nonneg t]
        exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)

private lemma exp_neg_le_quad_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h1pos : 0 < 1 + t := by linarith
  have hqpos : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ h1pos h1
    _ ≤ 1 - t + t ^ 2 := by
        rw [inv_le_iff_one_le_mul₀' h1pos]
        have hmul : (1 + t) * (1 - t + t ^ 2) = 1 + t ^ 3 := by ring
        rw [hmul]; nlinarith [pow_nonneg ht0 3]

/-- Upper binomial Bernstein tail: for `p ∈ [0, 1]` and `δ > 0`,
`P_{r ~ Bin(N, p)}(r - N p ≥ N δ) ≤ exp (-N δ² / (8 (p + δ)))`. -/
theorem binomialProb_sub_ge_le (N : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (if (N : ℝ) * δ ≤ (r : ℝ) - (N : ℝ) * p then (1 : ℝ) else 0) ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (p + δ))) := by
  set t : ℝ := δ / (4 * (p + δ))
  have hpd : 0 < p + δ := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_le : Real.exp t ≤ 1 + t + 2 * t ^ 2 :=
    exp_le_quad_of_nonneg_le_half ht0.le (by linarith)
  have hbase_nn : 0 ≤ 1 + p * (Real.exp t - 1) := by
    have : 0 ≤ p * Real.exp t := mul_nonneg hp0 (Real.exp_pos t).le
    linarith
  have hbase_le : 1 + p * (Real.exp t - 1) ≤ Real.exp (p * (t + 2 * t ^ 2)) := by
    have h1 : 1 + p * (Real.exp t - 1) ≤ 1 + p * (t + 2 * t ^ 2) := by
      have := mul_le_mul_of_nonneg_left hexp_le hp0; linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (p * (t + 2 * t ^ 2))])
  have hmgf : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (t * (r : ℝ)) ≤
      Real.exp ((N : ℝ) * p * (t + 2 * t ^ 2)) := by
    rw [sum_binomialProb_mul_exp]
    calc (1 + p * (Real.exp t - 1)) ^ N
        ≤ (Real.exp (p * (t + 2 * t ^ 2))) ^ N := pow_le_pow_left₀ hbase_nn hbase_le N
      _ = Real.exp ((N : ℝ) * p * (t + 2 * t ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmarkov :
      Real.exp (t * ((N : ℝ) * (p + δ))) *
          (∑ r ∈ Finset.range (N + 1),
            binomialProb N r p * (if (N : ℝ) * δ ≤ (r : ℝ) - (N : ℝ) * p then (1 : ℝ) else 0)) ≤
      ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (t * (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hbnn := binomialProb_nonneg N r hp0 hp1
    split_ifs with h
    · rw [mul_one, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hbnn
      have hge : (N : ℝ) * (p + δ) ≤ (r : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left hge ht0.le
    · rw [mul_zero, mul_zero]; exact mul_nonneg hbnn (Real.exp_pos _).le
  have hdiv :
      ∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * (if (N : ℝ) * δ ≤ (r : ℝ) - (N : ℝ) * p then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * (2 * p * t ^ 2 - δ * t)) := by
    have h1 := (le_div_iff₀' (Real.exp_pos (t * ((N : ℝ) * (p + δ))))).mpr (hmarkov.trans hmgf)
    refine h1.trans_eq ?_
    rw [← Real.exp_sub]; congr 1; ring
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hstep : 2 * p * t ^ 2 - δ * t ≤ -(δ ^ 2 / (8 * (p + δ))) := by
    have hpt : 2 * p * t ≤ δ / 2 := by
      dsimp only [t]
      rw [show 2 * p * (δ / (4 * (p + δ))) = (2 * p * δ) / (4 * (p + δ)) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    have h1 : 2 * p * t ^ 2 - δ * t = t * (2 * p * t - δ) := by ring
    have h2 : t * (2 * p * t - δ) ≤ t * (-(δ / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have h3 : t * (-(δ / 2)) = -(δ ^ 2 / (8 * (p + δ))) := by
      dsimp only [t]; field_simp [hpd.ne']; ring
    linarith
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * (2 * p * t ^ 2 - δ * t)
      ≤ (N : ℝ) * (-(δ ^ 2 / (8 * (p + δ)))) := mul_le_mul_of_nonneg_left hstep hN_nn
    _ = -(N : ℝ) * δ ^ 2 / (8 * (p + δ)) := by ring

/-- Lower binomial Bernstein tail: for `p ∈ [0, 1]` and `δ > 0`,
`P_{r ~ Bin(N, p)}(N p - r ≥ N δ) ≤ exp (-N δ² / (8 (p + δ)))`. -/
theorem binomialProb_sub_le_le (N : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (if (N : ℝ) * δ ≤ (N : ℝ) * p - (r : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (p + δ))) := by
  set t : ℝ := δ / (4 * (p + δ))
  have hpd : 0 < p + δ := by linarith
  have ht0 : 0 < t := by positivity
  have hexp_le : Real.exp (-t) ≤ 1 - t + t ^ 2 := exp_neg_le_quad_of_nonneg ht0.le
  have hbase_nn : 0 ≤ 1 + p * (Real.exp (-t) - 1) := by
    have : 0 ≤ p * Real.exp (-t) := mul_nonneg hp0 (Real.exp_pos (-t)).le
    linarith
  have hbase_le : 1 + p * (Real.exp (-t) - 1) ≤ Real.exp (p * (-t + t ^ 2)) := by
    have h1 : 1 + p * (Real.exp (-t) - 1) ≤ 1 + p * (-t + t ^ 2) := by
      have := mul_le_mul_of_nonneg_left hexp_le hp0; linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (p * (-t + t ^ 2))])
  have hmgf : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (-t * (r : ℝ)) ≤
      Real.exp ((N : ℝ) * p * (-t + t ^ 2)) := by
    rw [sum_binomialProb_mul_exp]
    calc (1 + p * (Real.exp (-t) - 1)) ^ N
        ≤ (Real.exp (p * (-t + t ^ 2))) ^ N := pow_le_pow_left₀ hbase_nn hbase_le N
      _ = Real.exp ((N : ℝ) * p * (-t + t ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmarkov :
      Real.exp (-t * ((N : ℝ) * (p - δ))) *
          (∑ r ∈ Finset.range (N + 1),
            binomialProb N r p * (if (N : ℝ) * δ ≤ (N : ℝ) * p - (r : ℝ) then (1 : ℝ) else 0)) ≤
      ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (-t * (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hbnn := binomialProb_nonneg N r hp0 hp1
    split_ifs with h
    · rw [mul_one, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hbnn
      have hle : (r : ℝ) ≤ (N : ℝ) * (p - δ) := by linarith
      nlinarith
    · rw [mul_zero, mul_zero]; exact mul_nonneg hbnn (Real.exp_pos _).le
  have hdiv :
      ∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * (if (N : ℝ) * δ ≤ (N : ℝ) * p - (r : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * (p * t ^ 2 - δ * t)) := by
    have h1 := (le_div_iff₀' (Real.exp_pos (-t * ((N : ℝ) * (p - δ))))).mpr (hmarkov.trans hmgf)
    refine h1.trans_eq ?_
    rw [← Real.exp_sub]; congr 1; ring
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hstep : p * t ^ 2 - δ * t ≤ -(δ ^ 2 / (8 * (p + δ))) := by
    have hpt : p * t ≤ δ / 2 := by
      dsimp only [t]
      rw [show p * (δ / (4 * (p + δ))) = (p * δ) / (4 * (p + δ)) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    have h1 : p * t ^ 2 - δ * t = t * (p * t - δ) := by ring
    have h2 : t * (p * t - δ) ≤ t * (-(δ / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have h3 : t * (-(δ / 2)) = -(δ ^ 2 / (8 * (p + δ))) := by
      dsimp only [t]; field_simp [hpd.ne']; ring
    linarith
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * (p * t ^ 2 - δ * t)
      ≤ (N : ℝ) * (-(δ ^ 2 / (8 * (p + δ)))) := mul_le_mul_of_nonneg_left hstep hN_nn
    _ = -(N : ℝ) * δ ^ 2 / (8 * (p + δ)) := by ring

/-- Two-sided binomial Bernstein tail: for `p ∈ [0, 1]` and `δ > 0`,
`P_{r ~ Bin(N, p)}(|r - N p| ≥ N δ) ≤ 2 exp (-N δ² / (8 (p + δ)))`. -/
theorem binomialProb_abs_sub_ge_le (N : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (if (N : ℝ) * δ ≤ |(r : ℝ) - (N : ℝ) * p| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (p + δ))) := by
  have hunion :
      ∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * (if (N : ℝ) * δ ≤ |(r : ℝ) - (N : ℝ) * p| then (1 : ℝ) else 0) ≤
      (∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * (if (N : ℝ) * δ ≤ (r : ℝ) - (N : ℝ) * p then (1 : ℝ) else 0)) +
      (∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * (if (N : ℝ) * δ ≤ (N : ℝ) * p - (r : ℝ) then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg N r hp0 hp1)
    by_cases h1 : (N : ℝ) * δ ≤ (r : ℝ) - (N : ℝ) * p <;>
      by_cases h2 : (N : ℝ) * δ ≤ (N : ℝ) * p - (r : ℝ)
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · have hnot : ¬ ((N : ℝ) * δ ≤ |(r : ℝ) - (N : ℝ) * p|) := by
        rw [not_le, abs_lt]; constructor <;> linarith
      simp [h1, h2, hnot]
  linarith [hunion, binomialProb_sub_ge_le N hp0 hp1 hδ, binomialProb_sub_le_le N hp0 hp1 hδ]

private lemma sum_pi_indicator_eq_toOuterMeasure_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (A : (∀ i, α i) → Prop)
    [DecidablePred A] :
    ∑ x : ∀ i, α i, (pi p x).toReal * (if A x then (1 : ℝ) else 0) =
      ((pi p).toOuterMeasure {x | A x}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : A x
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [Set.indicator, hx]

/-- McDiarmid's two-sided inequality for four independent `M`-sample blocks
`(x₁, y₁, x₂, y₂) ~ (iid P M, iid Q M, iid P M, iid Q M)` with uniform coordinate step bound `c`. -/
theorem quad_iid_abs_sub_mean_ge_le {α : Type*} [Fintype α]
    (P Q : PMF α) {M : ℕ}
    (f : (Fin M → α) → (Fin M → α) → (Fin M → α) → (Fin M → α) → ℝ) {c : ℝ}
    (hbd₁ : ∀ x₁ y₁ x₂ y₂ i a,
      |f (Function.update x₁ i a) y₁ x₂ y₂ - f x₁ y₁ x₂ y₂| ≤ c)
    (hbd₂ : ∀ x₁ y₁ x₂ y₂ i a,
      |f x₁ (Function.update y₁ i a) x₂ y₂ - f x₁ y₁ x₂ y₂| ≤ c)
    (hbd₃ : ∀ x₁ y₁ x₂ y₂ i a,
      |f x₁ y₁ (Function.update x₂ i a) y₂ - f x₁ y₁ x₂ y₂| ≤ c)
    (hbd₄ : ∀ x₁ y₁ x₂ y₂ i a,
      |f x₁ y₁ x₂ (Function.update y₂ i a) - f x₁ y₁ x₂ y₂| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := ∑ x₁ : Fin M → α, ∑ y₁ : Fin M → α, ∑ x₂ : Fin M → α, ∑ y₂ : Fin M → α,
      (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
        f x₁ y₁ x₂ y₂
    ∑ x₁ : Fin M → α, ∑ y₁ : Fin M → α, ∑ x₂ : Fin M → α, ∑ y₂ : Fin M → α,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (if ε ≤ |f x₁ y₁ x₂ y₂ - μ| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * ε ^ 2 / (4 * (M : ℝ) * c ^ 2)) := by
  classical
  intro μ
  let idx := (Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)
  let pFam : idx → PMF α :=
    Sum.elim (Sum.elim (fun _ => P) (fun _ => Q)) (Sum.elim (fun _ => P) (fun _ => Q))
  let x1Of : (idx → α) → (Fin M → α) := fun z i => z (Sum.inl (Sum.inl i))
  let y1Of : (idx → α) → (Fin M → α) := fun z i => z (Sum.inl (Sum.inr i))
  let x2Of : (idx → α) → (Fin M → α) := fun z i => z (Sum.inr (Sum.inl i))
  let y2Of : (idx → α) → (Fin M → α) := fun z i => z (Sum.inr (Sum.inr i))
  let F : (idx → α) → ℝ := fun z => f (x1Of z) (y1Of z) (x2Of z) (y2Of z)
  have hbdF : HasBoundedDifferences F (fun _ : idx => c) := by
    intro z j a
    rcases j with (i | i) | (i | i)
    · have h1 : x1Of (Function.update z (Sum.inl (Sum.inl i)) a) =
        Function.update (x1Of z) i a := by
        funext k; dsimp only [x1Of]; by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne h,
          Function.update_of_ne (by intro heq; exact h (Sum.inl.inj (Sum.inl.inj heq)))]
      have h2 : y1Of (Function.update z (Sum.inl (Sum.inl i)) a) = y1Of z := by
        funext k; dsimp only [y1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h3 : x2Of (Function.update z (Sum.inl (Sum.inl i)) a) = x2Of z := by
        funext k; dsimp only [x2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h4 : y2Of (Function.update z (Sum.inl (Sum.inl i)) a) = y2Of z := by
        funext k; dsimp only [y2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      simpa only [F, h1, h2, h3, h4] using hbd₁ (x1Of z) (y1Of z) (x2Of z) (y2Of z) i a
    · have h1 : x1Of (Function.update z (Sum.inl (Sum.inr i)) a) = x1Of z := by
        funext k; dsimp only [x1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h2 : y1Of (Function.update z (Sum.inl (Sum.inr i)) a) =
        Function.update (y1Of z) i a := by
        funext k; dsimp only [y1Of]; by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne h,
          Function.update_of_ne (by intro heq; exact h (Sum.inr.inj (Sum.inl.inj heq)))]
      have h3 : x2Of (Function.update z (Sum.inl (Sum.inr i)) a) = x2Of z := by
        funext k; dsimp only [x2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h4 : y2Of (Function.update z (Sum.inl (Sum.inr i)) a) = y2Of z := by
        funext k; dsimp only [y2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      simpa only [F, h1, h2, h3, h4] using hbd₂ (x1Of z) (y1Of z) (x2Of z) (y2Of z) i a
    · have h1 : x1Of (Function.update z (Sum.inr (Sum.inl i)) a) = x1Of z := by
        funext k; dsimp only [x1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h2 : y1Of (Function.update z (Sum.inr (Sum.inl i)) a) = y1Of z := by
        funext k; dsimp only [y1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h3 : x2Of (Function.update z (Sum.inr (Sum.inl i)) a) =
        Function.update (x2Of z) i a := by
        funext k; dsimp only [x2Of]; by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne h,
          Function.update_of_ne (by intro heq; exact h (Sum.inl.inj (Sum.inr.inj heq)))]
      have h4 : y2Of (Function.update z (Sum.inr (Sum.inl i)) a) = y2Of z := by
        funext k; dsimp only [y2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      simpa only [F, h1, h2, h3, h4] using hbd₃ (x1Of z) (y1Of z) (x2Of z) (y2Of z) i a
    · have h1 : x1Of (Function.update z (Sum.inr (Sum.inr i)) a) = x1Of z := by
        funext k; dsimp only [x1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h2 : y1Of (Function.update z (Sum.inr (Sum.inr i)) a) = y1Of z := by
        funext k; dsimp only [y1Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h3 : x2Of (Function.update z (Sum.inr (Sum.inr i)) a) = x2Of z := by
        funext k; dsimp only [x2Of]; rw [Function.update_of_ne (by intro h; cases h)]
      have h4 : y2Of (Function.update z (Sum.inr (Sum.inr i)) a) =
        Function.update (y2Of z) i a := by
        funext k; dsimp only [y2Of]; by_cases h : k = i
        · subst h; simp
        · rw [Function.update_of_ne h,
          Function.update_of_ne (by intro heq; exact h (Sum.inr.inj (Sum.inr.inj heq)))]
      simpa only [F, h1, h2, h3, h4] using hbd₄ (x1Of z) (y1Of z) (x2Of z) (y2Of z) i a
  have hpi := hbdF.pi_abs_sub_mean_ge pFam hε
  have hsum_c : ∑ _j : idx, c ^ 2 = 4 * (M : ℝ) * c ^ 2 := by
    simp only [idx, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  rw [hsum_c] at hpi
  let eQuad : (idx → α) ≃ ((Fin M → α) × (Fin M → α)) × ((Fin M → α) × (Fin M → α)) :=
    { toFun := fun z => ((x1Of z, y1Of z), (x2Of z, y2Of z))
      invFun := fun q => Sum.elim (Sum.elim q.1.1 q.1.2) (Sum.elim q.2.1 q.2.2)
      left_inv := fun z => by
        funext j; rcases j with (i | i) | (i | i) <;> rfl
      right_inv := fun q => by rfl }
  have hbridge : ∀ G : (Fin M → α) → (Fin M → α) → (Fin M → α) → (Fin M → α) → ℝ,
      ∑ z : idx → α, (pi pFam z).toReal * G (x1Of z) (y1Of z) (x2Of z) (y2Of z) =
      ∑ x₁ : Fin M → α, ∑ y₁ : Fin M → α, ∑ x₂ : Fin M → α, ∑ y₂ : Fin M → α,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          G x₁ y₁ x₂ y₂ := fun G => by
    have hprob : ∀ z : idx → α, (pi pFam z).toReal =
        (iid P M (x1Of z)).toReal * (iid Q M (y1Of z)).toReal *
          (iid P M (x2Of z)).toReal * (iid Q M (y2Of z)).toReal := fun z => by
      simp only [pi_apply, iid_apply, pFam, x1Of, y1Of, x2Of, y2Of, idx,
        Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ENNReal.toReal_mul]
      ring
    simp_rw [hprob]
    rw [← eQuad.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
    rfl
  have hmean : ∑ z : idx → α, (pi pFam z).toReal * F z = μ := hbridge f
  rw [hmean] at hpi
  have hlhs :
      ∑ x₁ : Fin M → α, ∑ y₁ : Fin M → α, ∑ x₂ : Fin M → α, ∑ y₂ : Fin M → α,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          (if ε ≤ |f x₁ y₁ x₂ y₂ - μ| then (1 : ℝ) else 0) =
      ((pi pFam).toOuterMeasure {z | ε ≤ |F z - μ|}).toReal := by
    rw [← sum_pi_indicator_eq_toOuterMeasure_l1 pFam (fun z => ε ≤ |F z - μ|)]
    exact (hbridge (fun x₁ y₁ x₂ y₂ => if ε ≤ |f x₁ y₁ x₂ y₂ - μ| then (1 : ℝ) else 0)).symm
  rw [hlhs]
  exact hpi

private lemma sum_iid_halves_eq_paired_l1 {α : Type*} [Fintype α]
    (P : PMF α) (M N : ℕ) (h2M : 2 * M ≤ N) (G : (Fin M → α) → (Fin M → α) → ℝ) :
    ∑ x : Fin N → α, (iid P N x).toReal *
        G (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => x ⟨M + i.1, by omega⟩) =
    ∑ x₁ : Fin M → α, ∑ x₂ : Fin M → α,
        (iid P M x₁).toReal * (iid P M x₂).toReal * G x₁ x₂ := by
  let idx := (Fin M ⊕ Fin M) ⊕ Fin (N - 2 * M)
  let eIdx : idx ≃ Fin N :=
    { toFun := fun j => match j with
        | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
        | Sum.inl (Sum.inr i) => ⟨M + i.1, by omega⟩
        | Sum.inr i => ⟨2 * M + i.1, by omega⟩
      invFun := fun k =>
        if h1 : k.1 < M then Sum.inl (Sum.inl ⟨k.1, h1⟩)
        else if h2 : k.1 < 2 * M then Sum.inl (Sum.inr ⟨k.1 - M, by omega⟩)
        else Sum.inr ⟨k.1 - 2 * M, by omega⟩
      left_inv := fun j => by
        rcases j with (i | i) | i
        · simp [i.2]
        · have h1 : ¬ (M + i.1 < M) := by omega
          have h2 : M + i.1 < 2 * M := by omega
          simp [h1, h2]
        · have h1 : ¬ (2 * M + i.1 < M) := by omega
          have h2 : ¬ (2 * M + i.1 < 2 * M) := by omega
          simp [h1, h2]
      right_inv := fun k => by
        by_cases h1 : k.1 < M
        · simp [h1]
        · by_cases h2 : k.1 < 2 * M
          · simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceDIte]; ext; dsimp only; omega }
  let eFun : ((Fin M → α) × (Fin M → α)) × (Fin (N - 2 * M) → α) ≃ (Fin N → α) :=
    { toFun := fun t k => match eIdx.symm k with
        | Sum.inl (Sum.inl i) => t.1.1 i
        | Sum.inl (Sum.inr i) => t.1.2 i
        | Sum.inr i => t.2 i
      invFun := fun x =>
        ((fun i => x ⟨i.1, by omega⟩, fun i => x ⟨M + i.1, by omega⟩),
          fun i => x ⟨2 * M + i.1, by omega⟩)
      left_inv := fun ⟨⟨x₁, x₂⟩, x₃⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i
        · change (match eIdx.symm (eIdx (Sum.inl (Sum.inl i))) with
            | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = x₁ i
          rw [eIdx.symm_apply_apply]
        · change (match eIdx.symm (eIdx (Sum.inl (Sum.inr i))) with
            | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = x₂ i
          rw [eIdx.symm_apply_apply]
        · change (match eIdx.symm (eIdx (Sum.inr i)) with
            | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = x₃ i
          rw [eIdx.symm_apply_apply]
      right_inv := fun x => by
        funext k
        have hk := eIdx.apply_symm_apply k
        cases h : eIdx.symm k with
        | inl u =>
          cases u with
          | inl i => dsimp only; rw [h]; simp only [h] at hk; exact congrArg x hk
          | inr i => dsimp only; rw [h]; simp only [h] at hk; exact congrArg x hk
        | inr i => dsimp only; rw [h]; simp only [h] at hk; exact congrArg x hk }
  rw [← eFun.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  have hprod : ∀ x₃ : Fin (N - 2 * M) → α,
      (iid P N (eFun ((x₁, x₂), x₃))).toReal =
        (iid P M x₁).toReal * (iid P M x₂).toReal * (iid P (N - 2 * M) x₃).toReal := fun x₃ => by
    rw [iid_apply, iid_apply, iid_apply, iid_apply, ← eIdx.prod_comp,
      Fintype.prod_sum_type, Fintype.prod_sum_type, ENNReal.toReal_mul, ENNReal.toReal_mul]
    congr 1
    · congr 1
      · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        change P (match eIdx.symm (eIdx (Sum.inl (Sum.inl i))) with
          | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) =
            P (x₁ i)
        rw [eIdx.symm_apply_apply]
      · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        change P (match eIdx.symm (eIdx (Sum.inl (Sum.inr i))) with
          | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) =
            P (x₂ i)
        rw [eIdx.symm_apply_apply]
    · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      change P (match eIdx.symm (eIdx (Sum.inr i)) with
        | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = P (x₃ i)
      rw [eIdx.symm_apply_apply]
  have hval : ∀ x₃ : Fin (N - 2 * M) → α,
      G (fun i : Fin M => eFun ((x₁, x₂), x₃) ⟨i.1, by omega⟩)
        (fun i : Fin M => eFun ((x₁, x₂), x₃) ⟨M + i.1, by omega⟩) = G x₁ x₂ := fun x₃ => by
    congr 1 <;> funext i
    · change (match eIdx.symm (eIdx (Sum.inl (Sum.inl i))) with
        | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = x₁ i
      rw [eIdx.symm_apply_apply]
    · change (match eIdx.symm (eIdx (Sum.inl (Sum.inr i))) with
        | Sum.inl (Sum.inl j) => x₁ j | Sum.inl (Sum.inr j) => x₂ j | Sum.inr j => x₃ j) = x₂ i
      rw [eIdx.symm_apply_apply]
  simp_rw [hprod, hval]
  have hre : ∀ x₃ : Fin (N - 2 * M) → α,
      (iid P M x₁).toReal * (iid P M x₂).toReal * (iid P (N - 2 * M) x₃).toReal * G x₁ x₂ =
        (iid P (N - 2 * M) x₃).toReal * ((iid P M x₁).toReal * (iid P M x₂).toReal * G x₁ x₂) :=
    fun _ => by ring
  simp_rw [hre, ← Finset.sum_mul, sum_toReal (iid P (N - 2 * M)), one_mul]

/-- Splitting paired independent `N`-sample tuples `(x, y)` into four independent `M`-sample
blocks `(x₁, y₁, x₂, y₂)` when `2 * M ≤ N`. -/
theorem sum_paired_iid_halves_eq_quad {α : Type*} [Fintype α]
    (P Q : PMF α) (M N : ℕ) (h2M : 2 * M ≤ N)
    (G : (Fin M → α) → (Fin M → α) → (Fin M → α) → (Fin M → α) → ℝ) :
    ∑ x : Fin N → α, ∑ y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal *
          G (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
            (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) =
    ∑ x₁ : Fin M → α, ∑ y₁ : Fin M → α, ∑ x₂ : Fin M → α, ∑ y₂ : Fin M → α,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          G x₁ y₁ x₂ y₂ := by
  have hinner : ∀ x : Fin N → α,
      ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal *
        G (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
          (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) =
      (iid P N x).toReal *
        ∑ y₁ : Fin M → α, ∑ y₂ : Fin M → α, (iid Q M y₁).toReal * (iid Q M y₂).toReal *
          G (fun i : Fin M => x ⟨i.1, by omega⟩) y₁
            (fun i : Fin M => x ⟨M + i.1, by omega⟩) y₂ := fun x => by
    have hmul : ∀ y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal *
          G (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
            (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) =
        (iid P N x).toReal * ((iid Q N y).toReal *
          G (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
            (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩)) :=
      fun _ => mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact sum_iid_halves_eq_paired_l1 Q M N h2M
      (fun y₁ y₂ => G (fun i : Fin M => x ⟨i.1, by omega⟩) y₁
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) y₂)
  simp_rw [hinner]
  rw [sum_iid_halves_eq_paired_l1 P M N h2M (fun x₁ x₂ =>
    ∑ y₁ : Fin M → α, ∑ y₂ : Fin M → α, (iid Q M y₁).toReal * (iid Q M y₂).toReal *
      G x₁ y₁ x₂ y₂)]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have h1 : ∀ x₂ : Fin M → α,
      (iid P M x₁).toReal * (iid P M x₂).toReal *
        (∑ y₁ : Fin M → α, ∑ y₂ : Fin M → α,
          (iid Q M y₁).toReal * (iid Q M y₂).toReal * G x₁ y₁ x₂ y₂) =
      ∑ y₁ : Fin M → α, ∑ y₂ : Fin M → α,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          G x₁ y₁ x₂ y₂ := fun x₂ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]

/-! ### Part 2: Smooth ramp and 3-branch sample-split `ℓ₁` estimator -/

/-- Piecewise-linear smooth ramp `max 0 (min 1 (2 - 2 z))` on `ℝ`: equals `1` for `z ≤ 1 / 2`,
equals `0` for `z ≥ 1`, lies in `[0, 1]`, and is `2`-Lipschitz. -/
noncomputable def l1Ramp (z : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * z))

theorem l1Ramp_bounds (z : ℝ) : 0 ≤ l1Ramp z ∧ l1Ramp z ≤ 1 := by
  unfold l1Ramp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem l1Ramp_eq_one {z : ℝ} (hz : z ≤ 1 / 2) : l1Ramp z = 1 := by
  unfold l1Ramp
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem l1Ramp_eq_zero {z : ℝ} (hz : 1 ≤ z) : l1Ramp z = 0 := by
  unfold l1Ramp
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem abs_l1Ramp_sub_le (z₁ z₂ : ℝ) : |l1Ramp z₁ - l1Ramp z₂| ≤ 2 * |z₁ - z₂| := by
  unfold l1Ramp
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  refine (hmax _ _).trans ((hmin _ _).trans ?_)
  have hdiff : (2 - 2 * z₁) - (2 - 2 * z₂) = -2 * (z₁ - z₂) := by ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Two-variable Lipschitz bound for `l1Ramp (x / t)`:
for `t₁, t₂ > 0` and `x₁, x₂ ≥ 0`,
`|l1Ramp (x₁ / t₁) - l1Ramp (x₂ / t₂)| ≤ 2 * (|x₁ - x₂| + |t₁ - t₂|) / min t₁ t₂`. -/
theorem abs_l1Ramp_div_sub_le {t₁ t₂ x₁ x₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    |l1Ramp (x₁ / t₁) - l1Ramp (x₂ / t₂)| ≤
      2 * (|x₁ - x₂| + |t₁ - t₂|) / min t₁ t₂ := by
  have hmin_pos : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  by_cases h1 : 1 ≤ x₁ / t₁ ∧ 1 ≤ x₂ / t₂
  · rw [l1Ramp_eq_zero h1.1, l1Ramp_eq_zero h1.2, sub_self, abs_zero]; positivity
  · have haux : ∀ {a b u v : ℝ}, 0 < a → 0 < b → 0 ≤ u → 0 ≤ v → v / b < 1 →
        |l1Ramp (u / a) - l1Ramp (v / b)| ≤ 2 * (|u - v| + |a - b|) / min a b :=
      fun {a b u v} ha hb _ hv hvb => by
        refine (abs_l1Ramp_sub_le _ _).trans ?_
        have hdiff : u / a - v / b = (u - v) / a + (v / b) * ((b - a) / a) := by
          field_simp [ha.ne', hb.ne']; ring
        have hbound : |u / a - v / b| ≤ (|u - v| + |a - b|) / a := by
          rw [hdiff]
          calc |(u - v) / a + (v / b) * ((b - a) / a)|
              ≤ |(u - v) / a| + |(v / b) * ((b - a) / a)| := abs_add_le _ _
            _ = |u - v| / a + (v / b) * (|a - b| / a) := by
                rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos ha, abs_of_nonneg hv,
                  abs_of_pos hb, abs_sub_comm b a]
            _ ≤ |u - v| / a + 1 * (|a - b| / a) := by
                linarith [mul_le_mul_of_nonneg_right hvb.le (by positivity : 0 ≤ |a - b| / a)]
            _ = (|u - v| + |a - b|) / a := by ring
        calc 2 * |u / a - v / b| ≤ 2 * ((|u - v| + |a - b|) / a) :=
              mul_le_mul_of_nonneg_left hbound (by norm_num)
          _ = 2 * (|u - v| + |a - b|) / a := by ring
          _ ≤ 2 * (|u - v| + |a - b|) / min a b :=
              div_le_div_of_nonneg_left (by positivity) (lt_min ha hb) (min_le_left a b)
    rcases not_and_or.mp h1 with hlt1 | hlt2
    · rw [not_le] at hlt1
      rw [abs_sub_comm]
      have := haux ht₂ ht₁ hx₂ hx₁ hlt1
      rwa [abs_sub_comm x₂ x₁, abs_sub_comm t₂ t₁, min_comm t₂ t₁] at this
    · rw [not_le] at hlt2
      exact haux ht₁ ht₂ hx₁ hx₂ hlt2

/-- Effective regularized sum frequency `S_eff = max (b / 16) ((r₁ + s₁) / M)`. -/
noncomputable def l1EffSum (M : ℕ) (b : ℝ) (r₁ s₁ : ℕ) : ℝ :=
  max (b / 16) (((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ))

/-- Adaptive local window width `W = 2048 √(S_eff * log k / M)`. -/
noncomputable def l1Width (M : ℕ) (b logk : ℝ) (r₁ s₁ : ℕ) : ℝ :=
  2048 * Real.sqrt (l1EffSum M b r₁ s₁ * logk / (M : ℝ))

/-- Light-regime smooth weight `wL = l1Ramp (((r₁ + s₁) / M) / (b / 8))`. -/
noncomputable def l1WeightLight (M : ℕ) (b : ℝ) (r₁ s₁ : ℕ) : ℝ :=
  l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))

/-- Heavy-close smooth weight `wC = (1 - wL) * l1Ramp ((|r₁ - s₁| / M) / (W / 4))`. -/
noncomputable def l1WeightClose (M : ℕ) (b logk : ℝ) (r₁ s₁ : ℕ) : ℝ :=
  (1 - l1WeightLight M b r₁ s₁) *
    l1Ramp ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (l1Width M b logk r₁ s₁ / 4))

/-- Second-half smooth truncation gate for the light-regime 2D polynomial estimator. -/
noncomputable def l1GateLight (M : ℕ) (b : ℝ) (r₂ s₂ : ℕ) : ℝ :=
  l1Ramp (((r₂ : ℝ) / (M : ℝ)) / (4 * b)) * l1Ramp (((s₂ : ℝ) / (M : ℝ)) / (4 * b))

/-- Second-half smooth truncation gate for the heavy-close 1D paired U-statistic estimator. -/
noncomputable def l1GateClose (M : ℕ) (b logk : ℝ) (r₁ s₁ A B : ℕ) : ℝ :=
  l1Ramp ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * l1Width M b logk r₁ s₁)) *
    l1Ramp ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * l1EffSum M b r₁ s₁))

/-- Light-regime 2D Chebyshev unbiased polynomial estimator on `(r₂, s₂)`. -/
noncomputable def l1PolyLight (M L : ℕ) (b : ℝ) (r₂ s₂ : ℕ) : ℝ :=
  b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
    (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j s₂

/-- Heavy-close 1D Chebyshev unbiased paired U-statistic estimator on `(A, B)`. -/
noncomputable def l1PolyClose (M L : ℕ) (W : ℝ) (A B : ℕ) : ℝ :=
  W * ∑ r ∈ Finset.range (2 * L + 1),
    ((absPoly L).coeff r / W ^ r) * pairedSymmEst M r A B

/-- Per-symbol smooth 3-branch estimator combining light (`l1PolyLight`), heavy-close
(`l1PolyClose`), and heavy-far (`|A - B| / M`) branches. -/
noncomputable def l1SplitSym (M L : ℕ) (b logk : ℝ) (r₁ s₁ r₂ s₂ A B : ℕ) : ℝ :=
  let emp : ℝ := |(A : ℝ) - (B : ℝ)| / (M : ℝ)
  let wL : ℝ := l1WeightLight M b r₁ s₁
  let wC : ℝ := l1WeightClose M b logk r₁ s₁
  let gL : ℝ := l1GateLight M b r₂ s₂
  let gC : ℝ := l1GateClose M b logk r₁ s₁ A B
  let pL : ℝ := l1PolyLight M L b r₂ s₂
  let pC : ℝ := l1PolyClose M L (l1Width M b logk r₁ s₁) A B
  emp + wL * gL * (pL - emp) + wC * gC * (pC - emp)

theorem l1SplitSym_eq_convex (M L : ℕ) (b logk : ℝ) (r₁ s₁ r₂ s₂ A B : ℕ) :
    l1SplitSym M L b logk r₁ s₁ r₂ s₂ A B =
      l1WeightLight M b r₁ s₁ *
          (l1GateLight M b r₂ s₂ * l1PolyLight M L b r₂ s₂ +
            (1 - l1GateLight M b r₂ s₂) * (|(A : ℝ) - (B : ℝ)| / (M : ℝ))) +
        l1WeightClose M b logk r₁ s₁ *
          (l1GateClose M b logk r₁ s₁ A B * l1PolyClose M L (l1Width M b logk r₁ s₁) A B +
            (1 - l1GateClose M b logk r₁ s₁ A B) * (|(A : ℝ) - (B : ℝ)| / (M : ℝ))) +
        (1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁) *
          (|(A : ℝ) - (B : ℝ)| / (M : ℝ)) := by
  unfold l1SplitSym; dsimp only; ring

theorem l1EffSum_eq (M : ℕ) (b : ℝ) (r₁ s₁ : ℕ) :
    l1EffSum M b r₁ s₁ = max (b / 16) (((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) := by
  unfold l1EffSum; rfl

theorem l1Width_eq (M : ℕ) (b logk : ℝ) (r₁ s₁ : ℕ) :
    l1Width M b logk r₁ s₁ = 2048 * Real.sqrt (l1EffSum M b r₁ s₁ * logk / (M : ℝ)) := by
  unfold l1Width; rfl

theorem l1WeightLight_eq (M : ℕ) (b : ℝ) (r₁ s₁ : ℕ) :
    l1WeightLight M b r₁ s₁ = l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8)) := by
  unfold l1WeightLight; rfl

theorem l1WeightClose_eq (M : ℕ) (b logk : ℝ) (r₁ s₁ : ℕ) :
    l1WeightClose M b logk r₁ s₁ =
      (1 - l1WeightLight M b r₁ s₁) *
        l1Ramp ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (l1Width M b logk r₁ s₁ / 4)) := by
  unfold l1WeightClose; rfl

theorem l1GateLight_eq (M : ℕ) (b : ℝ) (r₂ s₂ : ℕ) :
    l1GateLight M b r₂ s₂ =
      l1Ramp (((r₂ : ℝ) / (M : ℝ)) / (4 * b)) * l1Ramp (((s₂ : ℝ) / (M : ℝ)) / (4 * b)) := by
  unfold l1GateLight; rfl

theorem l1GateClose_eq (M : ℕ) (b logk : ℝ) (r₁ s₁ A B : ℕ) :
    l1GateClose M b logk r₁ s₁ A B =
      l1Ramp ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * l1Width M b logk r₁ s₁)) *
        l1Ramp ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * l1EffSum M b r₁ s₁)) := by
  unfold l1GateClose; rfl

theorem l1PolyLight_eq (M L : ℕ) (b : ℝ) (r₂ s₂ : ℕ) :
    l1PolyLight M L b r₂ s₂ =
      b * ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
        (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j s₂ := by
  unfold l1PolyLight; rfl

theorem l1PolyClose_eq (M L : ℕ) (W : ℝ) (A B : ℕ) :
    l1PolyClose M L W A B =
      W * ∑ r ∈ Finset.range (2 * L + 1),
        ((absPoly L).coeff r / W ^ r) * pairedSymmEst M r A B := by
  unfold l1PolyClose; rfl

theorem l1SplitSym_eq (M L : ℕ) (b logk : ℝ) (r₁ s₁ r₂ s₂ A B : ℕ) :
    l1SplitSym M L b logk r₁ s₁ r₂ s₂ A B =
      |(A : ℝ) - (B : ℝ)| / (M : ℝ) +
        l1WeightLight M b r₁ s₁ * l1GateLight M b r₂ s₂ *
          (l1PolyLight M L b r₂ s₂ - |(A : ℝ) - (B : ℝ)| / (M : ℝ)) +
        l1WeightClose M b logk r₁ s₁ * l1GateClose M b logk r₁ s₁ A B *
          (l1PolyClose M L (l1Width M b logk r₁ s₁) A B - |(A : ℝ) - (B : ℝ)| / (M : ℝ)) := by
  unfold l1SplitSym; rfl

/-- Full 4-block sample-split `ℓ₁` estimator summed over `a : Fin k`. -/
noncomputable def l1SplitTotal {k M : ℕ} (L : ℕ) (b logk : ℝ)
    (x₁ y₁ x₂ y₂ : Fin M → Fin k) : ℝ :=
  ∑ a : Fin k, l1SplitSym M L b logk
    (occurrenceCount x₁ a) (occurrenceCount y₁ a)
    (occurrenceCount x₂ a) (occurrenceCount y₂ a)
    (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)

theorem l1SplitTotal_eq {k M : ℕ} (L : ℕ) (b logk : ℝ) (x₁ y₁ x₂ y₂ : Fin M → Fin k) :
    l1SplitTotal L b logk x₁ y₁ x₂ y₂ =
      ∑ a : Fin k, l1SplitSym M L b logk
        (occurrenceCount x₁ a) (occurrenceCount y₁ a)
        (occurrenceCount x₂ a) (occurrenceCount y₂ a)
        (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by
  unfold l1SplitTotal; rfl

/-- Universal smooth sample-split `ℓ₁`-distance estimator on `N` paired samples from `Fin k`,
requiring no knowledge of `ε`. -/
noncomputable def l1DistanceEstimator (k N : ℕ) (x y : Fin N → Fin k) : ℝ :=
  let M : ℕ := N / 2
  let L : ℕ := Nat.floor (Real.log (k : ℝ) / 800)
  let b : ℝ := (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ) / (M : ℝ)
  l1SplitTotal L b (Real.log (k : ℝ))
    (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
    (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩)

theorem l1DistanceEstimator_eq (k N : ℕ) (x y : Fin N → Fin k) :
    l1DistanceEstimator k N x y =
      let M : ℕ := N / 2
      let L : ℕ := Nat.floor (Real.log (k : ℝ) / 800)
      let b : ℝ := (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ) / (M : ℝ)
      l1SplitTotal L b (Real.log (k : ℝ))
        (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) := by
  unfold l1DistanceEstimator; rfl

/-! ### Part 3: Growth bounds and uniform bounded differences -/

private lemma pow43_le_rpow {k L : ℕ} (hk : 2 ≤ k) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800) :
    (43 : ℝ) ^ (4 * L) ≤ (k : ℝ) ^ (3 / 100 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h43 : (43 : ℝ) ≤ Real.exp 6 := by
    calc (43 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  calc (43 : ℝ) ^ (4 * L) ≤ (Real.exp 6) ^ (4 * L) := pow_le_pow_left₀ (by norm_num) h43 (4 * L)
    _ = Real.exp (((4 * L : ℕ) : ℝ) * 6) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((3 / 100 : ℝ) * Real.log (k : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; linarith
    _ = (k : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]

private lemma pow121_le_rpow {k L : ℕ} (hk : 2 ≤ k) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800) :
    (121 : ℝ) ^ (2 * L) ≤ (k : ℝ) ^ (3 / 100 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h121 : (121 : ℝ) ≤ Real.exp 7 := by
    calc (121 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 7
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  calc (121 : ℝ) ^ (2 * L) ≤ (Real.exp 7) ^ (2 * L) := pow_le_pow_left₀ (by norm_num) h121 (2 * L)
    _ = Real.exp (((2 * L : ℕ) : ℝ) * 7) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((3 / 100 : ℝ) * Real.log (k : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; linarith
    _ = (k : ℝ) ^ (3 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]

private lemma L_le_rpow {k L : ℕ} (hk : 2 ≤ k) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800) :
    (L : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (k : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have h1 : (1 / 100 : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos hu
    rw [Real.log_rpow hk_pos] at hlog; linarith
  linarith

private lemma L_mul_pow_le_rpow {k L : ℕ} (hk : 2 ≤ k) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800) :
    (L : ℝ) * (43 : ℝ) ^ (4 * L) ≤ (k : ℝ) ^ (1 / 25 : ℝ) ∧
    (L : ℝ) * (121 : ℝ) ^ (2 * L) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hprod : (k : ℝ) ^ (1 / 100 : ℝ) * (k : ℝ) ^ (3 / 100 : ℝ) = (k : ℝ) ^ (1 / 25 : ℝ) := by
    rw [← Real.rpow_add hk_pos]; norm_num
  constructor
  · calc (L : ℝ) * (43 : ℝ) ^ (4 * L)
        ≤ (k : ℝ) ^ (1 / 100 : ℝ) * (k : ℝ) ^ (3 / 100 : ℝ) :=
          mul_le_mul (L_le_rpow hk hL) (pow43_le_rpow hk hL) (by positivity) (by positivity)
      _ = (k : ℝ) ^ (1 / 25 : ℝ) := hprod
  · calc (L : ℝ) * (121 : ℝ) ^ (2 * L)
        ≤ (k : ℝ) ^ (1 / 100 : ℝ) * (k : ℝ) ^ (3 / 100 : ℝ) :=
          mul_le_mul (L_le_rpow hk hL) (pow121_le_rpow hk hL) (by positivity) (by positivity)
      _ = (k : ℝ) ^ (1 / 25 : ℝ) := hprod

theorem abs_l1PolyLight_le {k M L r₂ s₂ : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hr : (r₂ : ℝ) ≤ 5 * (M : ℝ) * b) (hs : (s₂ : ℝ) ≤ 5 * (M : ℝ) * b) :
    |l1PolyLight M L b r₂ s₂| ≤ 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  unfold l1PolyLight
  rw [abs_mul, abs_of_pos hb, show 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) =
    b * (4 * (k : ℝ) ^ (3 / 100 : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  calc |∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1), _|
      ≤ ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          |(absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j s₂| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hi hj
        have hfi : fallingEst M i r₂ ≤ (10 * b) ^ i := by
          refine (fallingEst_le_pow (by omega) (by omega) r₂).trans
            (pow_le_pow_left₀ (by positivity) ?_ i)
          rw [div_le_iff₀ hMpos]; linarith
        have hfj : fallingEst M j s₂ ≤ (10 * b) ^ j := by
          refine (fallingEst_le_pow (by omega) (by omega) s₂).trans
            (pow_le_pow_left₀ (by positivity) ?_ j)
          rw [div_le_iff₀ hMpos]; linarith
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hb _),
          abs_of_nonneg (fallingEst_nonneg M i r₂), abs_of_nonneg (fallingEst_nonneg M j s₂)]
        calc |absSubPoly2DCoeff L i j| / b ^ (i + j) * fallingEst M i r₂ * fallingEst M j s₂
            ≤ |absSubPoly2DCoeff L i j| / b ^ (i + j) * (10 * b) ^ i * (10 * b) ^ j :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfi (by positivity)) hfj
                (fallingEst_nonneg _ _ _) (by positivity)
          _ = |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) := by
              rw [mul_pow, mul_pow, pow_add, pow_add]; field_simp [hb.ne']
    _ ≤ 4 * (4 * (10 : ℝ) + 3) ^ (4 * L) := sum_abs_absSubPoly2DCoeff_le L (by norm_num)
    _ = 4 * (43 : ℝ) ^ (4 * L) := by norm_num
    _ ≤ 4 * (k : ℝ) ^ (3 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (pow43_le_rpow hk hL) (by norm_num)

theorem abs_l1PolyLight_step_left {k M L r₂ s₂ : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hr : (r₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1) (hs : (s₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1)
    (hMb : 100 ≤ (M : ℝ) * b) :
    |l1PolyLight M L b (r₂ + 1) s₂ - l1PolyLight M L b r₂ s₂| ≤
      8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_ge : (9 / 10 : ℝ) * (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast
    have : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hr10 : 2 * (r₂ : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 10 * b := by
    rw [div_le_iff₀ hM1pos]
    have hmb1 : (9 / 10 : ℝ) * ((M : ℝ) * b) ≤ ((M - 1 : ℕ) : ℝ) * b := by
      have := mul_le_mul_of_nonneg_right hM1_ge hb.le; linarith
    nlinarith [hmb1, hMb, hr]
  have hs10 : 2 * (s₂ : ℝ) / (M : ℝ) ≤ 10 * b := by
    rw [div_le_iff₀ hMpos]; linarith
  unfold l1PolyLight
  rw [← mul_sub, abs_mul, abs_of_pos hb, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (2 * L + 1),
      (∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i (r₂ + 1) * fallingEst M j s₂) -
      (∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j s₂) =
      ∑ j ∈ Finset.range (2 * L + 1),
        (absSubPoly2DCoeff L i j / b ^ (i + j)) *
          (fallingEst M i (r₂ + 1) - fallingEst M i r₂) * fallingEst M j s₂ := fun i _ => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_le :
      |∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) *
            (fallingEst M i (r₂ + 1) - fallingEst M i r₂) * fallingEst M j s₂| ≤
      ((2 * (L : ℝ)) / ((M : ℝ) * b)) *
        ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [Finset.mem_range] at hi hj
    cases i with
    | zero =>
      simp only [fallingEst_zero, sub_self, mul_zero, zero_mul, abs_zero]
      positivity
    | succ i' =>
      rw [fallingEst_succ_sub (by omega)]
      have hfi : fallingEst (M - 1) i' r₂ ≤ (10 * b) ^ i' :=
        (fallingEst_le_pow (by omega)
          (by omega) r₂).trans (pow_le_pow_left₀ (by positivity) hr10 i')
      have hfj : fallingEst M j s₂ ≤ (10 * b) ^ j :=
        (fallingEst_le_pow (by omega) (by omega) s₂).trans (pow_le_pow_left₀ (by positivity) hs10 j)
      have hi_le : ((i' + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : i' + 1 ≤ 2 * L)
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_div, abs_of_pos (pow_pos hb _),
        abs_of_pos (by positivity : (0 : ℝ) < ((i' + 1 : ℕ) : ℝ)), abs_of_pos hMpos,
        abs_of_nonneg (fallingEst_nonneg _ _ _), abs_of_nonneg (fallingEst_nonneg _ _ _)]
      have h10 : (1 : ℝ) ≤ 10 := by norm_num
      calc |absSubPoly2DCoeff L (i' + 1) j| / b ^ (i' + 1 + j) *
              (((i' + 1 : ℕ) : ℝ) / (M : ℝ) * fallingEst (M - 1) i' r₂) * fallingEst M j s₂
          ≤ |absSubPoly2DCoeff L (i' + 1) j| / b ^ (i' + 1 + j) *
              ((2 * (L : ℝ)) / (M : ℝ) * (10 * b) ^ i') * (10 * b) ^ j := by
            gcongr
            · exact fallingEst_nonneg _ _ _
            · exact fallingEst_nonneg _ _ _
        _ = (2 * (L : ℝ) / ((M : ℝ) * b)) * (|absSubPoly2DCoeff L (i' + 1) j| *
              (10 : ℝ) ^ (i' + j)) := by
            rw [mul_pow, mul_pow, pow_add, pow_add, pow_succ]; field_simp [hb.ne', hMpos.ne']; ring
        _ ≤ (2 * (L : ℝ) / ((M : ℝ) * b)) * (|absSubPoly2DCoeff L (i' + 1) j| *
              (10 : ℝ) ^ (i' + 1 + j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)) (by positivity)
  have hnorm : ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
      |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) ≤ 4 * (43 : ℝ) ^ (4 * L) := by
    simpa [show (4 * (10 : ℝ) + 3) = 43 by norm_num] using
      sum_abs_absSubPoly2DCoeff_le L (R := 10) (by norm_num)
  calc b * |∑ i ∈ Finset.range (2 * L + 1), _|
      ≤ b * ((2 * (L : ℝ) / ((M : ℝ) * b)) * (4 * (43 : ℝ) ^ (4 * L))) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
          hb.le
    _ = 8 * ((L : ℝ) * (43 : ℝ) ^ (4 * L)) / (M : ℝ) := by field_simp [hb.ne', hMpos.ne']; ring
    _ ≤ 8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (L_mul_pow_le_rpow hk hL).1 (by norm_num)) hMpos.le

theorem abs_l1PolyLight_step_right {k M L r₂ s₂ : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hr : (r₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1) (hs : (s₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1)
    (hMb : 100 ≤ (M : ℝ) * b) :
    |l1PolyLight M L b r₂ (s₂ + 1) - l1PolyLight M L b r₂ s₂| ≤
      8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_ge : (9 / 10 : ℝ) * (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast
    have : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hs10 : 2 * (s₂ : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 10 * b := by
    rw [div_le_iff₀ hM1pos]
    have hmb1 : (9 / 10 : ℝ) * ((M : ℝ) * b) ≤ ((M - 1 : ℕ) : ℝ) * b := by
      have := mul_le_mul_of_nonneg_right hM1_ge hb.le; linarith
    nlinarith [hmb1, hMb, hs]
  have hr10 : 2 * (r₂ : ℝ) / (M : ℝ) ≤ 10 * b := by
    rw [div_le_iff₀ hMpos]; linarith
  unfold l1PolyLight
  rw [← mul_sub, abs_mul, abs_of_pos hb, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (2 * L + 1),
      (∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j (s₂ + 1)) -
      (∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ * fallingEst M j s₂) =
      ∑ j ∈ Finset.range (2 * L + 1),
        (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ *
          (fallingEst M j (s₂ + 1) - fallingEst M j s₂) := fun i _ => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_le :
      |∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          (absSubPoly2DCoeff L i j / b ^ (i + j)) * fallingEst M i r₂ *
            (fallingEst M j (s₂ + 1) - fallingEst M j s₂)| ≤
      ((2 * (L : ℝ)) / ((M : ℝ) * b)) *
        ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
          |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [Finset.mem_range] at hi hj
    cases j with
    | zero =>
      simp only [fallingEst_zero, sub_self, mul_zero, abs_zero]
      positivity
    | succ j' =>
      rw [fallingEst_succ_sub (by omega)]
      have hfi : fallingEst M i r₂ ≤ (10 * b) ^ i :=
        (fallingEst_le_pow (by omega) (by omega) r₂).trans (pow_le_pow_left₀ (by positivity) hr10 i)
      have hfj : fallingEst (M - 1) j' s₂ ≤ (10 * b) ^ j' :=
        (fallingEst_le_pow (by omega)
          (by omega) s₂).trans (pow_le_pow_left₀ (by positivity) hs10 j')
      have hj_le : ((j' + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ 2 * L)
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_div, abs_of_pos (pow_pos hb _),
        abs_of_pos (by positivity : (0 : ℝ) < ((j' + 1 : ℕ) : ℝ)), abs_of_pos hMpos,
        abs_of_nonneg (fallingEst_nonneg _ _ _), abs_of_nonneg (fallingEst_nonneg _ _ _)]
      calc |absSubPoly2DCoeff L i (j' + 1)| / b ^ (i + (j' + 1)) * fallingEst M i r₂ *
              (((j' + 1 : ℕ) : ℝ) / (M : ℝ) * fallingEst (M - 1) j' s₂)
          ≤ |absSubPoly2DCoeff L i (j' + 1)| / b ^ (i + (j' + 1)) * (10 * b) ^ i *
              ((2 * (L : ℝ)) / (M : ℝ) * (10 * b) ^ j') := by
            gcongr
            · exact mul_nonneg (by positivity) (fallingEst_nonneg _ _ _)
            · exact fallingEst_nonneg _ _ _
        _ = (2 * (L : ℝ) / ((M : ℝ) * b)) * (|absSubPoly2DCoeff L i (j' + 1)| *
              (10 : ℝ) ^ (i + j')) := by
            rw [mul_pow, mul_pow, pow_add, pow_add, pow_succ]
            field_simp [hb.ne', hMpos.ne']; ring
        _ ≤ (2 * (L : ℝ) / ((M : ℝ) * b)) * (|absSubPoly2DCoeff L i (j' + 1)| *
              (10 : ℝ) ^ (i + (j' + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)) (by positivity)
  have hnorm : ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
      |absSubPoly2DCoeff L i j| * (10 : ℝ) ^ (i + j) ≤ 4 * (43 : ℝ) ^ (4 * L) := by
    simpa [show (4 * (10 : ℝ) + 3) = 43 by norm_num] using
      sum_abs_absSubPoly2DCoeff_le L (R := 10) (by norm_num)
  calc b * |∑ i ∈ Finset.range (2 * L + 1), _|
      ≤ b * ((2 * (L : ℝ) / ((M : ℝ) * b)) * (4 * (43 : ℝ) ^ (4 * L))) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
          hb.le
    _ = 8 * ((L : ℝ) * (43 : ℝ) ^ (4 * L)) / (M : ℝ) := by field_simp [hb.ne', hMpos.ne']; ring
    _ ≤ 8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (L_mul_pow_le_rpow hk hL).1 (by norm_num)) hMpos.le

theorem abs_l1PolyClose_le {k M L A B : ℕ} {W : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hW : 0 < W)
    (hdiff : |(A : ℝ) - (B : ℝ)| ≤ 5 * (M : ℝ) * W)
    (hsum : ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) ≤ 25 * (M : ℝ) ^ 2 * W ^ 2) :
    |l1PolyClose M L W A B| ≤ 2 * W * (k : ℝ) ^ (3 / 100 : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  unfold l1PolyClose
  rw [abs_mul, abs_of_pos hW, show 2 * W * (k : ℝ) ^ (3 / 100 : ℝ) =
    W * (2 * (k : ℝ) ^ (3 / 100 : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hW.le
  calc |∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) * pairedSymmEst M r A B|
      ≤ ∑ r ∈ Finset.range (2 * L + 1),
          |((absPoly L).coeff r / W ^ r) * pairedSymmEst M r A B| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (2 * L + 1), |(absPoly L).coeff r| * (60 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hsum_r : ((A : ℝ) + (B : ℝ)) * (r : ℝ) ≤ (M : ℝ) ^ 2 * (5 * W) ^ 2 := by
          have hrL : (r : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * L)
          calc ((A : ℝ) + (B : ℝ)) * (r : ℝ) ≤ ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hrL (by positivity)
            _ ≤ 25 * (M : ℝ) ^ 2 * W ^ 2 := hsum
            _ = (M : ℝ) ^ 2 * (5 * W) ^ 2 := by ring
        have hps := abs_pairedSymmEst_le_pow (N := M) (r := r) (W := 5 * W)
          (by omega) (by omega) (by positivity) (by linarith) hsum_r
        rw [abs_mul, abs_div, abs_of_pos (pow_pos hW r)]
        calc |(absPoly L).coeff r| / W ^ r * |pairedSymmEst M r A B|
            ≤ |(absPoly L).coeff r| / W ^ r * (12 * (5 * W)) ^ r :=
              mul_le_mul_of_nonneg_left hps (by positivity)
          _ = |(absPoly L).coeff r| * (60 : ℝ) ^ r := by
              rw [show 12 * (5 * W) = 60 * W by ring, mul_pow]
              field_simp [hW.ne']
    _ = polyNorm (absPoly L) 60 :=
      (polyNorm_eq_sum_of_natDegree_le (absPoly_natDegree_le L) 60).symm
    _ ≤ 2 * (2 * (60 : ℝ) + 1) ^ (2 * L) := polyNorm_absPoly_le L (by norm_num)
    _ = 2 * (121 : ℝ) ^ (2 * L) := by norm_num
    _ ≤ 2 * (k : ℝ) ^ (3 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (pow121_le_rpow hk hL) (by norm_num)

theorem abs_l1PolyClose_step_AB {k M L A B : ℕ} {W : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hW : 0 < W)
    (hdiff : |(A : ℝ) - (B : ℝ)| ≤ 5 * ((M - 1 : ℕ) : ℝ) * W)
    (hsum : ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) ≤ 25 * ((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2) :
    |l1PolyClose M L W (A + 1) B - l1PolyClose M L W A B| ≤
      4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) ∧
    |l1PolyClose M L W A (B + 1) - l1PolyClose M L W A B| ≤
      4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hboth : ∀ (sgn : ℝ) (f : ℕ → ℝ),
      |sgn| = 1 →
      f 0 = 0 →
      (∀ r' < 2 * L, f (r' + 1) =
        sgn * (((r' + 1 : ℕ) : ℝ) / (M : ℝ) * pairedSymmEst (M - 1) r' A B)) →
      |W * ∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) * f r| ≤
        4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    intro sgn f hsgn hf0 hfsucc
    rw [abs_mul, abs_of_pos hW]
    have hsum_le :
        |∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) * f r| ≤
        (2 * (L : ℝ) / ((M : ℝ) * W)) * polyNorm (absPoly L) 60 := by
      rw [polyNorm_eq_sum_of_natDegree_le (absPoly_natDegree_le L) 60, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [Finset.mem_range] at hr
      cases r with
      | zero => rw [hf0, mul_zero, abs_zero]; positivity
      | succ r' =>
        rw [hfsucc r' (by omega)]
        have hsum_r : ((A : ℝ) + (B : ℝ)) * (r' : ℝ) ≤ ((M - 1 : ℕ) : ℝ) ^ 2 * (5 * W) ^ 2 := by
          have hrL : (r' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : r' ≤ 2 * L)
          calc ((A : ℝ) + (B : ℝ)) * (r' : ℝ) ≤ ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hrL (by positivity)
            _ ≤ 25 * ((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2 := hsum
            _ = ((M - 1 : ℕ) : ℝ) ^ 2 * (5 * W) ^ 2 := by ring
        have hps := abs_pairedSymmEst_le_pow (N := M - 1) (r := r') (W := 5 * W)
          (by omega) (by omega) (by positivity) (by linarith) hsum_r
        have hr_le : ((r' + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
          exact_mod_cast (by omega : r' + 1 ≤ 2 * L)
        rw [abs_mul, abs_div, abs_mul, hsgn, one_mul, abs_mul, abs_div, abs_of_pos (pow_pos hW _),
          abs_of_pos (by positivity : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ)), abs_of_pos hMpos]
        calc |(absPoly L).coeff (r' + 1)| / W ^ (r' + 1) *
              (((r' + 1 : ℕ) : ℝ) / (M : ℝ) * |pairedSymmEst (M - 1) r' A B|)
            ≤ |(absPoly L).coeff (r' + 1)| / W ^ (r' + 1) *
              ((2 * (L : ℝ)) / (M : ℝ) * (12 * (5 * W)) ^ r') := by gcongr
          _ = (2 * (L : ℝ) / ((M : ℝ) * W)) * (|(absPoly L).coeff (r' + 1)| * (60 : ℝ) ^ r') := by
              rw [show 12 * (5 * W) = 60 * W by ring, mul_pow, pow_succ]
              field_simp [hW.ne', hMpos.ne']
          _ ≤ (2 * (L : ℝ) / ((M : ℝ) * W)) * (|(absPoly L).coeff (r' + 1)| * (60 : ℝ) ^ (r' +
            1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)) (by positivity)
    have hpn : polyNorm (absPoly L) 60 ≤ 2 * (121 : ℝ) ^ (2 * L) := by
      simpa [show (2 * (60 : ℝ) + 1) = 121 by norm_num] using
        polyNorm_absPoly_le L (R := 60) (by norm_num)
    calc W * |∑ r ∈ Finset.range (2 * L + 1), _|
        ≤ W * ((2 * (L : ℝ) / ((M : ℝ) * W)) * (2 * (121 : ℝ) ^ (2 * L))) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hpn (by positivity)))
            hW.le
      _ = 4 * ((L : ℝ) * (121 : ℝ) ^ (2 * L)) / (M : ℝ) := by field_simp [hW.ne', hMpos.ne']; ring
      _ ≤ 4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (L_mul_pow_le_rpow hk hL).2 (by norm_num)) hMpos.le
  constructor
  · have heq : l1PolyClose M L W (A + 1) B - l1PolyClose M L W A B =
        W * ∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) *
          (pairedSymmEst M r (A + 1) B - pairedSymmEst M r A B) := by
      unfold l1PolyClose; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact hboth 1 (fun r => pairedSymmEst M r (A + 1) B - pairedSymmEst M r A B) (by norm_num)
      (by simp [pairedSymmEst_zero]) (fun r' hr' => by
        rw [one_mul]; exact pairedSymmEst_succ_left (by omega) A B)
  · have heq : l1PolyClose M L W A (B + 1) - l1PolyClose M L W A B =
        W * ∑ r ∈ Finset.range (2 * L + 1), ((absPoly L).coeff r / W ^ r) *
          (pairedSymmEst M r A (B + 1) - pairedSymmEst M r A B) := by
      unfold l1PolyClose; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact hboth (-1) (fun r => pairedSymmEst M r A (B + 1) - pairedSymmEst M r A B) (by norm_num)
      (by simp [pairedSymmEst_zero]) (fun r' hr' => by
        rw [neg_one_mul]; exact pairedSymmEst_succ_right (by omega) A B)

private lemma abs_inv_pow_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    |(u ^ m)⁻¹ - (v ^ m)⁻¹| ≤ (m : ℝ) * |u - v| / (min u v) ^ (m + 1) := by
  have hmono : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (a ^ m)⁻¹ - (b ^ m)⁻¹ ≤ (m : ℝ) * (b - a) / a ^ (m + 1) := fun {a b} ha hab => by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hdiff : (a ^ m)⁻¹ - (b ^ m)⁻¹ =
      (a⁻¹ - b⁻¹) * ∑ j ∈ Finset.range m, a⁻¹ ^ j * b⁻¹ ^ (m - 1 - j) := by
      rw [← inv_pow, ← inv_pow, mul_comm, geom_sum₂_mul]
    rw [hdiff]
    have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha.ne', hb.ne']
    have h2 : a⁻¹ - b⁻¹ ≤ (b - a) / a ^ 2 := by
      rw [h1]; exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos ha) (by nlinarith)
    have hsum : ∑ j ∈ Finset.range m, a⁻¹ ^ j * b⁻¹ ^ (m - 1 - j) ≤ (m : ℝ) * (a ^ (m - 1))⁻¹ := by
      calc ∑ j ∈ Finset.range m, a⁻¹ ^ j * b⁻¹ ^ (m - 1 - j)
          ≤ ∑ j ∈ Finset.range m, a⁻¹ ^ j * a⁻¹ ^ (m - 1 - j) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha hab) _) (by positivity)
        _ = ∑ j ∈ Finset.range m, (a ^ (m - 1))⁻¹ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega, inv_pow]
        _ = (m : ℝ) * (a ^ (m - 1))⁻¹ := by simp
    cases m with
    | zero => simp
    | succ m' =>
      calc (a⁻¹ - b⁻¹) * ∑ j ∈ Finset.range (m' + 1), a⁻¹ ^ j * b⁻¹ ^ (m' + 1 - 1 - j)
          ≤ ((b - a) / a ^ 2) * (((m' + 1 : ℕ) : ℝ) * (a ^ m')⁻¹) :=
            mul_le_mul h2 hsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((m' + 1 : ℕ) : ℝ) * (b - a) / a ^ (m' + 1 + 1) := by
            rw [pow_succ, pow_succ]; field_simp [ha.ne']; ring
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (pow_pos hu m)
      (pow_le_pow_left₀ hu.le huv m))), abs_sub_comm u v, abs_of_nonneg (by linarith)]
    exact hmono hu huv
  · rw [min_eq_right hvu, abs_sub_comm (u ^ m)⁻¹, abs_of_nonneg (sub_nonneg.mpr
      (inv_anti₀ (pow_pos hv m) (pow_le_pow_left₀ hv.le hvu m))), abs_of_nonneg (by linarith)]
    exact hmono hv hvu

theorem abs_l1PolyClose_step_W {k M L A B : ℕ} {W₁ W₂ : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hdW : |W₁ - W₂| ≤ 6 / (M : ℝ))
    (hdiff : |(A : ℝ) - (B : ℝ)| ≤ 5 * (M : ℝ) * min W₁ W₂)
    (hsum : ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) ≤ 25 * (M : ℝ) ^ 2 * (min W₁ W₂) ^ 2) :
    |l1PolyClose M L W₁ A B - l1PolyClose M L W₂ A B| ≤
      24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  set u : ℝ := min W₁ W₂
  have hu : 0 < u := lt_min hW₁ hW₂
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hrewrite : l1PolyClose M L W₁ A B - l1PolyClose M L W₂ A B =
      ∑ r ∈ Finset.range (2 * L + 1),
        (absPoly L).coeff r * (W₁ / W₁ ^ r - W₂ / W₂ ^ r) * pairedSymmEst M r A B := by
    unfold l1PolyClose
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrewrite]
  have hsum_le :
      |∑ r ∈ Finset.range (2 * L + 1),
          (absPoly L).coeff r * (W₁ / W₁ ^ r - W₂ / W₂ ^ r) * pairedSymmEst M r A B| ≤
      (2 * (L : ℝ) * (6 / (M : ℝ))) * polyNorm (absPoly L) 60 := by
    rw [polyNorm_eq_sum_of_natDegree_le (absPoly_natDegree_le L) 60, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have hsum_r : ((A : ℝ) + (B : ℝ)) * (r : ℝ) ≤ (M : ℝ) ^ 2 * (5 * u) ^ 2 := by
      have hrL : (r : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * L)
      calc ((A : ℝ) + (B : ℝ)) * (r : ℝ) ≤ ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hrL (by positivity)
        _ ≤ 25 * (M : ℝ) ^ 2 * u ^ 2 := hsum
        _ = (M : ℝ) ^ 2 * (5 * u) ^ 2 := by ring
    have hps := abs_pairedSymmEst_le_pow (N := M) (r := r) (W := 5 * u)
      (by omega) (by omega) (by positivity) (by linarith) hsum_r
    rw [abs_mul, abs_mul]
    rcases r with _ | _ | r'
    · simp only [pow_zero, div_one, pairedSymmEst_zero, abs_one, mul_one]
      have hLge : (1 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * L)
      calc |(absPoly L).coeff 0| * |W₁ - W₂|
          ≤ |(absPoly L).coeff 0| * (6 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hdW (abs_nonneg _)
        _ = (1 * (6 / (M : ℝ))) * |(absPoly L).coeff 0| := by ring
        _ ≤ (2 * (L : ℝ) * (6 / (M : ℝ))) * |(absPoly L).coeff 0| := by gcongr
    · simp only [zero_add, pow_one, div_self hW₁.ne', div_self hW₂.ne', sub_self, abs_zero,
      mul_zero,
        zero_mul]
      positivity
    · have hw : W₁ / W₁ ^ (r' + 2) - W₂ / W₂ ^ (r' + 2) =
          (W₁ ^ (r' + 1))⁻¹ - (W₂ ^ (r' + 1))⁻¹ := by
        rw [pow_succ W₁, pow_succ W₂]
        field_simp [hW₁.ne', hW₂.ne']
      rw [hw]
      have hinv := abs_inv_pow_sub_le hW₁ hW₂ (r' + 1)
      have hr_le : ((r' + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : r' + 1 ≤ 2 * L)
      calc |(absPoly L).coeff (r' + 2)| * |(W₁ ^ (r' + 1))⁻¹ - (W₂ ^ (r' + 1))⁻¹| *
              |pairedSymmEst M (r' + 2) A B|
          ≤ |(absPoly L).coeff (r' + 2)| *
              (((r' + 1 : ℕ) : ℝ) * |W₁ - W₂| / u ^ (r' + 2)) * (12 * (5 * u)) ^ (r' + 2) := by
            gcongr
        _ ≤ |(absPoly L).coeff (r' + 2)| *
              (2 * (L : ℝ) * (6 / (M : ℝ)) / u ^ (r' + 2)) * (60 * u) ^ (r' + 2) := by
            rw [show 12 * (5 * u) = 60 * u by ring]; gcongr
        _ = (2 * (L : ℝ) * (6 / (M : ℝ))) *
              (|(absPoly L).coeff (r' + 2)| * (60 : ℝ) ^ (r' + 2)) := by
            rw [mul_pow]; field_simp [hu.ne']
  have hpn : polyNorm (absPoly L) 60 ≤ 2 * (121 : ℝ) ^ (2 * L) := by
    simpa [show (2 * (60 : ℝ) + 1) = 121 by norm_num] using
      polyNorm_absPoly_le L (R := 60) (by norm_num)
  calc _ ≤ (2 * (L : ℝ) * (6 / (M : ℝ))) * (2 * (121 : ℝ) ^ (2 * L)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hpn (by positivity))
    _ = 24 * ((L : ℝ) * (121 : ℝ) ^ (2 * L)) / (M : ℝ) := by ring
    _ ≤ 24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (L_mul_pow_le_rpow hk hL).2 (by norm_num)) hMpos.le


end

end Papers.arxiv_2403_09033
