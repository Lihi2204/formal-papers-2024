module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HyperbolicEntropy
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2403_05293.Defs
public import Papers.arxiv_2403_05293.Discretisation
public import Papers.arxiv_2403_05293.DiscreteTrajectory

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Implicit Bias of Stochastic Momentum Gradient Descent over Diagonal Linear Networks

This module completes the formalization of Section 4 ("Momentum SGD over Diagonal Linear
Networks") and Appendix D ("Discrete-Time Results") of Papazov, Pesme, and Flammarion
(`arXiv:2403.05293v1`), building on `Papers.arxiv_2403_05293.DiscreteTrajectory` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Infinite Bregman-ratio quantities & perturbed initialization**: `discreteBregmanTerm`,
  `discreteSPlus`, `discreteSMinus`, `discretePerturbedInit`.
- **Appendix E Lemma, Section 4 Lemma 2, and Theorem 2**:
  `lemma_convergence_alpha`, `lemma_discrete_I`, `balancedness_limit_eq`,
  `thm_main_mgd_general`.
- **Section 4 Corollary 3, sharpness counterexample, Appendix D.2 link, and
  intended-domain witness**: `cor_main_mgd`, `not_main_mgd_strict_of_interpolator_init`,
  `isEquivalent_bregmanRatioDiv_nhds_one`, `exp_neg_sub_mul_mgfStepSize_div_mgfLambda`,
  `tendsto_exp_neg_sub_div_mgfLambda_div_rpow`, `smgd_non_vacuity_witness`.
-/

public section

namespace Papers.arxiv_2403_05293

open Asymptotics Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 4. Convergence of Auxiliary Scales, Infinite Bregman Sums, and Theorem 2 -/

section DiscreteImplicitBias

private lemma tendsto_euclideanSpace_iff {d : ℕ} {α : Type*} {l : Filter α}
    (f : α → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto f l (𝓝 x) ↔ ∀ i : Fin d, Tendsto (fun k ↦ (f k).ofLp i) l (𝓝 (x.ofLp i)) := by
  constructor
  · intro h i
    exact (((EuclideanSpace.equiv (Fin d) ℝ).continuous.tendsto x).comp h |>
      tendsto_pi_nhds.mp) i
  · intro h
    have hp : Tendsto (fun k ↦ (EuclideanSpace.equiv (Fin d) ℝ) (f k)) l
        (𝓝 (EuclideanSpace.equiv (Fin d) ℝ x)) := tendsto_pi_nhds.mpr h
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hp

/-- Coordinatewise discrete Bregman-ratio summand
`r(w_{k+1, i} / w_{k, i}) + β * r(w_{k, i} / w_{k+1, i})`. -/
noncomputable def discreteBregmanTerm {d : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (k : ℕ) (i : Fin d) : ℝ :=
  bregmanRatioDiv ((w (k + 1)).ofLp i / (w k).ofLp i) +
    β * bregmanRatioDiv ((w k).ofLp i / (w (k + 1)).ofLp i)

theorem discreteBregmanTerm_def {d : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (k : ℕ) (i : Fin d) :
    discreteBregmanTerm w β k i =
      bregmanRatioDiv ((w (k + 1)).ofLp i / (w k).ofLp i) +
        β * bregmanRatioDiv ((w k).ofLp i / (w (k + 1)).ofLp i) := by rfl

/-- Discrete infinite Bregman-ratio sum `S_+`. -/
noncomputable def discreteSPlus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (1 / (1 - β)) * ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wPlus (u m) (v m)) β (k + 1) i

/-- Discrete infinite Bregman-ratio sum `S_-`. -/
noncomputable def discreteSMinus {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (1 / (1 - β)) * ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wMinus (u m) (v m)) β (k + 1) i

theorem discreteSPlus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    discreteSPlus u v β =
      WithLp.toLp 2 fun i ↦
        (1 / (1 - β)) * ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wPlus (u m) (v m)) β (k + 1) i := by
  rfl

theorem discreteSMinus_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    discreteSMinus u v β =
      WithLp.toLp 2 fun i ↦
        (1 / (1 - β)) *
          ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wMinus (u m) (v m)) β (k + 1) i := by
  rfl

@[simp, grind =]
theorem discreteSPlus_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (i : Fin d) :
    (discreteSPlus u v β).ofLp i =
      (1 / (1 - β)) * ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wPlus (u m) (v m)) β (k + 1) i := by
  rfl

@[simp, grind =]
theorem discreteSMinus_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) (i : Fin d) :
    (discreteSMinus u v β).ofLp i =
      (1 / (1 - β)) * ∑' k : ℕ, discreteBregmanTerm (fun m ↦ wMinus (u m) (v m)) β (k + 1) i := by
  rfl

/-- Perturbed initialization `\tilde{θ}_0 = (1/4) (w_{+,0}^2 ⊙ exp(-2 S_+) - w_{-,0}^2 ⊙
exp(-2 S_-))` from Theorem 2. -/
noncomputable def discretePerturbedInit {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (1 / 4 : ℝ) *
      ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i) -
        (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i))

theorem discretePerturbedInit_def {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    discretePerturbedInit u v β =
      WithLp.toLp 2 fun i ↦
        (1 / 4 : ℝ) *
          ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i) -
            (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i)) := by
  rfl

@[simp, grind =]
theorem discretePerturbedInit_ofLp {d : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (i : Fin d) :
    (discretePerturbedInit u v β).ofLp i =
      (1 / 4 : ℝ) *
        ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i) -
          (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i)) := by
  rfl

private lemma same_sign_eventually_of_tendsto_ne_zero {w : ℕ → ℝ} {wInf : ℝ}
    (hw : Tendsto w atTop (𝓝 wInf)) (hwInf : wInf ≠ 0) :
    ∃ N₀ : ℕ, ∀ k ≥ N₀, 0 < w k * wInf := by
  have hev : ∀ᶠ k in atTop, 0 < w k * wInf :=
    (hw.mul_const wInf).eventually (lt_mem_nhds (mul_self_pos.mpr hwInf))
  exact Filter.eventually_atTop.mp hev

private lemma div_pos_of_same_sign {a b c : ℝ} (ha : 0 < a * c) (hb : 0 < b * c) :
    0 < a / b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have ha' : a < 0 := by nlinarith
    have hb' : b < 0 := by nlinarith
    exact div_pos_of_neg_of_neg ha' hb'
  · linarith
  · have ha' : 0 < a := by nlinarith
    have hb' : 0 < b := by nlinarith
    exact div_pos ha' hb'

private lemma summable_and_tendsto_dbl_of_bounds {aP aM : ℕ → ℝ} {β M : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N₀ N₁ : ℕ}
    (hnn : ∀ k ≥ N₀ + 1, 0 ≤ aP k ∧ 0 ≤ aM k)
    (hub : ∀ N ≥ N₁,
      (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * aP k) +
        (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * aM k) ≤ M) :
    Summable (fun k : ℕ ↦ aP (k + 1)) ∧
      Tendsto (fun N ↦ ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * aP k)
        atTop (𝓝 ((1 / (1 - β)) * ∑' k : ℕ, aP (k + 1))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let B₀ : ℝ := (∑ k ∈ Finset.Icc 1 N₀, |aP k| + ∑ k ∈ Finset.Icc 1 N₀, |aM k|) / (1 - β)
  have hswap (a : ℕ → ℝ) (N : ℕ) :
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * a k =
        (1 / (1 - β)) * ∑ k ∈ Finset.Icc 1 N, (1 - β ^ (N + 1 - k)) * a k := by
    simpa only [smul_eq_mul] using sum_Icc_geom_swap a hβ1.ne N
  have hhead_bound (a : ℕ → ℝ) (N : ℕ) :
      -∑ k ∈ Finset.Icc 1 N₀, |a k| ≤
        ∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * a k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpow0 : 0 ≤ β ^ (N + 1 - k) := pow_nonneg hβ0 _
    have hpow1 : β ^ (N + 1 - k) ≤ 1 := pow_le_one₀ hβ0 hβ1.le
    have hw0 : 0 ≤ 1 - β ^ (N + 1 - k) := sub_nonneg.mpr hpow1
    have hw1 : 1 - β ^ (N + 1 - k) ≤ 1 := sub_le_self 1 hpow0
    have habs : |(1 - β ^ (N + 1 - k)) * a k| ≤ 1 * |a k| := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
    linarith [(abs_le.mp habs).1]
  have htail_bound (N : ℕ) (hN : max N₀ N₁ ≤ N) :
      ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k ≤ (1 - β) * (M + B₀) := by
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
    have hsplit (a : ℕ → ℝ) :
        ∑ k ∈ Finset.Icc 1 N, (1 - β ^ (N + 1 - k)) * a k =
          (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * a k) +
            ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * a k := by
      have h1 : Finset.Ico 1 (N₀ + 1) = Finset.Icc 1 N₀ := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have h2 : Finset.Ico (N₀ + 1) (N + 1) = Finset.Icc (N₀ + 1) N := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have h3 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h3, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ N₀ + 1) (by omega : N₀ + 1 ≤ N + 1),
        h1, h2]
    have hM_tail_nn : 0 ≤ ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aM k := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hk0 : N₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)) (hnn k hk0).2
    have hubN := hub N hN1
    rw [hswap aP N, hswap aM N, hsplit aP, hsplit aM] at hubN
    have hheadP := hhead_bound aP N
    have hheadM := hhead_bound aM N
    have hmul :
        (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aP k +
          ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k) +
        (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aM k +
          ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aM k) ≤ (1 - β) * M := by
      have hmul2 := mul_le_mul_of_nonneg_left hubN h1β.le
      have hsimp :
          (1 - β) *
            ((1 / (1 - β)) *
                (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aP k +
                  ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k) +
              (1 / (1 - β)) *
                (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aM k +
                  ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aM k)) =
            (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aP k +
              ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k) +
            (∑ k ∈ Finset.Icc 1 N₀, (1 - β ^ (N + 1 - k)) * aM k +
              ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aM k) := by
        field_simp [h1β.ne']
      linarith
    have hcomb :
        ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k ≤
          (1 - β) * M + (∑ k ∈ Finset.Icc 1 N₀, |aP k| + ∑ k ∈ Finset.Icc 1 N₀, |aM k|) := by
      linarith
    calc ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k
        ≤ (1 - β) * M + (∑ k ∈ Finset.Icc 1 N₀, |aP k| + ∑ k ∈ Finset.Icc 1 N₀, |aM k|) := hcomb
      _ = (1 - β) * (M + B₀) := by dsimp [B₀]; field_simp [h1β.ne']
  have hrange_bound (K : ℕ) : ∑ j ∈ Finset.range K, aP (j + (N₀ + 1)) ≤ M + B₀ := by
    let N := max (N₀ + K) N₁
    have hN : max N₀ N₁ ≤ N := max_le_max le_self_add le_rfl
    have hsub : Finset.Icc (N₀ + 1) (N₀ + K) ⊆ Finset.Icc (N₀ + 1) N := by
      intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
    have hshift :
        ∑ j ∈ Finset.range K, aP (j + (N₀ + 1)) =
          ∑ k ∈ Finset.Icc (N₀ + 1) (N₀ + K), aP k := by
      refine Finset.sum_bij (fun j _ ↦ j + (N₀ + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - (N₀ + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hterm :
        (1 - β) * ∑ k ∈ Finset.Icc (N₀ + 1) (N₀ + K), aP k ≤
          ∑ k ∈ Finset.Icc (N₀ + 1) (N₀ + K), (1 - β ^ (N + 1 - k)) * aP k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hpow_le : β ^ (N + 1 - k) ≤ β := by
        have hexp : 1 ≤ N + 1 - k := by have := le_max_left (N₀ + K) N₁; omega
        calc β ^ (N + 1 - k) ≤ β ^ 1 := pow_le_pow_of_le_one hβ0 hβ1.le hexp
          _ = β := pow_one β
      exact mul_le_mul_of_nonneg_right (by linarith) (hnn k hk.1).1
    have hsum_le :
        ∑ k ∈ Finset.Icc (N₀ + 1) (N₀ + K), (1 - β ^ (N + 1 - k)) * aP k ≤
          ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 - β ^ (N + 1 - k)) * aP k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
      simp only [Finset.mem_Icc] at hk
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)) (hnn k hk.1).1
    have hfinal : (1 - β) * ∑ j ∈ Finset.range K, aP (j + (N₀ + 1)) ≤ (1 - β) * (M + B₀) := by
      rw [hshift]
      exact hterm.trans (hsum_le.trans (htail_bound N hN))
    exact le_of_mul_le_mul_left hfinal h1β
  have hsum_tail : Summable (fun j : ℕ ↦ aP (j + (N₀ + 1))) :=
    summable_of_sum_range_le (fun j ↦ (hnn (j + (N₀ + 1)) (by omega)).1) hrange_bound
  have hsumP : Summable (fun k : ℕ ↦ aP (k + 1)) := by
    rw [← summable_nat_add_iff N₀]
    simpa only [add_assoc] using hsum_tail
  have hsum_abs : Summable (fun k : ℕ ↦ |aP (k + 1)|) := by
    rw [← summable_nat_add_iff N₀]
    refine hsum_tail.congr fun j ↦ ?_
    have hj : 0 ≤ aP (j + N₀ + 1) := (hnn (j + N₀ + 1) (by omega)).1
    rw [abs_of_nonneg hj, add_assoc]
  let f : ℕ → ℕ → ℝ := fun N k ↦ if k < N then (1 - β ^ (N - k)) * aP (k + 1) else 0
  have hlim_tsum : Tendsto (fun N ↦ ∑' k : ℕ, f N k) atTop (𝓝 (∑' k : ℕ, aP (k + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_abs (fun k ↦ ?_) ?_
    · have hpow : Tendsto (fun N ↦ β ^ (N - k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).comp (tendsto_sub_atTop_nat k)
      have h1 : Tendsto (fun N ↦ (1 - β ^ (N - k)) * aP (k + 1)) atTop
          (𝓝 ((1 - 0) * aP (k + 1))) := (tendsto_const_nhds.sub hpow).mul_const _
      rw [sub_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop k] with N hN
      simp [f, hN]
    · refine Eventually.of_forall fun N k ↦ ?_
      dsimp [f]
      split_ifs with hlt
      · rw [abs_mul]
        have hw0 : 0 ≤ 1 - β ^ (N - k) := sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)
        have hw1 : 1 - β ^ (N - k) ≤ 1 := sub_le_self 1 (pow_nonneg hβ0 _)
        rw [abs_of_nonneg hw0]
        exact mul_le_of_le_one_left (abs_nonneg _) hw1
      · simp
  have hlim_succ :
      Tendsto (fun N ↦ ∑ m ∈ Finset.Ico 1 (N + 1), ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * aP k)
        atTop (𝓝 ((1 / (1 - β)) * ∑' k : ℕ, aP (k + 1))) := by
    have hEq (N : ℕ) :
        ∑ m ∈ Finset.Ico 1 (N + 1), ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * aP k =
          (1 / (1 - β)) * ∑' k : ℕ, f N k := by
      have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco, hswap aP N]
      congr 1
      have htsum : ∑' k : ℕ, f N k = ∑ k ∈ Finset.range N, f N k := by
        refine tsum_eq_sum fun k hk ↦ ?_
        simp only [Finset.mem_range, not_lt] at hk
        simp [f, hk]
      rw [htsum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hlt : k - 1 < N := by omega
        simp only [f, hlt, ↓reduceIte, show N - (k - 1) = N + 1 - k by omega,
          show k - 1 + 1 = k by omega]
    simp_rw [hEq]
    exact tendsto_const_nhds.mul hlim_tsum
  exact ⟨hsumP, (tendsto_add_atTop_iff_nat 1).mp hlim_succ⟩

/-- **Appendix E Lemma**: under Assumptions 3 & 4
(`u_k → u_∞`, `v_k → v_∞`, `Δ_∞ > 0`) with `0 ≤ β < 1` and nonvanishing `w_{±, k}`,
the residues `Re(Q_{±, k})` are summable and `α_{±, N}^2` converge to strictly positive limits. -/
theorem lemma_convergence_alpha {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    Summable (fun k : ℕ ↦ (discreteQPlus u v β (k + 1) i).re) ∧
      Summable (fun k : ℕ ↦ (discreteQMinus u v β (k + 1) i).re) ∧
      Tendsto (fun N ↦ (discreteAlphaPlusSq u v β N).ofLp i) atTop
        (𝓝 ((wPlus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQPlus u v β (k + 1) i).re)))) ∧
      Tendsto (fun N ↦ (discreteAlphaMinusSq u v β N).ofLp i) atTop
        (𝓝 ((wMinus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQMinus u v β (k + 1) i).re)))) ∧
      0 < (wPlus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQPlus u v β (k + 1) i).re)) ∧
      0 < (wMinus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQMinus u v β (k + 1) i).re)) := by
  have hu_i := (tendsto_euclideanSpace_iff u uInf).mp hu i
  have hv_i := (tendsto_euclideanSpace_iff v vInf).mp hv i
  have hwP_lim : Tendsto (fun k ↦ (wPlus (u k) (v k)).ofLp i) atTop
      (𝓝 ((wPlus uInf vInf).ofLp i)) := by
    simpa only [wPlus_ofLp] using hu_i.add hv_i
  have hwM_lim : Tendsto (fun k ↦ (wMinus (u k) (v k)).ofLp i) atTop
      (𝓝 ((wMinus uInf vInf).ofLp i)) := by
    simpa only [wMinus_ofLp] using hu_i.sub hv_i
  have hΔInf_i := hΔInf i
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_pos, mul_ne_zero_iff] at hΔInf_i
  obtain ⟨NP, hNP⟩ := same_sign_eventually_of_tendsto_ne_zero hwP_lim hΔInf_i.1
  obtain ⟨NM, hNM⟩ := same_sign_eventually_of_tendsto_ne_zero hwM_lim hΔInf_i.2
  let N₀ := max NP NM
  have hnn : ∀ k ≥ N₀ + 1,
      0 ≤ (discreteQPlus u v β k i).re ∧ 0 ≤ (discreteQMinus u v β k i).re := fun k hk ↦ by
    have hk0 : N₀ ≤ k := by omega
    have hk1 : N₀ ≤ k + 1 := by omega
    have hk_sub : N₀ ≤ k - 1 := by omega
    rw [discreteQPlus_re β (fun m j ↦ (hne m j).1) k i,
      discreteQMinus_re β (fun m j ↦ (hne m j).2) k i]
    have hPpos1 : 0 < (wPlus (u (k + 1)) (v (k + 1))).ofLp i / (wPlus (u k) (v k)).ofLp i :=
      div_pos_of_same_sign (hNP _ (le_trans (le_max_left _ _) hk1))
        (hNP _ (le_trans (le_max_left _ _) hk0))
    have hPpos2 : 0 < (wPlus (u (k - 1)) (v (k - 1))).ofLp i / (wPlus (u k) (v k)).ofLp i :=
      div_pos_of_same_sign (hNP _ (le_trans (le_max_left _ _) hk_sub))
        (hNP _ (le_trans (le_max_left _ _) hk0))
    have hMpos1 : 0 < (wMinus (u (k + 1)) (v (k + 1))).ofLp i / (wMinus (u k) (v k)).ofLp i :=
      div_pos_of_same_sign (hNM _ (le_trans (le_max_right _ _) hk1))
        (hNM _ (le_trans (le_max_right _ _) hk0))
    have hMpos2 : 0 < (wMinus (u (k - 1)) (v (k - 1))).ofLp i / (wMinus (u k) (v k)).ofLp i :=
      div_pos_of_same_sign (hNM _ (le_trans (le_max_right _ _) hk_sub))
        (hNM _ (le_trans (le_max_right _ _) hk0))
    exact ⟨add_nonneg (bregmanRatioDiv_nonneg_of_pos hPpos1)
        (mul_nonneg hβ0 (bregmanRatioDiv_nonneg_of_pos hPpos2)),
      add_nonneg (bregmanRatioDiv_nonneg_of_pos hMpos1)
        (mul_nonneg hβ0 (bregmanRatioDiv_nonneg_of_pos hMpos2))⟩
  have hΔ_lim : Tendsto (fun k ↦ (balancedness (u k) (v k)).ofLp i) atTop
      (𝓝 ((balancedness uInf vInf).ofLp i)) := by
    simp only [balancedness_ofLp]
    exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
  have hΔ_lb : ∃ N₁ : ℕ, ∀ N ≥ N₁,
      (balancedness uInf vInf).ofLp i / 2 ≤ (balancedness (u (N + 1)) (v (N + 1))).ofLp i := by
    have hev := (hΔ_lim.comp (tendsto_add_atTop_nat 1)).eventually
      (Ici_mem_nhds (by linarith [hΔInf i] :
        (balancedness uInf vInf).ofLp i / 2 < (balancedness uInf vInf).ofLp i))
    exact Filter.eventually_atTop.mp hev
  rcases hΔ_lb with ⟨N₁, hN₁⟩
  let c₀ : ℝ := (wPlus (u 0) (v 0)).ofLp i ^ 2 * (wMinus (u 0) (v 0)).ofLp i ^ 2
  have hc₀ : 0 < c₀ := mul_pos (sq_pos_iff.mpr (hne 0 i).1) (sq_pos_iff.mpr (hne 0 i).2)
  let c₁ : ℝ := ((balancedness uInf vInf).ofLp i / 2) ^ 2
  have hc₁ : 0 < c₁ := sq_pos_iff.mpr (by linarith [hΔInf i])
  let M : ℝ := -Real.log (c₁ / c₀) / 2
  have hub : ∀ N ≥ N₁,
      (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (discreteQPlus u v β k i).re) +
        (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (discreteQMinus u v β k i).re) ≤ M := by
    intro N hN
    have hΔN := balancedness_ofLp_eq_sqrt_discreteAlphaSq hTraj hne (N + 1) i
    have hPnn : 0 ≤ (discreteAlphaPlusSq u v β (N + 1)).ofLp i := by
      rw [discreteAlphaPlusSq_ofLp]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hMnn : 0 ≤ (discreteAlphaMinusSq u v β (N + 1)).ofLp i := by
      rw [discreteAlphaMinusSq_ofLp]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hsq : (balancedness (u (N + 1)) (v (N + 1))).ofLp i ^ 2 =
        c₀ * Real.exp (-2 *
          ((∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
              β ^ (m - k) * (discreteQPlus u v β k i).re) +
            (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
              β ^ (m - k) * (discreteQMinus u v β k i).re))) := by
      rw [hΔN, mul_pow, Real.sq_sqrt hPnn, Real.sq_sqrt hMnn, discreteAlphaPlusSq_ofLp,
        discreteAlphaMinusSq_ofLp]
      have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco, mul_mul_mul_comm, ← Real.exp_add]
      dsimp [c₀]; congr 2; ring
    have hc₁_le : c₁ ≤ (balancedness (u (N + 1)) (v (N + 1))).ofLp i ^ 2 := by
      have h0 : 0 ≤ (balancedness uInf vInf).ofLp i / 2 := by linarith [hΔInf i]
      exact pow_le_pow_left₀ h0 (hN₁ N hN) 2
    rw [hsq] at hc₁_le
    have hexp_ge : c₁ / c₀ ≤ Real.exp (-2 *
        ((∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
            β ^ (m - k) * (discreteQPlus u v β k i).re) +
          (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
            β ^ (m - k) * (discreteQMinus u v β k i).re))) :=
      (div_le_iff₀ hc₀).mpr (by linarith)
    have hlog := Real.log_le_log (div_pos hc₁ hc₀) hexp_ge
    rw [Real.log_exp] at hlog
    dsimp [M]; linarith
  have hP := summable_and_tendsto_dbl_of_bounds hβ0 hβ1 hnn hub
  have hnn' : ∀ k ≥ N₀ + 1,
      0 ≤ (discreteQMinus u v β k i).re ∧ 0 ≤ (discreteQPlus u v β k i).re :=
    fun k hk ↦ (hnn k hk).symm
  have hub' : ∀ N ≥ N₁,
      (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m, β ^ (m - k) * (discreteQMinus u v β k i).re) +
        (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 m,
          β ^ (m - k) * (discreteQPlus u v β k i).re) ≤ M :=
    fun N hN ↦ by linarith [hub N hN]
  have hM := summable_and_tendsto_dbl_of_bounds hβ0 hβ1 hnn' hub'
  have hαP : Tendsto (fun N ↦ (discreteAlphaPlusSq u v β N).ofLp i) atTop
      (𝓝 ((wPlus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQPlus u v β (k + 1) i).re)))) := by
    simp_rw [discreteAlphaPlusSq_ofLp]
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hP.2))
  have hαM : Tendsto (fun N ↦ (discreteAlphaMinusSq u v β N).ofLp i) atTop
      (𝓝 ((wMinus (u 0) (v 0)).ofLp i ^ 2 *
        Real.exp (-2 * ((1 / (1 - β)) * ∑' k : ℕ, (discreteQMinus u v β (k + 1) i).re)))) := by
    simp_rw [discreteAlphaMinusSq_ofLp]
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hM.2))
  exact ⟨hP.1, hM.1, hαP, hαM,
    mul_pos (sq_pos_iff.mpr (hne 0 i).1) (Real.exp_pos _),
    mul_pos (sq_pos_iff.mpr (hne 0 i).2) (Real.exp_pos _)⟩

private lemma bregman_tsum_eq_discreteQ_tsum {w : ℕ → ℝ} {β wInf : ℝ} (hβ0 : 0 ≤ β)
    (hw1 : w 1 = w 0) (hne : ∀ k, w k ≠ 0) (hw : Tendsto w atTop (𝓝 wInf)) (hwInf : wInf ≠ 0)
    (hsumQ : Summable (fun k : ℕ ↦
      bregmanRatioDiv (w (k + 2) / w (k + 1)) + β * bregmanRatioDiv (w k / w (k + 1)))) :
    Summable (fun k : ℕ ↦
        bregmanRatioDiv (w (k + 2) / w (k + 1)) + β * bregmanRatioDiv (w (k + 1) / w (k + 2))) ∧
      (∑' k : ℕ, (bregmanRatioDiv (w (k + 2) / w (k + 1)) +
          β * bregmanRatioDiv (w (k + 1) / w (k + 2)))) =
        ∑' k : ℕ, (bregmanRatioDiv (w (k + 2) / w (k + 1)) +
          β * bregmanRatioDiv (w k / w (k + 1))) := by
  let q : ℕ → ℝ := fun k ↦
    bregmanRatioDiv (w (k + 1) / w k) + β * bregmanRatioDiv (w (k - 1) / w k)
  let t : ℕ → ℝ := fun k ↦
    bregmanRatioDiv (w (k + 1) / w k) + β * bregmanRatioDiv (w k / w (k + 1))
  have hid (N : ℕ) :
      ∑ k ∈ Finset.range N, t (k + 1) =
        (∑ k ∈ Finset.range N, q (k + 1)) + β * bregmanRatioDiv (w N / w (N + 1)) := by
    induction N with
    | zero => simp [hw1, div_self (hne 0)]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      dsimp [q, t]
      ring
  have hdiv_lim : Tendsto (fun N ↦ w N / w (N + 1)) atTop (𝓝 1) := by
    have h := hw.div (hw.comp (tendsto_add_atTop_nat 1)) hwInf
    rwa [div_self hwInf] at h
  have hr_cont : ContinuousAt bregmanRatioDiv 1 := by
    have h1 : bregmanRatioDiv = fun z ↦ (z - 1) - Real.log |z| := funext bregmanRatioDiv_def
    rw [h1]
    exact (continuousAt_id.sub continuousAt_const).sub
      ((Real.continuousAt_log (by norm_num : |(1 : ℝ)| ≠ 0)).comp continuous_abs.continuousAt)
  have hrem_lim : Tendsto (fun N ↦ β * bregmanRatioDiv (w N / w (N + 1))) atTop (𝓝 0) := by
    have h := (hr_cont.tendsto.comp hdiv_lim).const_mul β
    rwa [bregmanRatioDiv_one, mul_zero] at h
  have hq_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, q (k + 1)) atTop
      (𝓝 (∑' k : ℕ, q (k + 1))) := by
    simpa only [q, Nat.add_sub_cancel] using hsumQ.hasSum.tendsto_sum_nat
  have ht_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t (k + 1)) atTop
      (𝓝 (∑' k : ℕ, q (k + 1))) := by
    have h := (hq_lim.add hrem_lim).congr (fun N ↦ (hid N).symm)
    rwa [add_zero] at h
  obtain ⟨N₀, hN₀⟩ := same_sign_eventually_of_tendsto_ne_zero hw hwInf
  have ht_nonneg : ∀ k ≥ N₀, 0 ≤ t (k + 1) := by
    intro k hk
    have h1 : 0 < w (k + 2) / w (k + 1) :=
      div_pos_of_same_sign (hN₀ _ (by omega)) (hN₀ _ (by omega))
    have h2 : 0 < w (k + 1) / w (k + 2) :=
      div_pos_of_same_sign (hN₀ _ (by omega)) (hN₀ _ (by omega))
    exact add_nonneg (bregmanRatioDiv_nonneg_of_pos h1)
      (mul_nonneg hβ0 (bregmanRatioDiv_nonneg_of_pos h2))
  have hbdd : ∃ C : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.range N, t (k + N₀ + 1) ≤ C := by
    have hev := ht_lim.eventually (Iic_mem_nhds (lt_add_one (∑' k : ℕ, q (k + 1))))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
    refine ⟨(∑' k : ℕ, q (k + 1)) + 1 - ∑ k ∈ Finset.range N₀, t (k + 1) +
        ∑ k ∈ Finset.range N₁, |t (k + N₀ + 1)|, fun N ↦ ?_⟩
    rcases le_or_gt N N₁ with hlt | hge
    · calc ∑ k ∈ Finset.range N, t (k + N₀ + 1)
          ≤ ∑ k ∈ Finset.range N, |t (k + N₀ + 1)| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ ≤ ∑ k ∈ Finset.range N₁, |t (k + N₀ + 1)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ ↦ abs_nonneg _
        _ ≤ _ := by
            have h0 : 0 ≤ (∑' k : ℕ, q (k + 1)) + 1 - ∑ k ∈ Finset.range N₀, t (k + 1) := by
              have hmono : ∑ k ∈ Finset.range N₀, t (k + 1) ≤
                  ∑ k ∈ Finset.range (max N₀ N₁), t (k + 1) := by
                have hdiff : ∑ k ∈ Finset.range (max N₀ N₁), t (k + 1) -
                    ∑ k ∈ Finset.range N₀, t (k + 1) =
                    ∑ k ∈ Finset.Ico N₀ (max N₀ N₁), t (k + 1) := by
                  rw [← Finset.sum_range_add_sum_Ico _ (le_max_left N₀ N₁)]; ring
                have hnn_ico : 0 ≤ ∑ k ∈ Finset.Ico N₀ (max N₀ N₁), t (k + 1) :=
                  Finset.sum_nonneg fun k hk ↦ ht_nonneg k (Finset.mem_Ico.mp hk).1
                linarith
              linarith [hN₁ (max N₀ N₁) (le_max_right _ _)]
            linarith
    · have hle : N₁ ≤ N + N₀ := by omega
      have hsplit :
          ∑ k ∈ Finset.range N, t (k + N₀ + 1) =
            ∑ k ∈ Finset.range (N + N₀), t (k + 1) - ∑ k ∈ Finset.range N₀, t (k + 1) := by
        have hIco : ∑ k ∈ Finset.range (N + N₀), t (k + 1) =
            ∑ k ∈ Finset.range N₀, t (k + 1) + ∑ k ∈ Finset.Ico N₀ (N + N₀), t (k + 1) :=
          (Finset.sum_range_add_sum_Ico _ (Nat.le_add_left N₀ N)).symm
        have hshift :
            ∑ k ∈ Finset.range N, t (k + N₀ + 1) = ∑ k ∈ Finset.Ico N₀ (N + N₀), t (k + 1) := by
          refine Finset.sum_bij (fun k _ ↦ k + N₀) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
          · intro k₁ _ k₂ _ heq; omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            exact ⟨k - N₀, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; simp only [add_assoc]
        rw [hshift, hIco]; ring
      have h0 : 0 ≤ ∑ k ∈ Finset.range N₁, |t (k + N₀ + 1)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hN₁ (N + N₀) hle]
  rcases hbdd with ⟨C, hC⟩
  have hsum_tail : Summable (fun j : ℕ ↦ t (j + N₀ + 1)) :=
    summable_of_sum_range_le (fun j ↦ ht_nonneg (j + N₀) le_add_self) hC
  have hsum_t : Summable (fun k : ℕ ↦ t (k + 1)) := by
    rw [← summable_nat_add_iff N₀]
    exact hsum_tail.congr fun j ↦ by simp only [add_assoc]
  have htsum_eq : ∑' k : ℕ, t (k + 1) = ∑' k : ℕ, q (k + 1) :=
    tendsto_nhds_unique hsum_t.hasSum.tendsto_sum_nat ht_lim
  refine ⟨?_, ?_⟩
  · simpa only [t] using hsum_t
  · simpa only [t, q, Nat.add_sub_cancel] using htsum_eq

/-- **Section 4 Lemma 2**: under Assumptions 3 & 4 with `0 ≤ β < 1`
and nonvanishing `w_{±, k}`, both discrete infinite Bregman-ratio series `S_+` and `S_-` converge
unconditionally and match the `Re(Q_{±, k})` series. -/
theorem lemma_discrete_I {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    Summable (fun k : ℕ ↦ discreteBregmanTerm (fun m ↦ wPlus (u m) (v m)) β (k + 1) i) ∧
      Summable (fun k : ℕ ↦ discreteBregmanTerm (fun m ↦ wMinus (u m) (v m)) β (k + 1) i) ∧
      (discreteSPlus u v β).ofLp i =
        (1 / (1 - β)) * ∑' k : ℕ, (discreteQPlus u v β (k + 1) i).re ∧
      (discreteSMinus u v β).ofLp i =
        (1 / (1 - β)) * ∑' k : ℕ, (discreteQMinus u v β (k + 1) i).re := by
  have hconv := lemma_convergence_alpha hβ0 hβ1 hTraj hne hu hv hΔInf i
  have hu_i := (tendsto_euclideanSpace_iff u uInf).mp hu i
  have hv_i := (tendsto_euclideanSpace_iff v vInf).mp hv i
  have hwP_lim : Tendsto (fun k ↦ (wPlus (u k) (v k)).ofLp i) atTop
      (𝓝 ((wPlus uInf vInf).ofLp i)) := by
    simpa only [wPlus_ofLp] using hu_i.add hv_i
  have hwM_lim : Tendsto (fun k ↦ (wMinus (u k) (v k)).ofLp i) atTop
      (𝓝 ((wMinus uInf vInf).ofLp i)) := by
    simpa only [wMinus_ofLp] using hu_i.sub hv_i
  have hΔInf_i := hΔInf i
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_pos, mul_ne_zero_iff] at hΔInf_i
  have hqP_eq (k : ℕ) : (discreteQPlus u v β (k + 1) i).re =
      bregmanRatioDiv ((wPlus (u (k + 2)) (v (k + 2))).ofLp i /
        (wPlus (u (k + 1)) (v (k + 1))).ofLp i) +
      β * bregmanRatioDiv ((wPlus (u k) (v k)).ofLp i /
        (wPlus (u (k + 1)) (v (k + 1))).ofLp i) := by
    rw [discreteQPlus_re β (fun m j ↦ (hne m j).1) (k + 1) i, Nat.add_sub_cancel]
  have hqM_eq (k : ℕ) : (discreteQMinus u v β (k + 1) i).re =
      bregmanRatioDiv ((wMinus (u (k + 2)) (v (k + 2))).ofLp i /
        (wMinus (u (k + 1)) (v (k + 1))).ofLp i) +
      β * bregmanRatioDiv ((wMinus (u k) (v k)).ofLp i /
        (wMinus (u (k + 1)) (v (k + 1))).ofLp i) := by
    rw [discreteQMinus_re β (fun m j ↦ (hne m j).2) (k + 1) i, Nat.add_sub_cancel]
  have hP := bregman_tsum_eq_discreteQ_tsum hβ0
    (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hTraj.wPlus_one)
    (fun k ↦ (hne k i).1) hwP_lim hΔInf_i.1 (hconv.1.congr fun k ↦ hqP_eq k)
  have hM := bregman_tsum_eq_discreteQ_tsum hβ0
    (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hTraj.wMinus_one)
    (fun k ↦ (hne k i).2) hwM_lim hΔInf_i.2 (hconv.2.1.congr fun k ↦ hqM_eq k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [discreteBregmanTerm_def] using hP.1
  · simpa only [discreteBregmanTerm_def] using hM.1
  · rw [discreteSPlus_ofLp]
    congr 1
    simpa only [discreteBregmanTerm_def, hqP_eq] using hP.2
  · rw [discreteSMinus_ofLp]
    congr 1
    simpa only [discreteBregmanTerm_def, hqM_eq] using hM.2

/-- Asymptotic balancedness formula `Δ_∞ = Δ_0 ⊙ exp(-(S_+ + S_-))` under Assumptions 3 & 4. -/
theorem balancedness_limit_eq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    (balancedness uInf vInf).ofLp i =
      (balancedness (u 0) (v 0)).ofLp i *
        Real.exp (-((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i)) := by
  have hconv := lemma_convergence_alpha hβ0 hβ1 hTraj hne hu hv hΔInf i
  have hI := lemma_discrete_I hβ0 hβ1 hTraj hne hu hv hΔInf i
  have hαP : Tendsto (fun N ↦ (discreteAlphaPlusSq u v β N).ofLp i) atTop
      (𝓝 ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i))) := by
    simpa only [← hI.2.2.1] using hconv.2.2.1
  have hαM : Tendsto (fun N ↦ (discreteAlphaMinusSq u v β N).ofLp i) atTop
      (𝓝 ((wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i))) := by
    simpa only [← hI.2.2.2] using hconv.2.2.2.1
  have hsqrt :
      Tendsto (fun N ↦ √((discreteAlphaPlusSq u v β N).ofLp i) *
          √((discreteAlphaMinusSq u v β N).ofLp i)) atTop
        (𝓝 (√((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i)) *
          √((wMinus (u 0) (v 0)).ofLp i ^ 2 *
            Real.exp (-2 * (discreteSMinus u v β).ofLp i)))) :=
    hαP.sqrt.mul hαM.sqrt
  have hΔ_lim : Tendsto (fun N ↦ (balancedness (u N) (v N)).ofLp i) atTop
      (𝓝 ((balancedness uInf vInf).ofLp i)) := by
    have hu_i := (tendsto_euclideanSpace_iff u uInf).mp hu i
    have hv_i := (tendsto_euclideanSpace_iff v vInf).mp hv i
    simp only [balancedness_ofLp]
    exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
  have heq_seq : ∀ N, (balancedness (u N) (v N)).ofLp i =
      √((discreteAlphaPlusSq u v β N).ofLp i) * √((discreteAlphaMinusSq u v β N).ofLp i) :=
    fun N ↦ balancedness_ofLp_eq_sqrt_discreteAlphaSq hTraj hne N i
  have hlim_eq := tendsto_nhds_unique hΔ_lim (hsqrt.congr fun N ↦ (heq_seq N).symm)
  rw [hlim_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    show -2 * (discreteSPlus u v β).ofLp i =
      -(discreteSPlus u v β).ofLp i + -(discreteSPlus u v β).ofLp i by ring,
    show -2 * (discreteSMinus u v β).ofLp i =
      -(discreteSMinus u v β).ofLp i + -(discreteSMinus u v β).ofLp i by ring,
    Real.exp_add, Real.exp_add, ← sq, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (Real.exp_pos _).le,
    balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_mul,
    show -((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i) =
      -(discreteSPlus u v β).ofLp i + -(discreteSMinus u v β).ofLp i by ring, Real.exp_add]
  ring

/-- **Section 4 Theorem 2**: under Assumptions 3 & 4 with `γ > 0`,
`0 ≤ β < 1`, nonvanishing `w_{±, k}`, and nonempty batches visiting every coordinate infinitely
often, the limiting predictor `θ_∞ = u_∞ ⊙ v_∞` interpolates the dataset, satisfies
`Δ_∞ = Δ_0 ⊙ exp(-(S_+ + S_-))`, and is the unique `hyperbolicBregmanDiv Δ_∞ · θ̃_0` minimizer
over `interpolatorSet X y`. -/
theorem thm_main_mgd_general {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} (hS : (interpolatorSet X y).Nonempty) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hB_ne : ∀ k, (B k).Nonempty) (hB_freq : ∀ i : Fin n, ∃ᶠ k in atTop, i ∈ B k)
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    predictor uInf vInf ∈ interpolatorSet X y ∧
      (∀ i, (balancedness uInf vInf).ofLp i =
        (balancedness (u 0) (v 0)).ofLp i *
          Real.exp (-((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i))) ∧
      IsMinOn (fun θStar ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θStar
        (discretePerturbedInit u v β)) (interpolatorSet X y) (predictor uInf vInf) ∧
      (∀ θStar ∈ interpolatorSet X y,
        IsMinOn (fun θ ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θ
          (discretePerturbedInit u v β)) (interpolatorSet X y) θStar →
          θStar = predictor uInf vInf) := by
  have hInterp : predictor uInf vInf ∈ interpolatorSet X y :=
    smgd_limit_mem_interpolatorSet hS hγ.ne' hB_ne hB_freq hTraj hu hv hΔInf
  have hBal : ∀ i, (balancedness uInf vInf).ofLp i =
      (balancedness (u 0) (v 0)).ofLp i *
        Real.exp (-((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i)) :=
    fun i ↦ balancedness_limit_eq hβ0 hβ1 hTraj hne hu hv hΔInf i
  have hPhi_lim : Tendsto (fun N ↦ discretePhi u v β N) atTop
      (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
        (discretePerturbedInit u v β))) := by
    rw [tendsto_euclideanSpace_iff]
    intro i
    have hconv := lemma_convergence_alpha hβ0 hβ1 hTraj hne hu hv hΔInf i
    have hI := lemma_discrete_I hβ0 hβ1 hTraj hne hu hv hΔInf i
    have hαP : Tendsto (fun N ↦ (discreteAlphaPlusSq u v β N).ofLp i) atTop
        (𝓝 ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i))) := by
      simpa only [← hI.2.2.1] using hconv.2.2.1
    have hαM : Tendsto (fun N ↦ (discreteAlphaMinusSq u v β N).ofLp i) atTop
        (𝓝 ((wMinus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * (discreteSMinus u v β).ofLp i))) := by
      simpa only [← hI.2.2.2] using hconv.2.2.2.1
    have hΔ_lim : Tendsto (fun N ↦ (balancedness (u N) (v N)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      have hu_i := (tendsto_euclideanSpace_iff u uInf).mp hu i
      have hv_i := (tendsto_euclideanSpace_iff v vInf).mp hv i
      simp only [balancedness_ofLp]
      exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    have hphiN_lim :
        Tendsto (fun N ↦ (discretePhi u v β N).ofLp i) atTop
          (𝓝 ((1 / 2 : ℝ) * Real.arsinh
            (((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i) -
              (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i)) /
              (2 * (balancedness uInf vInf).ofLp i)))) := by
      simp_rw [discretePhi_ofLp]
      exact tendsto_const_nhds.mul (Real.continuous_arsinh.continuousAt.tendsto.comp
        ((hαP.sub hαM).div (tendsto_const_nhds.mul hΔ_lim) (by linarith [hΔInf i])))
    have hlim_eq :
        (1 / 2 : ℝ) * Real.arsinh
            (((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i) -
              (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i)) /
              (2 * (balancedness uInf vInf).ofLp i)) =
          (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (discretePerturbedInit u v β)).ofLp i := by
      let aP : ℝ := |(wPlus (u 0) (v 0)).ofLp i| * Real.exp (-(discreteSPlus u v β).ofLp i)
      let aM : ℝ := |(wMinus (u 0) (v 0)).ofLp i| * Real.exp (-(discreteSMinus u v β).ofLp i)
      have haPsq : aP ^ 2 = (wPlus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * (discreteSPlus u v β).ofLp i) := by
        dsimp [aP]
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have haMsq : aM ^ 2 = (wMinus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * (discreteSMinus u v β).ofLp i) := by
        dsimp [aM]
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hΔeq : |aP * aM| = (balancedness uInf vInf).ofLp i := by
        dsimp [aP, aM]
        rw [hBal i, balancedness_ofLp_eq_abs_wPlus_mul_wMinus]
        have hpos : 0 ≤ |(wPlus (u 0) (v 0)).ofLp i| * Real.exp (-(discreteSPlus u v β).ofLp i) *
            (|(wMinus (u 0) (v 0)).ofLp i| * Real.exp (-(discreteSMinus u v β).ofLp i)) := by
          positivity
        rw [abs_of_nonneg hpos, abs_mul,
          show -((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i) =
            -(discreteSPlus u v β).ofLp i + -(discreteSMinus u v β).ofLp i by ring,
          Real.exp_add]
        ring
      have hθeq : (discretePerturbedInit u v β).ofLp i = (aP ^ 2 - aM ^ 2) / 4 := by
        rw [discretePerturbedInit_ofLp, haPsq, haMsq]; ring
      rw [Optimization.gradHyperbolicEntropy_ofLp, hθeq, ← hΔeq,
        Optimization.gradHyperbolicEntropyCoord_sq_sub_sq_div_four, hΔeq, haPsq, haMsq]
    exact hlim_eq ▸ hphiN_lim
  have hGrad_lim :
      Tendsto (fun N ↦
        Optimization.gradHyperbolicEntropy (balancedness (u N) (v N)) (predictor (u N) (v N)))
        atTop (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (predictor uInf vInf))) := by
    rw [tendsto_euclideanSpace_iff]
    intro i
    have hu_i := (tendsto_euclideanSpace_iff u uInf).mp hu i
    have hv_i := (tendsto_euclideanSpace_iff v vInf).mp hv i
    have hθ_i : Tendsto (fun N ↦ (predictor (u N) (v N)).ofLp i) atTop
        (𝓝 ((predictor uInf vInf).ofLp i)) := by
      simpa only [predictor_ofLp] using hu_i.mul hv_i
    have hΔ_i : Tendsto (fun N ↦ (balancedness (u N) (v N)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      simp only [balancedness_ofLp]
      exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    simp_rw [Optimization.gradHyperbolicEntropy_ofLp, Optimization.gradHyperbolicEntropyCoord_def]
    exact tendsto_const_nhds.mul (Real.continuous_arsinh.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hθ_i).div hΔ_i (hΔInf i).ne'))
  have hDiff_lim :
      Tendsto (fun N ↦ gradMirrorPotential (balancedness (u N) (v N)) (discretePhi u v β N)
        (predictor (u N) (v N))) atTop
        (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
          Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (discretePerturbedInit u v β))) := by
    simp_rw [gradMirrorPotential_def]
    exact hGrad_lim.sub hPhi_lim
  have hMem_span (N : ℕ) :
      gradMirrorPotential (balancedness (u N) (v N)) (discretePhi u v β N)
        (predictor (u N) (v N)) ∈ featureSpan X := by
    rw [gradMirrorPotential_discretePhi hTraj hne N]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ ↦ ?_))
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (gradBatchLoss_mem_featureSpan X y (B k) _)
  have hClosed : IsClosed (featureSpan X : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional (featureSpan X)
  have hLim_mem :
      Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
        Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (discretePerturbedInit u v β) ∈ featureSpan X :=
    hClosed.mem_of_tendsto hDiff_lim (Eventually.of_forall hMem_span)
  have horth : ∀ θStar ∈ interpolatorSet X y,
      ⟪θStar - predictor uInf vInf,
        Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
          Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (discretePerturbedInit u v β)⟫_ℝ = 0 := by
    intro θStar hStar
    have hperp := sub_mem_orthogonal_featureSpan_of_mem_interpolatorSet hStar hInterp
    exact (Submodule.mem_orthogonal' _ _).mp hperp _ hLim_mem
  have huniq := Optimization.hyperbolicBregmanDiv_unique_minimizer hΔInf hInterp horth
  exact ⟨hInterp, hBal, huniq.1, fun θStar hStar hmin ↦ (huniq.2.2 θStar hStar).mp hmin⟩

end DiscreteImplicitBias

/-! ### 5. Corollary 3, Sharpness Counterexample, Appendix D.2, and Witness -/

section CorollaryAndAppendixD2

/-- **Section 4 Corollary 3**: when `γ > 0`, `0 < β < 1`, and the iterates
`w_{±, k}` do not change sign during training, `|θ̃_{0, i}| < α^2` and `Δ_{∞, i} ≤ Δ_{0, i}`
coordinatewise, with strict inequality `Δ_{∞, i} < Δ_{0, i}` on every coordinate where at least
one batch gradient is nonzero. -/
theorem cor_main_mgd {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {B : ℕ → Finset (Fin n)}
    {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v : ℕ → EuclideanSpace ℝ (Fin d)} (hTraj : IsSMGDTrajectory X y B γ β u v)
    (hSign : ∀ k i,
      0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
      0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    (∀ i, |(discretePerturbedInit u v β).ofLp i| < (initScale (u 0) (v 0)) ^ 2) ∧
      (∀ i, (balancedness uInf vInf).ofLp i ≤ (balancedness (u 0) (v 0)).ofLp i) ∧
      (∀ i, (∃ k ≥ 1, (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i ≠ 0) →
        (balancedness uInf vInf).ofLp i < (balancedness (u 0) (v 0)).ofLp i) := by
  have hne : ∀ k i, (wPlus (u k) (v k)).ofLp i ≠ 0 ∧ (wMinus (u k) (v k)).ofLp i ≠ 0 :=
    fun k i ↦ ⟨left_ne_zero_of_mul (hSign k i).1.ne', left_ne_zero_of_mul (hSign k i).2.ne'⟩
  have hpos_div_P (k : ℕ) (i : Fin d) :
      0 < (wPlus (u (k + 1)) (v (k + 1))).ofLp i / (wPlus (u k) (v k)).ofLp i :=
    div_pos_of_same_sign (hSign (k + 1) i).1 (hSign k i).1
  have hpos_div_P' (k : ℕ) (i : Fin d) :
      0 < (wPlus (u k) (v k)).ofLp i / (wPlus (u (k + 1)) (v (k + 1))).ofLp i :=
    div_pos_of_same_sign (hSign k i).1 (hSign (k + 1) i).1
  have hpos_div_M (k : ℕ) (i : Fin d) :
      0 < (wMinus (u (k + 1)) (v (k + 1))).ofLp i / (wMinus (u k) (v k)).ofLp i :=
    div_pos_of_same_sign (hSign (k + 1) i).2 (hSign k i).2
  have hpos_div_M' (k : ℕ) (i : Fin d) :
      0 < (wMinus (u k) (v k)).ofLp i / (wMinus (u (k + 1)) (v (k + 1))).ofLp i :=
    div_pos_of_same_sign (hSign k i).2 (hSign (k + 1) i).2
  have htermP_nn (k : ℕ) (i : Fin d) :
      0 ≤ discreteBregmanTerm (fun m ↦ wPlus (u m) (v m)) β (k + 1) i := by
    rw [discreteBregmanTerm_def]
    exact add_nonneg (bregmanRatioDiv_nonneg_of_pos (hpos_div_P (k + 1) i))
      (mul_nonneg hβ0.le (bregmanRatioDiv_nonneg_of_pos (hpos_div_P' (k + 1) i)))
  have htermM_nn (k : ℕ) (i : Fin d) :
      0 ≤ discreteBregmanTerm (fun m ↦ wMinus (u m) (v m)) β (k + 1) i := by
    rw [discreteBregmanTerm_def]
    exact add_nonneg (bregmanRatioDiv_nonneg_of_pos (hpos_div_M (k + 1) i))
      (mul_nonneg hβ0.le (bregmanRatioDiv_nonneg_of_pos (hpos_div_M' (k + 1) i)))
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hS_nn (i : Fin d) :
      0 ≤ (discreteSPlus u v β).ofLp i ∧ 0 ≤ (discreteSMinus u v β).ofLp i := by
    rw [discreteSPlus_ofLp, discreteSMinus_ofLp]
    exact ⟨mul_nonneg (one_div_nonneg.mpr h1β.le) (tsum_nonneg fun k ↦ htermP_nn k i),
      mul_nonneg (one_div_nonneg.mpr h1β.le) (tsum_nonneg fun k ↦ htermM_nn k i)⟩
  have hBal (i : Fin d) := balancedness_limit_eq hβ0.le hβ1 hTraj hne hu hv hΔInf i
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i hgrad ↦ ?_⟩
  · let A : ℝ := (wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSPlus u v β).ofLp i)
    let B' : ℝ := (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (discreteSMinus u v β).ofLp i)
    have hA_pos : 0 < A := mul_pos (sq_pos_iff.mpr (hne 0 i).1) (Real.exp_pos _)
    have hB_pos : 0 < B' := mul_pos (sq_pos_iff.mpr (hne 0 i).2) (Real.exp_pos _)
    have hA_le : A ≤ (wPlus (u 0) (v 0)).ofLp i ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [(hS_nn i).1]))
    have hB_le : B' ≤ (wMinus (u 0) (v 0)).ofLp i ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [(hS_nn i).2]))
    have hdiff_lt : |A - B'| < max A B' := by
      rcases le_total A B' with hab | hba
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_right hab]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]
        linarith
    have hwP_le : (wPlus (u 0) (v 0)).ofLp i ^ 2 ≤ 4 * initScale (u 0) (v 0) ^ 2 := by
      have h1 := abs_wPlus_ofLp_le_two_mul_initScale (u 0) (v 0) i
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      linarith
    have hwM_le : (wMinus (u 0) (v 0)).ofLp i ^ 2 ≤ 4 * initScale (u 0) (v 0) ^ 2 := by
      have h1 := abs_wMinus_ofLp_le_two_mul_initScale (u 0) (v 0) i
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      linarith
    have hmax_le : max A B' ≤ 4 * initScale (u 0) (v 0) ^ 2 :=
      max_le (hA_le.trans hwP_le) (hB_le.trans hwM_le)
    rw [discretePerturbedInit_ofLp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    change (1 / 4 : ℝ) * |A - B'| < initScale (u 0) (v 0) ^ 2
    linarith
  · rw [hBal i]
    have hexp_le : Real.exp (-((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [(hS_nn i).1, (hS_nn i).2])
    exact mul_le_of_le_one_right (balancedness_nonneg _ _ _) hexp_le
  · rcases hgrad with ⟨k, hk, hgk⟩
    have hnonconst : ∃ m ≥ 1,
        (wPlus (u (m + 1)) (v (m + 1))).ofLp i ≠ (wPlus (u m) (v m)).ofLp i := by
      by_contra hconst
      push Not at hconst
      have hconst_all : ∀ m : ℕ, (wPlus (u m) (v m)).ofLp i = (wPlus (u 0) (v 0)).ofLp i := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rcases m with _ | m
          · exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hTraj.wPlus_one
          · exact (hconst (m + 1) (by omega)).trans ih
      have hrec := hTraj.wPlus_coord_rec hk i
      rw [hconst_all (k + 1), hconst_all k, hconst_all (k - 1)] at hrec
      have hmul0 : γ * ((gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp i *
          (wPlus (u 0) (v 0)).ofLp i) = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hγ0 | hrest
      · exact hγ.ne' hγ0
      · rcases mul_eq_zero.mp hrest with hg0 | hw0
        · exact hgk hg0
        · exact (hne 0 i).1 hw0
    rcases hnonconst with ⟨m, hm1, hm_ne⟩
    rcases Nat.exists_eq_add_of_le' hm1 with ⟨j, rfl⟩
    have hdiv_ne : (wPlus (u (j + 2)) (v (j + 2))).ofLp i /
        (wPlus (u (j + 1)) (v (j + 1))).ofLp i ≠ 1 := by
      intro heq
      apply hm_ne
      exact (div_eq_one_iff_eq (hne (j + 1) i).1).mp heq
    have hterm_pos : 0 < discreteBregmanTerm (fun l ↦ wPlus (u l) (v l)) β (j + 1) i := by
      rw [discreteBregmanTerm_def]
      exact add_pos_of_pos_of_nonneg
        (bregmanRatioDiv_pos_of_pos_ne_one (hpos_div_P (j + 1) i) hdiv_ne)
        (mul_nonneg hβ0.le (bregmanRatioDiv_nonneg_of_pos (hpos_div_P' (j + 1) i)))
    have hI := lemma_discrete_I hβ0.le hβ1 hTraj hne hu hv hΔInf i
    have hle_tsum := hI.1.le_tsum j (fun l _ ↦ htermP_nn l i)
    have hSP_pos : 0 < (discreteSPlus u v β).ofLp i := by
      rw [discreteSPlus_ofLp]
      exact mul_pos (one_div_pos.mpr h1β) (lt_of_lt_of_le hterm_pos hle_tsum)
    have hΔ0_pos : 0 < (balancedness (u 0) (v 0)).ofLp i := by
      rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_pos]
      exact mul_ne_zero (hne 0 i).1 (hne 0 i).2
    rw [hBal i]
    have hexp_lt : Real.exp (-((discreteSPlus u v β).ofLp i + (discreteSMinus u v β).ofLp i)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [hSP_pos, (hS_nn i).2])
    exact (mul_lt_mul_of_pos_left hexp_lt hΔ0_pos).trans_eq (mul_one _)

/-- **Sharpness of Corollary 3 (`not_main_mgd_strict_of_interpolator_init`)**: without a
non-stationarity condition, initializing SMGD at an interpolator `u₀ ⊙ v₀ ∈ interpolatorSet X y`
gives a constant positive-sign trajectory with `Δ_∞ > 0` and `Δ_∞ = Δ_0`, so strict `Δ_∞ < Δ_0`
fails. -/
theorem not_main_mgd_strict_of_interpolator_init :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[(1 : ℝ)]
    let y : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
    let B : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ
    let u₀ : EuclideanSpace ℝ (Fin 1) := !₂[(2 : ℝ)]
    let v₀ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let u := smgdU X y B (1 / 2) (1 / 2) u₀ v₀
    let v := smgdV X y B (1 / 2) (1 / 2) u₀ v₀
    IsSMGDTrajectory X y B (1 / 2) (1 / 2) u v ∧
      Tendsto u atTop (𝓝 u₀) ∧
      Tendsto v atTop (𝓝 v₀) ∧
      (∀ i, 0 < (balancedness u₀ v₀).ofLp i) ∧
      (∀ k i,
        0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
        0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i) ∧
      ¬ (balancedness u₀ v₀).ofLp 0 < (balancedness (u 0) (v 0)).ofLp 0 := by
  intro X y B u₀ v₀ u v
  have hgrad0 : gradBatchLoss X y Finset.univ (predictor u₀ v₀) = 0 := by
    ext i
    fin_cases i
    simp [X, y, u₀, v₀, gradBatchLoss_ofLp, PiLp.inner_apply, predictor_ofLp]
  have hz (w : EuclideanSpace ℝ (Fin 1)) : hadamardMul 0 w = 0 := by
    ext i; simp
  have hconst : ∀ k : ℕ, u k = u₀ ∧ v k = v₀ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · exact ⟨smgdU_zero _ _ _ _ _ _ _, smgdV_zero _ _ _ _ _ _ _⟩
      · exact ⟨smgdU_one _ _ _ _ _ _ _, smgdV_one _ _ _ _ _ _ _⟩
      · rcases ih (m + 1) (by omega) with ⟨hu1, hv1⟩
        rcases ih m (by omega) with ⟨hu0, hv0⟩
        have hu1' : smgdU X y B (1 / 2) (1 / 2) u₀ v₀ (m + 1) = u₀ := hu1
        have hv1' : smgdV X y B (1 / 2) (1 / 2) u₀ v₀ (m + 1) = v₀ := hv1
        have hu0' : smgdU X y B (1 / 2) (1 / 2) u₀ v₀ m = u₀ := hu0
        have hv0' : smgdV X y B (1 / 2) (1 / 2) u₀ v₀ m = v₀ := hv0
        refine ⟨?_, ?_⟩
        · change smgdU X y B (1 / 2) (1 / 2) u₀ v₀ (m + 2) = u₀
          rw [smgdU_succ_succ, hu1', hv1', hu0', hgrad0, hz, smul_zero, sub_zero,
            sub_self, smul_zero, add_zero]
        · change smgdV X y B (1 / 2) (1 / 2) u₀ v₀ (m + 2) = v₀
          rw [smgdV_succ_succ, hu1', hv1', hv0', hgrad0, hz, smul_zero, sub_zero,
            sub_self, smul_zero, add_zero]
  have hu_lim : Tendsto u atTop (𝓝 u₀) :=
    tendsto_const_nhds.congr (fun k ↦ (hconst k).1.symm)
  have hv_lim : Tendsto v atTop (𝓝 v₀) :=
    tendsto_const_nhds.congr (fun k ↦ (hconst k).2.symm)
  refine ⟨isSMGDTrajectory_smgd X y B (1 / 2) (1 / 2) u₀ v₀, hu_lim, hv_lim, fun i ↦ ?_,
    fun k i ↦ ?_, ?_⟩
  · fin_cases i
    simp [u₀, v₀, balancedness_ofLp]; norm_num
  · fin_cases i
    rw [(hconst k).1, (hconst k).2]
    simp [u, v, u₀, v₀, wPlus_ofLp, wMinus_ofLp]; norm_num
  · simp [u, v]

/-- **Appendix D.2 (Link to continuous time)**: `bregmanRatioDiv z ~_{z → 1} (z - 1)^2 / 2`. -/
theorem isEquivalent_bregmanRatioDiv_nhds_one :
    Asymptotics.IsEquivalent (𝓝 (1 : ℝ)) bregmanRatioDiv (fun z ↦ (z - 1) ^ 2 / 2) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  let h : ℝ → ℝ := fun z ↦ (z - 1) - Real.log z - (z - 1) ^ 2 / 2
  let h' : ℝ → ℝ := fun z ↦ -(z - 1) ^ 2 / z
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) - Real.log z) (1 - x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')
    have h2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2 / 2) (2 * (x - 1) / 2) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).pow 2).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    dsimp [h']
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc (1 / 2 : ℝ) (3 / 2)) := fun x hx ↦
    ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (by linarith [hx.1]))).sub
      (((continuousAt_id.sub continuousAt_const).pow 2).div_const 2) |>.continuousWithinAt
  have hmvt : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |h z| ≤ 2 * |z - 1| ^ 3 := by
    intro z hz
    rcases lt_trichotomy z 1 with hlt | rfl | hgt
    · have hsub : Set.Icc z 1 ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
        Set.Icc_subset_Icc hz.1 (by norm_num)
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope h h' hlt (hcont.mono hsub)
        (fun x hx ↦ hderiv x (by linarith [hz.1, hx.1]))
      have hξ_pos : 1 / 2 ≤ ξ := by linarith [hz.1, hξ.1]
      have hξ_abs : |ξ - 1| ≤ |z - 1| := by
        rw [abs_of_neg (by linarith [hξ.2]), abs_of_neg (by linarith)]
        linarith [hξ.1]
      have hh1 : h 1 = 0 := by simp [h]
      have hdiff : |h z| = |h' ξ| * |z - 1| := by
        have hmul : h 1 - h z = h' ξ * (1 - z) := by
          rw [hξeq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hh1, zero_sub] at hmul
        calc |h z| = |-h z| := (abs_neg _).symm
          _ = |h' ξ * (1 - z)| := congrArg abs hmul
          _ = |h' ξ| * |1 - z| := abs_mul _ _
          _ = |h' ξ| * |z - 1| := by rw [abs_sub_comm]
      have hderiv_bd : |h' ξ| ≤ 2 * |z - 1| ^ 2 := by
        dsimp [h']
        rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < ξ), abs_pow]
        calc |ξ - 1| ^ 2 / ξ ≤ |z - 1| ^ 2 / (1 / 2) :=
              div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hξ_abs 2)
                (by norm_num) hξ_pos
          _ = 2 * |z - 1| ^ 2 := by ring
      calc |h z| = |h' ξ| * |z - 1| := hdiff
        _ ≤ (2 * |z - 1| ^ 2) * |z - 1| := mul_le_mul_of_nonneg_right hderiv_bd (abs_nonneg _)
        _ = 2 * |z - 1| ^ 3 := by ring
    · simp [h]
    · have hsub : Set.Icc 1 z ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
        Set.Icc_subset_Icc (by norm_num) hz.2
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope h h' hgt (hcont.mono hsub)
        (fun x hx ↦ hderiv x (by linarith [hx.1]))
      have hξ_pos : 1 / 2 ≤ ξ := by linarith [hξ.1]
      have hξ_abs : |ξ - 1| ≤ |z - 1| := by
        rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]
        linarith [hξ.2]
      have hh1 : h 1 = 0 := by simp [h]
      have hdiff : |h z| = |h' ξ| * |z - 1| := by
        have hmul : h z - h 1 = h' ξ * (z - 1) := by
          rw [hξeq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        rw [hh1, sub_zero] at hmul
        rw [hmul, abs_mul]
      have hderiv_bd : |h' ξ| ≤ 2 * |z - 1| ^ 2 := by
        dsimp [h']
        rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < ξ), abs_pow]
        calc |ξ - 1| ^ 2 / ξ ≤ |z - 1| ^ 2 / (1 / 2) :=
              div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hξ_abs 2)
                (by norm_num) hξ_pos
          _ = 2 * |z - 1| ^ 2 := by ring
      calc |h z| = |h' ξ| * |z - 1| := hdiff
        _ ≤ (2 * |z - 1| ^ 2) * |z - 1| := mul_le_mul_of_nonneg_right hderiv_bd (abs_nonneg _)
        _ = 2 * |z - 1| ^ 3 := by ring
  let δ : ℝ := min (1 / 2) (c / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with z hz
  rw [Metric.mem_ball, Real.dist_eq] at hz
  have hz_mem : z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    have := hz.trans_le (min_le_left _ _)
    rcases abs_lt.mp this with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hpos_z : 0 < z := by linarith [hz_mem.1]
  have heq : bregmanRatioDiv z - (z - 1) ^ 2 / 2 = h z := by
    rw [bregmanRatioDiv_def, abs_of_pos hpos_z]
  have hc4 : 4 * |z - 1| ≤ c := by
    have := hz.le.trans (min_le_right _ _)
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, heq]
  calc |h z| ≤ 2 * |z - 1| ^ 3 := hmvt z hz_mem
    _ = 4 * |z - 1| * |(z - 1) ^ 2 / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        ring
    _ ≤ c * |(z - 1) ^ 2 / 2| := mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)

/-- **Appendix D.2 (Safe-check algebraic identity)**: for `γ ≠ 0` and `β ≠ 1` with `k ≤ m`,
`exp (-((m - k) * ε) / λ) = (exp (β - 1)) ^ (m - k)`. -/
theorem exp_neg_sub_mul_mgfStepSize_div_mgfLambda {γ β : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 1)
    {k m : ℕ} :
    Real.exp (-(((m - k : ℕ) : ℝ) * mgfStepSize γ β) / mgfLambda γ β) =
      (Real.exp (β - 1)) ^ (m - k) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [mgfStepSize_def, mgfLambda_def, ← Real.exp_nat_mul]
  congr 1
  field_simp [hγ, h1β]
  ring

/-- **Appendix D.2 ("Another Safe-Check Computation")**: for fixed `γ > 0` and `m ≥ k`,
`exp (-((m - k) * ε) / λ) / β ^ (m - k) → 1` as `β → 1⁻`. -/
theorem tendsto_exp_neg_sub_div_mgfLambda_div_rpow {γ : ℝ} (hγ : 0 < γ) {k m : ℕ} :
    Tendsto (fun β : ℝ ↦
      Real.exp (-(((m - k : ℕ) : ℝ) * mgfStepSize γ β) / mgfLambda γ β) / β ^ (m - k))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hnum : Tendsto (fun β : ℝ ↦ (Real.exp (β - 1)) ^ (m - k)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcont : Continuous fun β : ℝ ↦ (Real.exp (β - 1)) ^ (m - k) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).pow _
    have hlim : Tendsto (fun β : ℝ ↦ (Real.exp (β - 1)) ^ (m - k)) (𝓝 (1 : ℝ))
        (𝓝 ((Real.exp (1 - 1)) ^ (m - k))) := hcont.tendsto 1
    rw [sub_self, Real.exp_zero, one_pow] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun β : ℝ ↦ β ^ (m - k)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun β : ℝ ↦ β ^ (m - k)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (m - k))) :=
      (continuous_pow (m - k)).tendsto 1
    rw [one_pow] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun β : ℝ ↦ (Real.exp (β - 1)) ^ (m - k) / β ^ (m - k))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    convert hnum.div hden one_ne_zero
    rw [div_one]
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβne : β ≠ 1 := ne_of_lt hβ
  rw [exp_neg_sub_mul_mgfStepSize_div_mgfLambda hγ.ne' hβne]

/-- **Intended-domain SMGD non-vacuity witness**: for the overparametrised ($d = 2 > n = 1$)
dataset `X 0 = !₂[1, 0]`, `y 0 = 0`, initial weights `u₀ = !₂[3, 2]`, `v₀ = !₂[1, 0]`,
full-batch `B = fun _ ↦ Finset.univ`, `γ = 1 / 64`, and `β = 1 / 8`, all hypotheses of
`thm_main_mgd_general` and `cor_main_mgd` hold jointly and produce a non-stationary convergent
trajectory with `Δ_{∞,0} < Δ_{0,0}` and `Δ_{∞,1} = Δ_{0,1}`. -/
theorem smgd_non_vacuity_witness :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let y : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let B : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 2]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let u := smgdU X y B (1 / 64) (1 / 8) u₀ v₀
    let v := smgdV X y B (1 / 64) (1 / 8) u₀ v₀
    ∃ uInf vInf : EuclideanSpace ℝ (Fin 2),
      (interpolatorSet X y).Nonempty ∧
      IsSMGDTrajectory X y B (1 / 64) (1 / 8) u v ∧
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      (∀ i, 0 < (balancedness uInf vInf).ofLp i) ∧
      (∀ k i,
        0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
        0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i) ∧
      (∃ k ≥ 1, (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp 0 ≠ 0) ∧
      predictor uInf vInf ∈ interpolatorSet X y ∧
      (balancedness uInf vInf).ofLp 0 < (balancedness (u 0) (v 0)).ofLp 0 ∧
      (balancedness uInf vInf).ofLp 1 = (balancedness (u 0) (v 0)).ofLp 1 := by
  intro X y B u₀ v₀ u v
  let us : ℕ → ℝ := fun k ↦ (u k).ofLp 0
  let vs : ℕ → ℝ := fun k ↦ (v k).ofLp 0
  have hgrad (k : ℕ) : (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp 0 = us k * vs k := by
    simp [X, y, B, us, vs, gradBatchLoss_ofLp, PiLp.inner_apply, Fin.sum_univ_two, predictor_ofLp]
  have hgrad_one (k : ℕ) : (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp 1 = 0 := by
    simp [X, B, gradBatchLoss_ofLp]
  have hus_rec (k : ℕ) :
      us (k + 2) = us (k + 1) - (1 / 64 : ℝ) * us (k + 1) * vs (k + 1) ^ 2 +
        (1 / 8 : ℝ) * (us (k + 1) - us k) := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
      (smgdU_succ_succ X y B (1 / 64) (1 / 8) u₀ v₀ k)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hadamardMul_ofLp] at h
    change us (k + 2) = us (k + 1) - (1 / 64 : ℝ) *
      ((gradBatchLoss X y (B (k + 1)) (predictor (u (k + 1)) (v (k + 1)))).ofLp 0 * vs (k + 1)) +
      (1 / 8 : ℝ) * (us (k + 1) - us k) at h
    rw [hgrad (k + 1)] at h
    linarith
  have hvs_rec (k : ℕ) :
      vs (k + 2) = vs (k + 1) - (1 / 64 : ℝ) * us (k + 1) ^ 2 * vs (k + 1) +
        (1 / 8 : ℝ) * (vs (k + 1) - vs k) := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
      (smgdV_succ_succ X y B (1 / 64) (1 / 8) u₀ v₀ k)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hadamardMul_ofLp] at h
    change vs (k + 2) = vs (k + 1) - (1 / 64 : ℝ) *
      ((gradBatchLoss X y (B (k + 1)) (predictor (u (k + 1)) (v (k + 1)))).ofLp 0 * us (k + 1)) +
      (1 / 8 : ℝ) * (vs (k + 1) - vs k) at h
    rw [hgrad (k + 1)] at h
    linarith
  have huv_one : ∀ k : ℕ, ((u k).ofLp 1 = 2 ∧ (v k).ofLp 1 = 0) ∧
      ((u (k + 1)).ofLp 1 = 2 ∧ (v (k + 1)).ofLp 1 = 0) := by
    intro k
    induction k with
    | zero => simp [u, v, u₀, v₀]
    | succ k ih =>
      refine ⟨ih.2, ?_, ?_⟩
      · have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
          (smgdU_succ_succ X y B (1 / 64) (1 / 8) u₀ v₀ k)
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hadamardMul_ofLp] at h
        change (u (k + 2)).ofLp 1 = (u (k + 1)).ofLp 1 - (1 / 64 : ℝ) *
          ((gradBatchLoss X y (B (k + 1)) (predictor (u (k + 1)) (v (k + 1)))).ofLp 1 *
            (v (k + 1)).ofLp 1) +
          (1 / 8 : ℝ) * ((u (k + 1)).ofLp 1 - (u k).ofLp 1) at h
        rw [hgrad_one (k + 1), ih.2.1, ih.1.1] at h; linarith
      · have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
          (smgdV_succ_succ X y B (1 / 64) (1 / 8) u₀ v₀ k)
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hadamardMul_ofLp] at h
        change (v (k + 2)).ofLp 1 = (v (k + 1)).ofLp 1 - (1 / 64 : ℝ) *
          ((gradBatchLoss X y (B (k + 1)) (predictor (u (k + 1)) (v (k + 1)))).ofLp 1 *
            (u (k + 1)).ofLp 1) +
          (1 / 8 : ℝ) * ((v (k + 1)).ofLp 1 - (v k).ofLp 1) at h
        rw [hgrad_one (k + 1), ih.2.2, ih.1.2] at h; linarith
  have hus0 : us 0 = 3 := by simp [us, u, u₀]
  have hus1 : us 1 = 3 := by simp [us, u, u₀]
  have hvs0 : vs 0 = 1 := by simp [vs, v, v₀]
  have hvs1 : vs 1 = 1 := by simp [vs, v, v₀]
  have hsum_id (N : ℕ) :
      3 - us (N + 1) = (1 / 8 : ℝ) * (3 - us N) +
        (1 / 64 : ℝ) * ∑ j ∈ Finset.Icc 1 N, us j * vs j ^ 2 := by
    induction N with
    | zero => simp [hus0, hus1]
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), hus_rec N]
      linarith
  have hbounds : ∀ k : ℕ,
      (∀ m ≤ k, 1 < us m ∧ us m ≤ 3 ∧ 0 < vs m) ∧
        (∀ m ≤ k, 1 ≤ m → us m ≤ us (m - 1)) ∧
        (∀ m ≤ k, 1 ≤ m → (1 / 2 : ℝ) * vs (m - 1) ≤ vs m ∧ vs m ≤ vs (m - 1)) ∧
        (∀ m ≤ k, 1 ≤ m → vs m ≤ (63 / 64 : ℝ) ^ (m - 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m hm ↦ ?_, fun m hm h1 ↦ by omega,
        fun m hm h1 ↦ by omega, fun m hm h1 ↦ by omega⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨by linarith [hus0], by linarith [hus0], by linarith [hvs0]⟩
    | succ k ih =>
      rcases k with _ | k
      · refine ⟨fun m hm ↦ ?_, fun m hm h1 ↦ ?_, fun m hm h1 ↦ ?_, fun m hm h1 ↦ ?_⟩
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
          · exact ⟨by linarith [hus0], by linarith [hus0], by linarith [hvs0]⟩
          · exact ⟨by linarith [hus1], by linarith [hus1], by linarith [hvs1]⟩
        · have hm1 : m = 1 := by omega
          subst hm1; rw [hus1, hus0]
        · have hm1 : m = 1 := by omega
          subst hm1; rw [hvs1, hvs0]; norm_num
        · have hm1 : m = 1 := by omega
          subst hm1; rw [hvs1]; norm_num
      · rcases ih with ⟨h_pt, hu_dec, hv_ratio, hv_pow⟩
        have hpt_k1 := h_pt (k + 1) le_rfl
        have hu_k1_le_k : us (k + 1) ≤ us k := hu_dec (k + 1) le_rfl (by omega)
        have hv_k1_ratio := hv_ratio (k + 1) le_rfl (by omega)
        have hv_k1_pow := hv_pow (k + 1) le_rfl (by omega)
        simp only [Nat.add_sub_cancel] at hv_k1_ratio hv_k1_pow
        have hu_succ_le : us (k + 2) ≤ us (k + 1) := by
          rw [hus_rec k]
          nlinarith [sq_nonneg (vs (k + 1)), hpt_k1.1]
        have hu_succ_le3 : us (k + 2) ≤ 3 := hu_succ_le.trans hpt_k1.2.1
        have hv_succ_le_pow : vs (k + 2) ≤ (63 / 64 : ℝ) ^ (k + 1) := by
          have hv_step : vs (k + 2) ≤ (63 / 64 : ℝ) * vs (k + 1) := by
            rw [hvs_rec k]
            have h1 : 1 ≤ us (k + 1) ^ 2 := by nlinarith [hpt_k1.1]
            nlinarith [hv_k1_ratio.2, hpt_k1.2.2]
          calc vs (k + 2) ≤ (63 / 64 : ℝ) * vs (k + 1) := hv_step
            _ ≤ (63 / 64 : ℝ) * (63 / 64 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hv_k1_pow (by norm_num)
            _ = (63 / 64 : ℝ) ^ (k + 1) := by rw [pow_succ']
        have hv_succ_le_prev : vs (k + 2) ≤ vs (k + 1) := by
          rw [hvs_rec k]
          have h1 : 0 ≤ us (k + 1) ^ 2 * vs (k + 1) := mul_nonneg (sq_nonneg _) hpt_k1.2.2.le
          linarith [hv_k1_ratio.2]
        have hv_succ_ge_half : (1 / 2 : ℝ) * vs (k + 1) ≤ vs (k + 2) := by
          rw [hvs_rec k]
          have hu_sq : us (k + 1) ^ 2 ≤ 9 := by nlinarith [hpt_k1.1, hpt_k1.2.1]
          have h1 : (1 / 64 : ℝ) * us (k + 1) ^ 2 * vs (k + 1) ≤
              (9 / 64 : ℝ) * vs (k + 1) := by nlinarith [hpt_k1.2.2]
          have h2 : -(vs (k + 1)) ≤ vs (k + 1) - vs k := by linarith [hv_k1_ratio.1]
          linarith
        have hv_succ_pos : 0 < vs (k + 2) := by linarith [hpt_k1.2.2]
        have hsum_bound :
            ∑ j ∈ Finset.Icc 1 (k + 1), us j * vs j ^ 2 ≤
              3 * ∑ j ∈ Finset.range (k + 1), (3969 / 4096 : ℝ) ^ j := by
          have hshift :
              ∑ j ∈ Finset.Icc 1 (k + 1), us j * vs j ^ 2 =
                ∑ j ∈ Finset.range (k + 1), us (j + 1) * vs (j + 1) ^ 2 := by
            refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro m hm
              simp only [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              simp only [Finset.mem_Icc] at hj
              rw [show j - 1 + 1 = j by omega]
          rw [hshift, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [Finset.mem_range] at hj
          have hj_le : j + 1 ≤ k + 1 := by omega
          have hpt_j := h_pt (j + 1) hj_le
          have hv_j_le : vs (j + 1) ≤ (63 / 64 : ℝ) ^ j := by
            simpa only [Nat.add_sub_cancel] using hv_pow (j + 1) hj_le (by omega)
          have hv_sq : vs (j + 1) ^ 2 ≤ (3969 / 4096 : ℝ) ^ j := by
            calc vs (j + 1) ^ 2 ≤ ((63 / 64 : ℝ) ^ j) ^ 2 :=
                  pow_le_pow_left₀ hpt_j.2.2.le hv_j_le 2
              _ = ((63 / 64 : ℝ) ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
              _ = (3969 / 4096 : ℝ) ^ j := by norm_num
          exact mul_le_mul hpt_j.2.1 hv_sq (sq_nonneg _) (by norm_num)
        have hgeom_lt : ∑ j ∈ Finset.range (k + 1), (3969 / 4096 : ℝ) ^ j < 4096 / 127 := by
          have hgeom := geom_sum_mul_neg (3969 / 4096 : ℝ) (k + 1)
          have hpos : 0 < (3969 / 4096 : ℝ) ^ (k + 1) := by positivity
          linarith
        have hu_succ_gt1 : 1 < us (k + 2) := by
          have h3sub := hsum_id (k + 1)
          linarith [hpt_k1.1]
        refine ⟨fun m hm ↦ ?_, fun m hm hm1 ↦ ?_, fun m hm hm1 ↦ ?_, fun m hm hm1 ↦ ?_⟩
        · rcases lt_or_eq_of_le hm with hlt | rfl
          · exact h_pt m (Nat.lt_succ_iff.mp hlt)
          · exact ⟨hu_succ_gt1, hu_succ_le3, hv_succ_pos⟩
        · rcases lt_or_eq_of_le hm with hlt | rfl
          · exact hu_dec m (Nat.lt_succ_iff.mp hlt) hm1
          · simpa only [Nat.add_sub_cancel] using hu_succ_le
        · rcases lt_or_eq_of_le hm with hlt | rfl
          · exact hv_ratio m (Nat.lt_succ_iff.mp hlt) hm1
          · simpa only [Nat.add_sub_cancel] using ⟨hv_succ_ge_half, hv_succ_le_prev⟩
        · rcases lt_or_eq_of_le hm with hlt | rfl
          · exact hv_pow m (Nat.lt_succ_iff.mp hlt) hm1
          · simpa only [Nat.add_sub_cancel] using hv_succ_le_pow
  have hus_anti : Antitone us := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    simpa only [Nat.add_sub_cancel] using (hbounds (k + 1)).2.1 (k + 1) le_rfl (by omega)
  have hus_bdd : BddBelow (Set.range us) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact ((hbounds k).1 k le_rfl).1.le⟩
  let uInfS : ℝ := ⨅ k : ℕ, us k
  have huInf_lim : Tendsto us atTop (𝓝 uInfS) := tendsto_atTop_ciInf hus_anti hus_bdd
  have huInf_ge1 : 1 ≤ uInfS :=
    le_ciInf fun k ↦ ((hbounds k).1 k le_rfl).1.le
  have hv_lim : Tendsto vs atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (63 / 64 : ℝ) ^ (k - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
    · exact Eventually.of_forall fun k ↦ ((hbounds k).1 k le_rfl).2.2.le
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (hbounds k).2.2.2 k le_rfl hk
  let uInf : EuclideanSpace ℝ (Fin 2) := !₂[uInfS, 2]
  let vInf : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  have hu_lim : Tendsto u atTop (𝓝 uInf) := by
    rw [tendsto_euclideanSpace_iff]
    intro i; fin_cases i
    · simpa [uInf] using huInf_lim
    · simpa [uInf] using (tendsto_const_nhds (x := (2 : ℝ))).congr
        fun k ↦ ((huv_one k).1.1).symm
  have hv_lim' : Tendsto v atTop (𝓝 vInf) := by
    rw [tendsto_euclideanSpace_iff]
    intro i; fin_cases i
    · simpa [vInf] using hv_lim
    · simpa [vInf] using (tendsto_const_nhds (x := (0 : ℝ))).congr
        fun k ↦ ((huv_one k).1.2).symm
  have hS : (interpolatorSet X y).Nonempty := ⟨0, by rw [mem_interpolatorSet_iff]; simp [y]⟩
  have hTraj := isSMGDTrajectory_smgd X y B (1 / 64) (1 / 8) u₀ v₀
  have hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i := fun i ↦ by
    fin_cases i
    · dsimp [uInf, vInf]
      rw [balancedness_ofLp]
      change 0 < |uInfS ^ 2 - (0 : ℝ) ^ 2|
      rw [zero_pow two_ne_zero, sub_zero, abs_pos]
      have h0 : 0 < uInfS := by linarith
      exact pow_ne_zero 2 h0.ne'
    · rw [balancedness_ofLp]; simp [uInf, vInf]
  have hSign : ∀ k i,
      0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
      0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i := fun k i ↦ by
    fin_cases i
    · have hpt_k := (hbounds k).1 k le_rfl
      have hvk_pos : 0 < vs k := hpt_k.2.2
      have hvk_le1 : vs k ≤ 1 := by
        rcases k with _ | k
        · rw [hvs0]
        · simpa using ((hbounds (k + 1)).2.2.2 (k + 1) le_rfl (by omega)).trans
            (pow_le_one₀ (by norm_num) (by norm_num))
      have huk_gt1 : 1 < us k := hpt_k.1
      have hwP0 : (wPlus (u 0) (v 0)).ofLp 0 = 4 := by
        rw [wPlus_ofLp]; simp [u, v, u₀, v₀]; norm_num
      have hwM0 : (wMinus (u 0) (v 0)).ofLp 0 = 2 := by
        rw [wMinus_ofLp]; simp [u, v, u₀, v₀]; norm_num
      dsimp
      rw [wPlus_ofLp, wMinus_ofLp, hwP0, hwM0]
      exact ⟨by linarith, by linarith⟩
    · have hk1 := (huv_one k).1
      have h01 := (huv_one 0).1
      dsimp
      rw [wPlus_ofLp, wPlus_ofLp, wMinus_ofLp, wMinus_ofLp, hk1.1, hk1.2, h01.1, h01.2]
      norm_num
  have hgrad1 : ∃ k ≥ 1, (gradBatchLoss X y (B k) (predictor (u k) (v k))).ofLp 0 ≠ 0 := by
    refine ⟨1, le_rfl, ?_⟩
    rw [hgrad 1, hus1, hvs1]
    norm_num
  have hcor := cor_main_mgd (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) hTraj hSign hu_lim hv_lim' hΔInf
  have hInterp : predictor uInf vInf ∈ interpolatorSet X y :=
    smgd_limit_mem_interpolatorSet hS (by norm_num) (fun _ ↦ Finset.univ_nonempty)
      (fun i ↦ Filter.Frequently.of_forall fun _ ↦ Finset.mem_univ i) hTraj hu_lim hv_lim' hΔInf
  have hΔ1_eq : (balancedness uInf vInf).ofLp 1 = (balancedness (u 0) (v 0)).ofLp 1 := by
    rw [balancedness_ofLp, balancedness_ofLp, (huv_one 0).1.1, (huv_one 0).1.2]
    simp [uInf, vInf]
  exact ⟨uInf, vInf, hS, hTraj, hu_lim, hv_lim', hΔInf, hSign, hgrad1, hInterp,
    hcor.2.2 0 hgrad1, hΔ1_eq⟩

end CorollaryAndAppendixD2

end Papers.arxiv_2403_05293
