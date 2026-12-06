module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlu Zhang, Yansha Deng, Toktam Mahmoodi,
   "Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated Learning",
   arXiv:2408.01765 (v1), https://arxiv.org/abs/2408.01765, DOI:
   https://doi.org/10.1109/GLOBECOM52923.2024.10901166. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01765.SystemModel
public import Papers.arxiv_2408_01765.OptimalPruning
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Wireless Bandwidth Allocation via Convexity and KKT Conditions

Formalizes Section III.B.2 (Eqs. (21)–(22)) of Xinlu Zhang, Yansha Deng, and
Toktam Mahmoodi, *Joint Model Pruning and Resource Allocation for Wireless Time-triggered
Federated Learning* (`arXiv:2408.01765v1`):

1. **Reduced bandwidth objective**: `channelCapacityPerUnitBw`, `deltaScale`,
   `bandwidthTerm`, and `bandwidthObjective`.
2. **Lemma 1 (convexity of Eq. (21))**: exact inverse-linear decomposition
   `bandwidthTerm_eq_inv_form`, strict convexity `bandwidthTerm_strictConvexOn` on `(0, ∞)`,
   and joint convexity `bandwidthObjective_convexOn` on the simplex-constrained positive orthant.
3. **Theorem 3 (KKT optimality)**: closed-form `optimalBandwidth`, exact
   derivative `bandwidthTerm_hasDerivAt`, Lagrangian stationarity
   `optimalBandwidth_lagrangian_hasDerivAt_zero`, embedding into
   `Optimization.NonlinearProgram` with KKT certificate `optimalBandwidth_isKKTPoint`, unique
   global minimality `optimalBandwidth_isUniqueMin`, and multiplier existence and uniqueness
   `existsUnique_optimalMultiplier`.
4. **Intended-domain non-vacuity**: `joint_nonvacuity_witness` instantiates a concrete two-tier
   wireless system in the Section IV parameter regime satisfying all KKT, positive-bandwidth,
   non-trivial pruning, and joint latency constraints simultaneously.

## Source correspondence

Anchored to `conference_main.tex`:
- Section III.B.2: `deltaScale`, `bandwidthTerm`, `bandwidthObjective`,
  `bandwidthTerm_eq_inv_form`, `bandwidthTerm_strictConvexOn`, `bandwidthObjective_convexOn`.
- Section III.B.2: `optimalBandwidth`, `bandwidthTerm_hasDerivAt`,
  `optimalBandwidth_eq_iff_deriv_eq_zero`, `optimalBandwidth_lagrangian_hasDerivAt_zero`,
  `bandwidthNonlinearProgram`, `optimalBandwidth_isKKTPoint`, `optimalBandwidth_isUniqueMin`,
  `existsUnique_optimalMultiplier`.
- Section IV: `joint_nonvacuity_witness`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2408_01765

/-! ### 1. Channel Capacity, Scale Factor, and Reduced Objective -/

/-- Spectral-efficiency capacity per unit bandwidth fraction $A = B \log_2(1 + p g / N_0)$. -/
def channelCapacityPerUnitBw (B p g N0 : ℝ) : ℝ :=
  B * Real.logb 2 (1 + p * g / N0)

/-- Definitional unfolding of `channelCapacityPerUnitBw`. -/
theorem channelCapacityPerUnitBw_def (B p g N0 : ℝ) :
    channelCapacityPerUnitBw B p g N0 = B * Real.logb 2 (1 + p * g / N0) := by rfl

/-- Under positive bandwidth, transmit power, channel gain, and noise power, the per-unit-share
channel capacity is strictly positive. -/
theorem channelCapacityPerUnitBw_pos {B p g N0 : ℝ} (hB : 0 < B) (hp : 0 < p) (hg : 0 < g)
    (hN0 : 0 < N0) : 0 < channelCapacityPerUnitBw B p g N0 := by
  rw [channelCapacityPerUnitBw_def]
  have hsnr : 1 < 1 + p * g / N0 := lt_add_of_pos_right 1 (div_pos (mul_pos hp hg) hN0)
  exact mul_pos hB (Real.logb_pos (by norm_num) hsnr)

/-- Factoring the Shannon uplink rate into bandwidth fraction times per-unit capacity. -/
theorem uplinkRate_eq_mul_capacity (b B p g N0 : ℝ) :
    uplinkRate b B p g N0 = b * channelCapacityPerUnitBw B p g N0 := by
  rw [uplinkRate_def, channelCapacityPerUnitBw_def, mul_assoc]

/-- Convergence-bound scale factor $\boldsymbol{\Delta} = \frac{3 L D^2}{(1 - 4 L \delta) M}$. -/
def deltaScale (L D δ : ℝ) (M : ℕ) : ℝ :=
  (3 * L * D ^ 2) / ((1 - 4 * L * δ) * (M : ℝ))

/-- Definitional unfolding of `deltaScale`. -/
theorem deltaScale_def (L D δ : ℝ) (M : ℕ) :
    deltaScale L D δ M = (3 * L * D ^ 2) / ((1 - 4 * L * δ) * (M : ℝ)) := by rfl

/-- When $L > 0$, $D > 0$, $4 L \delta < 1$, and $M \ge 1$, the convergence scale factor is
strictly positive. -/
theorem deltaScale_pos {L D δ : ℝ} {M : ℕ} (hL : 0 < L) (hD : 0 < D) (hδ : 4 * L * δ < 1)
    (hM : 1 ≤ M) : 0 < deltaScale L D δ M := by
  rw [deltaScale_def]
  have hnum : 0 < 3 * L * D ^ 2 := mul_pos (mul_pos (by norm_num) hL) (sq_pos_of_pos hD)
  have hden : 0 < (1 - 4 * L * δ) * (M : ℝ) :=
    mul_pos (sub_pos.mpr hδ) (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM))
  exact div_pos hnum hden

/-- Single round-tier summand of the reduced bandwidth objective after substituting the optimal
pruning ratio into the convergence upper bound. -/
def bandwidthTerm (Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 : ℝ) (m : ℕ) (b : ℝ) : ℝ :=
  Δ * (S ^ 2 / Dm ^ 2) *
    (1 - ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f (uplinkRate b B p g N0)) /
      (unitWeightDelay ξ qHat c f (uplinkRate b B p g N0) * Wfully))

/-- Definitional unfolding of `bandwidthTerm`. -/
theorem bandwidthTerm_def (Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 : ℝ) (m : ℕ) (b : ℝ) :
    bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m b =
      Δ * (S ^ 2 / Dm ^ 2) *
        (1 - ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f (uplinkRate b B p g N0)) /
          (unitWeightDelay ξ qHat c f (uplinkRate b B p g N0) * Wfully)) := by rfl

/-- Total reduced bandwidth optimization objective summed over global rounds $k \in \{1, \dots, K\}$
and tiers $m \in \{1, \dots, M\}$. -/
def bandwidthObjective (K M : ℕ) (Δ ΔT ξ qHat B p N0 : ℝ)
    (S D Wconv Wfully c f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
    bandwidthTerm Δ (S m) (D m) ΔT (Wconv m) (Wfully m) ξ (c m) (f m) qHat
      B p (g k m) N0 m (b k m)

/-- Definitional unfolding of `bandwidthObjective`. -/
theorem bandwidthObjective_def (K M : ℕ) (Δ ΔT ξ qHat B p N0 : ℝ)
    (S D Wconv Wfully c f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) :
    bandwidthObjective K M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g b =
      ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
        bandwidthTerm Δ (S m) (D m) ΔT (Wconv m) (Wfully m) ξ (c m) (f m) qHat
          B p (g k m) N0 m (b k m) := by rfl

/-- Interior feasible domain of strictly positive bandwidth allocations satisfying the per-round
simplex budget $\sum_{m=1}^M b_{k, m} \le 1$. -/
def bandwidthFeasibleSet (K M : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {b | (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < b k m) ∧
       (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, b k m ≤ 1)}

/-- Definitional unfolding of `bandwidthFeasibleSet`. -/
theorem bandwidthFeasibleSet_def (K M : ℕ) :
    bandwidthFeasibleSet K M =
      {b | (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < b k m) ∧
           (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, b k m ≤ 1)} := by rfl

@[simp] theorem mem_bandwidthFeasibleSet_iff (K M : ℕ) (b : ℕ → ℕ → ℝ) :
    b ∈ bandwidthFeasibleSet K M ↔
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < b k m) ∧
      (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, b k m ≤ 1) := by exact Iff.rfl

/-- The interior simplex-constrained bandwidth feasible domain is convex. -/
theorem bandwidthFeasibleSet_convex (K M : ℕ) : Convex ℝ (bandwidthFeasibleSet K M) := by
  intro b₁ hb₁ b₂ hb₂ u v hu hv huv
  rw [mem_bandwidthFeasibleSet_iff] at hb₁ hb₂ ⊢
  refine ⟨fun k hk m hm ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := hb₁.1 k hk m hm
    have h2 := hb₂.1 k hk m hm
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_add] at huv
      subst huv
      simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' h1) (mul_nonneg hv h2.le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      u * ∑ m ∈ Finset.Icc 1 M, b₁ k m + v * ∑ m ∈ Finset.Icc 1 M, b₂ k m
          ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left (hb₁.2 k hk) hu)
              (mul_le_mul_of_nonneg_left (hb₂.2 k hk) hv)
      _ = 1 := by linarith

/-! ### 2. Lemma 1: Inverse-Linear Decomposition and Strict Convexity -/

private lemma strictConvexOn_inv_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  have hcomb : 0 < u * x + v * y := add_pos (mul_pos hu hx) (mul_pos hv hy)
  have hdiff :
      0 < u * x⁻¹ + v * y⁻¹ - (u * x + v * y)⁻¹ := by
    have hid :
        u * x⁻¹ + v * y⁻¹ - (u * x + v * y)⁻¹ =
          (u * v * (x - y) ^ 2) / (x * y * (u * x + v * y)) := by
      field_simp [hx.ne', hy.ne', hcomb.ne']
      linear_combination x * y * (u + v + 1) * huv
    rw [hid]
    exact div_pos (mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
      (mul_pos (mul_pos hx hy) hcomb)
  exact sub_pos.mp hdiff

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {F : ι → E → ℝ}
    (hF : ∀ i ∈ t, ConvexOn ℝ s (F i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) hs)
  | @insert a t' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t', F i x) = fun x ↦ F a x + ∑ i ∈ t', F i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a t')).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) {F : ι → α → ℝ}
    (hF : ∀ i ∈ t, ContinuousOn (F i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, F i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert a t' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t', F i x) = fun x ↦ F a x + ∑ i ∈ t', F i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a t')).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Exact algebraic decomposition of `bandwidthTerm` for $b > 0$ into an affine constant plus a
positive multiple of $(\xi c A b + \hat{q} f)^{-1}$. -/
theorem bandwidthTerm_eq_inv_form {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 b : ℝ} {m : ℕ}
    (hDm : 0 < Dm) (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f)
    (hq : 0 < qHat) (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) (hb : 0 < b) :
    bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m b =
      Δ * (S ^ 2 / Dm ^ 2) *
        (1 + Wconv / Wfully - (m : ℝ) * ΔT * f / (Wfully * ξ * c)) +
        (Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) / (Wfully * ξ * c)) /
          (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) := by
  have hA : 0 < channelCapacityPerUnitBw B p g N0 := channelCapacityPerUnitBw_pos hB hp hg hN0
  have hR : 0 < uplinkRate b B p g N0 := by
    rw [uplinkRate_eq_mul_capacity]
    exact mul_pos hb hA
  have hd : 0 < unitWeightDelay ξ qHat c f (uplinkRate b B p g N0) :=
    unitWeightDelay_pos hξ hq hc hf hR
  have hlin : 0 < ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f :=
    add_pos (mul_pos (mul_pos (mul_pos hξ hc) hA) hb) (mul_pos hq hf)
  rw [bandwidthTerm_def, unitWeightDelay_def, uplinkRate_eq_mul_capacity]
  rw [unitWeightDelay_def, uplinkRate_eq_mul_capacity] at hd
  field_simp [hDm.ne', hWfully.ne', hξ.ne', hc.ne', hf.ne', hA.ne', hb.ne', hd.ne', hlin.ne']
  ring

/-- **Lemma 1 (single-term strict convexity)**: For positive system parameters, each
round-tier summand `bandwidthTerm ... m` is strictly convex on $(0, \infty)$. -/
theorem bandwidthTerm_strictConvexOn {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 : ℝ} {m : ℕ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) :
    StrictConvexOn ℝ (Set.Ioi 0)
      (bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m) := by
  have hA : 0 < channelCapacityPerUnitBw B p g N0 := channelCapacityPerUnitBw_pos hB hp hg hN0
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hC1 :
      0 < Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) / (Wfully * ξ * c) := by
    refine div_pos ?_ (mul_pos (mul_pos hWfully hξ) hc)
    exact mul_pos (mul_pos hΔ (div_pos (sq_pos_of_pos hS) (sq_pos_of_pos hDm)))
      (mul_pos (mul_pos (mul_pos hmpos hΔT) hq) (sq_pos_of_pos hf))
  have hsl : 0 < ξ * c * channelCapacityPerUnitBw B p g N0 :=
    mul_pos (mul_pos hξ hc) hA
  refine ⟨convex_Ioi 0, fun b₁ hb₁ b₂ hb₂ hb12 u v hu hv huv ↦ ?_⟩
  simp only [Set.mem_Ioi] at hb₁ hb₂
  have hbcomb : 0 < u * b₁ + v * b₂ := add_pos (mul_pos hu hb₁) (mul_pos hv hb₂)
  let L : ℝ → ℝ := fun b ↦ ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f
  have hL1 : L b₁ ∈ Set.Ioi (0 : ℝ) := add_pos (mul_pos hsl hb₁) (mul_pos hq hf)
  have hL2 : L b₂ ∈ Set.Ioi (0 : ℝ) := add_pos (mul_pos hsl hb₂) (mul_pos hq hf)
  have hL12 : L b₁ ≠ L b₂ := fun heq ↦ hb12 (mul_left_cancel₀ hsl.ne' (add_right_cancel heq))
  have hLlin : L (u * b₁ + v * b₂) = u * L b₁ + v * L b₂ := by
    dsimp [L]
    linear_combination -(qHat * f) * huv
  have hinv := strictConvexOn_inv_Ioi.2 hL1 hL2 hL12 hu hv huv
  simp only [smul_eq_mul] at hinv ⊢
  rw [bandwidthTerm_eq_inv_form hDm hWfully hξ hc hf hq hB hp hg hN0 hbcomb,
    bandwidthTerm_eq_inv_form hDm hWfully hξ hc hf hq hB hp hg hN0 hb₁,
    bandwidthTerm_eq_inv_form hDm hWfully hξ hc hf hq hB hp hg hN0 hb₂]
  set C0 := Δ * (S ^ 2 / Dm ^ 2) * (1 + Wconv / Wfully - (m : ℝ) * ΔT * f / (Wfully * ξ * c))
  set C1 := Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) / (Wfully * ξ * c)
  change C0 + C1 / L (u * b₁ + v * b₂) < u * (C0 + C1 / L b₁) + v * (C0 + C1 / L b₂)
  rw [hLlin, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hC0 : u * C0 + v * C0 = C0 := by linear_combination C0 * huv
  have hmul : C1 * (u * L b₁ + v * L b₂)⁻¹ < u * (C1 * (L b₁)⁻¹) + v * (C1 * (L b₂)⁻¹) := by
    have hscaled := mul_lt_mul_of_pos_left hinv hC1
    linarith
  linarith

/-- Weak convexity of `bandwidthTerm ... m` on $(0, \infty)$. -/
theorem bandwidthTerm_convexOn {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 : ℝ} {m : ℕ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) :
    ConvexOn ℝ (Set.Ioi 0)
      (bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m) :=
  (bandwidthTerm_strictConvexOn hΔ hS hDm hm hΔT hWfully hξ hc hf hq hB hp hg hN0).convexOn

/-- **Lemma 1 (full objective convexity)**: The reduced bandwidth objective `bandwidthObjective`
is convex on the interior simplex-constrained feasible domain `bandwidthFeasibleSet K M`. -/
theorem bandwidthObjective_convexOn {K M : ℕ} {Δ ΔT ξ qHat B p N0 : ℝ}
    {S D Wconv Wfully c f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (hΔ : 0 < Δ) (hΔT : 0 < ΔT) (hξ : 0 < ξ) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hN0 : 0 < N0)
    (htier : ∀ m ∈ Finset.Icc 1 M, 0 < S m ∧ 0 < D m ∧ 0 < Wfully m ∧ 0 < c m ∧ 0 < f m)
    (hg : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < g k m) :
    ConvexOn ℝ (bandwidthFeasibleSet K M)
      (bandwidthObjective K M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g) := by
  have hconvSet : Convex ℝ (bandwidthFeasibleSet K M) := bandwidthFeasibleSet_convex K M
  change ConvexOn ℝ (bandwidthFeasibleSet K M) fun b ↦
    ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M,
      bandwidthTerm Δ (S m) (D m) ΔT (Wconv m) (Wfully m) ξ (c m) (f m) qHat
        B p (g k m) N0 m (b k m)
  refine convexOn_finset_sum hconvSet _ fun k hk ↦ convexOn_finset_sum hconvSet _ fun m hm ↦ ?_
  obtain ⟨hS, hD, hWf, hc, hf⟩ := htier m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hterm := bandwidthTerm_convexOn (Wconv := Wconv m) hΔ hS hD hm1 hΔT hWf hξ hc hf hq
    hB hp (hg k hk m hm) hN0
  let evalKM : (ℕ → ℕ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun b ↦ b k m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp := hterm.comp_linearMap evalKM
  refine hcomp.subset (fun b hb ↦ ?_) hconvSet
  exact ((mem_bandwidthFeasibleSet_iff K M b).mp hb).1 k hk m hm

/-! ### 3. Theorem 3: Closed-Form Optimal Bandwidth and KKT Optimality -/

/-- Closed-form optimal bandwidth allocation (Eq. (22)) for tier $m$ as a function of the
Lagrange multiplier $\lambda^*$:
$$b_{k,m}^* = \frac{f_u \left(\sqrt{\frac{\boldsymbol{\Delta} S_m^2 m \Delta T \hat{q}
W_{u,\mathrm{fully}} B \log_2(1 + p g_{k,u}/N_0)}{D_m^2 \lambda^*}} - \hat{q}
W_{u,\mathrm{fully}}\right)}{B W_{u,\mathrm{fully}} \xi c_u \log_2(1 + p g_{k,u}/N_0)}.$$ -/
def optimalBandwidth (Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar : ℝ) (m : ℕ) : ℝ :=
  f * (Real.sqrt ((Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B *
    Real.logb 2 (1 + p * g / N0)) / (Dm ^ 2 * lamStar)) - qHat * Wfully) /
    (B * Wfully * ξ * c * Real.logb 2 (1 + p * g / N0))

/-- Definitional unfolding of `optimalBandwidth`. -/
theorem optimalBandwidth_def (Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar : ℝ) (m : ℕ) :
    optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m =
      f * (Real.sqrt ((Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B *
        Real.logb 2 (1 + p * g / N0)) / (Dm ^ 2 * lamStar)) - qHat * Wfully) /
        (B * Wfully * ξ * c * Real.logb 2 (1 + p * g / N0)) := by rfl

/-- Exact derivative of the single-term reduced objective `bandwidthTerm ... m` at $b > 0$. -/
theorem bandwidthTerm_hasDerivAt {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 b : ℝ} {m : ℕ}
    (hDm : 0 < Dm) (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f)
    (hq : 0 < qHat) (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) (hb : 0 < b) :
    HasDerivAt (bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m)
      (-(Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) /
          (Wfully * (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2)) *
        channelCapacityPerUnitBw B p g N0) b := by
  have hA : 0 < channelCapacityPerUnitBw B p g N0 := channelCapacityPerUnitBw_pos hB hp hg hN0
  have hsl : 0 < ξ * c * channelCapacityPerUnitBw B p g N0 := mul_pos (mul_pos hξ hc) hA
  have hlin : 0 < ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f :=
    add_pos (mul_pos hsl hb) (mul_pos hq hf)
  set C0 := Δ * (S ^ 2 / Dm ^ 2) * (1 + Wconv / Wfully - (m : ℝ) * ΔT * f / (Wfully * ξ * c))
  set C1 := Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) / (Wfully * ξ * c)
  let L : ℝ → ℝ := fun x ↦ ξ * c * channelCapacityPerUnitBw B p g N0 * x + qHat * f
  have hL : HasDerivAt L (ξ * c * channelCapacityPerUnitBw B p g N0) b := by
    have hmul := (hasDerivAt_id b).const_mul (ξ * c * channelCapacityPerUnitBw B p g N0)
    simpa [L] using hmul.add_const (qHat * f)
  have hinv : HasDerivAt (fun x ↦ C0 + C1 * (L x)⁻¹)
      (C1 * (-(ξ * c * channelCapacityPerUnitBw B p g N0) / (L b) ^ 2)) b :=
    ((hL.inv hlin.ne').const_mul C1).const_add C0
  have hev : bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m =ᶠ[nhds b]
      fun x ↦ C0 + C1 * (L x)⁻¹ := by
    filter_upwards [eventually_gt_nhds hb] with x hx
    rw [bandwidthTerm_eq_inv_form hDm hWfully hξ hc hf hq hB hp hg hN0 hx]
    dsimp [C0, C1, L]
    ring
  have hderiv := hinv.congr_of_eventuallyEq hev
  convert hderiv using 1
  dsimp [C1, L]
  field_simp [hWfully.ne', hξ.ne', hc.ne', hlin.ne']

/-- Stationarity equivalence: for $b > 0$ and $\lambda^* > 0$, $b$ equals `optimalBandwidth` if
and only if the derivative of $b \mapsto \mathrm{bandwidthTerm}(\dots, b) + \lambda^* b$ vanishes
at $b$. -/
theorem optimalBandwidth_eq_iff_deriv_eq_zero {Δ S Dm ΔT Wfully ξ c f qHat B p g N0 b lamStar : ℝ}
    {m : ℕ} (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) (hb : 0 < b) (hlam : 0 < lamStar) :
    b = optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m ↔
      -(Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) /
          (Wfully * (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2)) *
        channelCapacityPerUnitBw B p g N0 + lamStar = 0 := by
  have hA : 0 < channelCapacityPerUnitBw B p g N0 := channelCapacityPerUnitBw_pos hB hp hg hN0
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hlin : 0 < ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f :=
    add_pos (mul_pos (mul_pos (mul_pos hξ hc) hA) hb) (mul_pos hq hf)
  set rad := (Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully *
    channelCapacityPerUnitBw B p g N0) / (Dm ^ 2 * lamStar)
  have hrad : 0 < rad := by
    refine div_pos ?_ (mul_pos (sq_pos_of_pos hDm) hlam)
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hΔ (sq_pos_of_pos hS)) hmpos) hΔT)
      hq) hWfully) hA
  have hrhs_pos : 0 < (f / Wfully) * Real.sqrt rad :=
    mul_pos (div_pos hf hWfully) (Real.sqrt_pos.mpr hrad)
  have hopt_iff :
      b = optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m ↔
        ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f =
          (f / Wfully) * Real.sqrt rad := by
    have hnum_eq :
        (Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B * Real.logb 2 (1 + p * g / N0)) /
          (Dm ^ 2 * lamStar) = rad := by
      dsimp [rad]
      rw [channelCapacityPerUnitBw_def]
      ring
    have hden_eq :
        B * Wfully * ξ * c * Real.logb 2 (1 + p * g / N0) =
          channelCapacityPerUnitBw B p g N0 * Wfully * ξ * c := by
      rw [channelCapacityPerUnitBw_def]
      ring
    rw [optimalBandwidth_def, hnum_eq, hden_eq]
    constructor
    · intro h
      rw [h]
      field_simp [hA.ne', hWfully.ne', hξ.ne', hc.ne']
      ring
    · intro h
      have hsub : ξ * c * channelCapacityPerUnitBw B p g N0 * b =
          (f / Wfully) * Real.sqrt rad - qHat * f := by linarith
      have hdiv : b = ((f / Wfully) * Real.sqrt rad - qHat * f) /
          (ξ * c * channelCapacityPerUnitBw B p g N0) := by
        rw [← hsub]
        field_simp [hξ.ne', hc.ne', hA.ne']
      rw [hdiv]
      field_simp [hWfully.ne', hξ.ne', hc.ne', hA.ne']
  have hsq_iff :
      ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f =
        (f / Wfully) * Real.sqrt rad ↔
      (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2 =
        ((f / Wfully) * Real.sqrt rad) ^ 2 := by
    constructor
    · intro h
      rw [h]
    · intro h
      have habs := congr_arg Real.sqrt h
      rwa [Real.sqrt_sq hlin.le, Real.sqrt_sq hrhs_pos.le] at habs
  rw [hopt_iff, hsq_iff]
  have hsq_rhs :
      ((f / Wfully) * Real.sqrt rad) ^ 2 =
        (Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * f ^ 2 * channelCapacityPerUnitBw B p g N0) /
          (Dm ^ 2 * Wfully * lamStar) := by
    rw [mul_pow, Real.sq_sqrt hrad.le]
    dsimp [rad]
    field_simp [hWfully.ne', hDm.ne', hlam.ne']
  rw [hsq_rhs]
  have hden1 : Dm ^ 2 * Wfully * lamStar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sq_pos_of_pos hDm).ne' hWfully.ne') hlam.ne'
  constructor
  · intro h
    have hcross :
        (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2 *
          (Dm ^ 2 * Wfully * lamStar) =
        Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * f ^ 2 * channelCapacityPerUnitBw B p g N0 := by
      rw [h]
      field_simp [hden1]
    field_simp [hDm.ne', hWfully.ne', hlin.ne']
    linear_combination sub_eq_zero.mpr hcross
  · intro h
    have h1 :
        -(Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * f ^ 2 * channelCapacityPerUnitBw B p g N0) +
          lamStar * (Dm ^ 2 * Wfully *
            (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2) = 0 := by
      have h2 := congr_arg (fun z ↦ z * (Dm ^ 2 * Wfully *
        (ξ * c * channelCapacityPerUnitBw B p g N0 * b + qHat * f) ^ 2)) h
      simp only [zero_mul] at h2
      convert h2 using 1
      field_simp [hDm.ne', hWfully.ne', hlin.ne']
    rw [eq_div_iff hden1]
    linarith

/-- **Theorem 3 (Lagrangian stationarity)**: At $b^* = \mathrm{optimalBandwidth}(\dots,
\lambda^*) > 0$ with $\lambda^* > 0$, the Lagrangian derivative
$\frac{\partial}{\partial b}(\mathrm{bandwidthTerm}(\dots, b) + \lambda^* b)\big|_{b = b^*}$
vanishes identically. -/
theorem optimalBandwidth_lagrangian_hasDerivAt_zero
    {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 lamStar : ℝ} {m : ℕ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) (hlam : 0 < lamStar)
    (hb : 0 < optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m) :
    HasDerivAt
      (fun b ↦ bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m b + lamStar * b)
      0 (optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m) := by
  set bStar := optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m
  have hd1 := bandwidthTerm_hasDerivAt (Δ := Δ) (S := S) (ΔT := ΔT) (Wconv := Wconv) (m := m)
    hDm hWfully hξ hc hf hq hB hp hg hN0 hb
  have hd2 : HasDerivAt (fun b ↦ lamStar * b) lamStar bStar := by
    simpa using (hasDerivAt_id bStar).const_mul lamStar
  have hzero :
      -(Δ * (S ^ 2 / Dm ^ 2) * ((m : ℝ) * ΔT * qHat * f ^ 2) /
          (Wfully * (ξ * c * channelCapacityPerUnitBw B p g N0 * bStar + qHat * f) ^ 2)) *
        channelCapacityPerUnitBw B p g N0 + lamStar = 0 :=
    (optimalBandwidth_eq_iff_deriv_eq_zero hΔ hS hDm hm hΔT hWfully hξ hc hf hq hB hp hg hN0
      hb hlam).mp rfl
  rw [← hzero]
  exact hd1.fun_add hd2

/-- Nonlinear programming formulation of the per-round simplex-constrained bandwidth allocation
problem over $M$ tiers (`m : Fin M` indexing tier `m.1 + 1`), with equality constraint
$\sum_{m=1}^M b_m - 1 = 0$ and positivity inequality constraints $b_m \ge 0$. -/
def bandwidthNonlinearProgram (M : ℕ) (Δ ΔT ξ qHat B p N0 : ℝ)
    (S D Wconv Wfully c f g : ℕ → ℝ) :
    Optimization.NonlinearProgram (Fin M → ℝ) (Fin 1) (Fin M) where
  obj b := ∑ m : Fin M,
    bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
      ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (b m)
  eqCon _ b := (∑ m : Fin M, b m) - 1
  ineqCon m b := b m

/-- Definitional unfolding of `bandwidthNonlinearProgram`. -/
theorem bandwidthNonlinearProgram_def (M : ℕ) (Δ ΔT ξ qHat B p N0 : ℝ)
    (S D Wconv Wfully c f g : ℕ → ℝ) :
    bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g =
      ⟨fun b ↦ ∑ m : Fin M,
        bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
          ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (b m),
       fun _ b ↦ (∑ m : Fin M, b m) - 1,
       fun m b ↦ b m⟩ := by rfl

private lemma bandwidthTerm_hasDerivAt_neg_lamStar
    {Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 b lamStar : ℝ} {m : ℕ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) (hb : 0 < b) (hlam : 0 < lamStar)
    (hbEq : b = optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lamStar m) :
    HasDerivAt (bandwidthTerm Δ S Dm ΔT Wconv Wfully ξ c f qHat B p g N0 m) (-lamStar) b := by
  have hd := bandwidthTerm_hasDerivAt (Δ := Δ) (S := S) (ΔT := ΔT) (Wconv := Wconv) (m := m)
    hDm hWfully hξ hc hf hq hB hp hg hN0 hb
  have hstat := (optimalBandwidth_eq_iff_deriv_eq_zero
    hΔ hS hDm hm hΔT hWfully hξ hc hf hq hB hp hg hN0 hb hlam).mp hbEq
  convert hd using 1
  linarith

private lemma strictConvexOn_Ioi_lt_add_mul_of_hasDerivAt {f : ℝ → ℝ} {x y d : ℝ}
    (hsconv : StrictConvexOn ℝ (Set.Ioi 0) f) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hd : HasDerivAt f d x) :
    f x + d * (y - x) < f y := by
  have hweak : ∀ z : ℝ, 0 < z → f x + d * (z - x) ≤ f z := by
    intro z hz
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · have hslope := hsconv.convexOn.le_slope_of_hasDerivAt hx hz hxz hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at hslope
      linarith
    · simp
    · have hslope := hsconv.convexOn.slope_le_of_hasDerivAt hz hx hzx hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzx)] at hslope
      linarith
  let z : ℝ := (1 / 2) * x + (1 / 2) * y
  have hz : 0 < z := add_pos (mul_pos (by norm_num) hx) (mul_pos (by norm_num) hy)
  have hmid_le : f x + d * (z - x) ≤ f z := hweak z hz
  have hmid_lt : f z < (1 / 2) * f x + (1 / 2) * f y := by
    simpa [z, smul_eq_mul] using
      hsconv.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
  have hdiff_z : z - x = (1 / 2) * (y - x) := by
    dsimp [z]
    ring
  rw [hdiff_z] at hmid_le
  linarith

/-- **Theorem 3 (KKT certificate)**: Any strictly positive simplex-feasible allocation
$b^*_m = \mathrm{optimalBandwidth}(\dots, \lambda^*, m + 1)$ with $\lambda^* > 0$ is a KKT point of
`bandwidthNonlinearProgram` with equality multiplier $\mu_0 = -\lambda^*$ (matching
$L(b, \mu, \nu) = \mathrm{obj}(b) - \mu_0(\sum_m b_m - 1) - \sum_m \nu_m b_m$) and inactive
positivity multipliers $\nu_m = 0$. -/
theorem optimalBandwidth_isKKTPoint {M : ℕ} {Δ ΔT ξ qHat B p N0 lamStar : ℝ}
    {S D Wconv Wfully c f g : ℕ → ℝ} {bStar : Fin M → ℝ}
    (hΔ : 0 < Δ) (hΔT : 0 < ΔT) (hξ : 0 < ξ) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hN0 : 0 < N0) (hlam : 0 < lamStar)
    (htier : ∀ m : Fin M, 0 < S (m.1 + 1) ∧ 0 < D (m.1 + 1) ∧ 0 < Wfully (m.1 + 1) ∧
      0 < c (m.1 + 1) ∧ 0 < f (m.1 + 1) ∧ 0 < g (m.1 + 1))
    (hbEq : ∀ m : Fin M, bStar m =
      optimalBandwidth Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wfully (m.1 + 1)) ξ
        (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 lamStar (m.1 + 1))
    (hbPos : ∀ m : Fin M, 0 < bStar m)
    (hbSum : ∑ m : Fin M, bStar m = 1) :
    (bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g).IsKKTPoint
      bStar (fun _ ↦ -lamStar) (fun _ ↦ 0) := by
  set P := bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g
  let projM : Fin M → (Fin M → ℝ) →L[ℝ] ℝ :=
    fun m ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) m
  have hobj_term : ∀ m : Fin M,
      HasFDerivAt (fun b : Fin M → ℝ ↦
        bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
          ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (b m))
        ((-lamStar) • projM m) bStar := by
    intro m
    obtain ⟨hS, hD, hWf, hc, hf, hg⟩ := htier m
    have hm1 : 1 ≤ m.1 + 1 := Nat.le_add_left 1 m.1
    have hd1 := bandwidthTerm_hasDerivAt_neg_lamStar (Wconv := Wconv (m.1 + 1))
      hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0 (hbPos m) hlam (hbEq m)
    exact HasDerivAt.comp_hasFDerivAt
      (h₂ := bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
        ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1))
      (f := fun b : Fin M → ℝ ↦ b m) bStar hd1 (projM m).hasFDerivAt
  have hobj_fderiv : HasFDerivAt P.obj (∑ m : Fin M, (-lamStar) • projM m) bStar :=
    HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun (m : Fin M) (b : Fin M → ℝ) ↦
        bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
          ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (b m))
      fun m _ ↦ hobj_term m
  have heq_fderiv : ∀ i : Fin 1, HasFDerivAt (P.eqCon i) (∑ m : Fin M, projM m) bStar :=
    fun _ ↦ (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun (m : Fin M) (b : Fin M → ℝ) ↦ b m)
      fun m _ ↦ (projM m).hasFDerivAt).sub_const (1 : ℝ)
  have hineq_fderiv : ∀ m : Fin M, HasFDerivAt (P.ineqCon m) (projM m) bStar :=
    fun m ↦ (projM m).hasFDerivAt
  rw [P.isKKTPoint_iff_fderiv_lagrangian (fun _ ↦ -lamStar) (fun _ ↦ 0)
    hobj_fderiv.differentiableAt (fun i ↦ (heq_fderiv i).differentiableAt)
    (fun m ↦ (hineq_fderiv m).differentiableAt)]
  refine ⟨⟨fun _ ↦ sub_eq_zero.mpr hbSum, fun m ↦ (hbPos m).le⟩,
    fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
  rw [(P.hasFDerivAt_lagrangian hobj_fderiv heq_fderiv hineq_fderiv).fderiv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    zero_smul, Finset.sum_const_zero, Finset.smul_sum, sub_self]

/-- **Theorem 3 (unique global minimality)**: Under the KKT conditions with $\lambda^* > 0$,
$b^*$ strictly minimizes the objective over all interior simplex-constrained allocations
$\{b \mid (\forall m, 0 < b_m) \land \sum_m b_m \le 1\}$. -/
theorem optimalBandwidth_isUniqueMin {M : ℕ} {Δ ΔT ξ qHat B p N0 lamStar : ℝ}
    {S D Wconv Wfully c f g : ℕ → ℝ} {bStar b : Fin M → ℝ}
    (hΔ : 0 < Δ) (hΔT : 0 < ΔT) (hξ : 0 < ξ) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hN0 : 0 < N0) (hlam : 0 < lamStar)
    (htier : ∀ m : Fin M, 0 < S (m.1 + 1) ∧ 0 < D (m.1 + 1) ∧ 0 < Wfully (m.1 + 1) ∧
      0 < c (m.1 + 1) ∧ 0 < f (m.1 + 1) ∧ 0 < g (m.1 + 1))
    (hbEq : ∀ m : Fin M, bStar m =
      optimalBandwidth Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wfully (m.1 + 1)) ξ
        (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 lamStar (m.1 + 1))
    (hbPos : ∀ m : Fin M, 0 < bStar m)
    (hbSum : ∑ m : Fin M, bStar m = 1)
    (hbFeasPos : ∀ m : Fin M, 0 < b m)
    (hbFeasSum : ∑ m : Fin M, b m ≤ 1)
    (hne : b ≠ bStar) :
    (bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g).obj bStar <
      (bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g).obj b := by
  obtain ⟨m0, hm0⟩ : ∃ m : Fin M, b m ≠ bStar m := Function.ne_iff.mp hne
  have hterm_lt :
      bandwidthTerm Δ (S (m0.1 + 1)) (D (m0.1 + 1)) ΔT (Wconv (m0.1 + 1)) (Wfully (m0.1 + 1))
        ξ (c (m0.1 + 1)) (f (m0.1 + 1)) qHat B p (g (m0.1 + 1)) N0 (m0.1 + 1) (bStar m0) +
        (-lamStar) * (b m0 - bStar m0) <
      bandwidthTerm Δ (S (m0.1 + 1)) (D (m0.1 + 1)) ΔT (Wconv (m0.1 + 1)) (Wfully (m0.1 + 1))
        ξ (c (m0.1 + 1)) (f (m0.1 + 1)) qHat B p (g (m0.1 + 1)) N0 (m0.1 + 1) (b m0) := by
    obtain ⟨hS, hD, hWf, hc, hf, hg⟩ := htier m0
    have hm1 : 1 ≤ m0.1 + 1 := Nat.le_add_left 1 m0.1
    have hd1 := bandwidthTerm_hasDerivAt_neg_lamStar (Wconv := Wconv (m0.1 + 1))
      hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0 (hbPos m0) hlam (hbEq m0)
    have hsconv := bandwidthTerm_strictConvexOn (Wconv := Wconv (m0.1 + 1))
      hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0
    exact strictConvexOn_Ioi_lt_add_mul_of_hasDerivAt
      hsconv (hbPos m0) (hbFeasPos m0) hm0.symm hd1
  have hterm_ge : ∀ m : Fin M,
      bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
        ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (bStar m) +
        (-lamStar) * (b m - bStar m) ≤
      bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
        ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (b m) := by
    intro m
    by_cases hmeq : b m = bStar m
    · simp [hmeq]
    · obtain ⟨hS, hD, hWf, hc, hf, hg⟩ := htier m
      have hm1 : 1 ≤ m.1 + 1 := Nat.le_add_left 1 m.1
      have hd1 := bandwidthTerm_hasDerivAt_neg_lamStar (Wconv := Wconv (m.1 + 1))
        hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0 (hbPos m) hlam (hbEq m)
      have hsconv := bandwidthTerm_strictConvexOn (Wconv := Wconv (m.1 + 1))
        hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0
      exact (strictConvexOn_Ioi_lt_add_mul_of_hasDerivAt
        hsconv (hbPos m) (hbFeasPos m) (Ne.symm hmeq) hd1).le
  have hsum_lt :
      (∑ m : Fin M,
        (bandwidthTerm Δ (S (m.1 + 1)) (D (m.1 + 1)) ΔT (Wconv (m.1 + 1)) (Wfully (m.1 + 1))
          ξ (c (m.1 + 1)) (f (m.1 + 1)) qHat B p (g (m.1 + 1)) N0 (m.1 + 1) (bStar m) +
          (-lamStar) * (b m - bStar m))) <
      (bandwidthNonlinearProgram M Δ ΔT ξ qHat B p N0 S D Wconv Wfully c f g).obj b :=
    Finset.sum_lt_sum (fun m _ ↦ hterm_ge m) ⟨m0, Finset.mem_univ m0, hterm_lt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hbSum] at hsum_lt
  have hslack : 0 ≤ (-lamStar) * ((∑ m : Fin M, b m) - 1) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le) (sub_nonpos.mpr hbFeasSum)
  dsimp [bandwidthNonlinearProgram] at hsum_lt ⊢
  linarith

/-! ### 4. Existence and Uniqueness of the Optimal Lagrange Multiplier -/

/-- Each tier's closed-form bandwidth `optimalBandwidth ... lam m` is strictly decreasing in
$\lambda > 0$. -/
theorem optimalBandwidth_strictAntiOn {Δ S Dm ΔT Wfully ξ c f qHat B p g N0 : ℝ} {m : ℕ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hDm : 0 < Dm) (hm : 1 ≤ m) (hΔT : 0 < ΔT)
    (hWfully : 0 < Wfully) (hξ : 0 < ξ) (hc : 0 < c) (hf : 0 < f) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0) :
    StrictAntiOn (fun lam ↦ optimalBandwidth Δ S Dm ΔT Wfully ξ c f qHat B p g N0 lam m)
      (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  simp only [Set.mem_Ioi] at hlam₁ hlam₂
  have hA : 0 < channelCapacityPerUnitBw B p g N0 := channelCapacityPerUnitBw_pos hB hp hg hN0
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hnum :
      0 < Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B * Real.logb 2 (1 + p * g / N0) := by
    have hmul :
        Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B * Real.logb 2 (1 + p * g / N0) =
          Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * channelCapacityPerUnitBw B p g N0 := by
      rw [channelCapacityPerUnitBw_def]
      ring
    rw [hmul]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hΔ (sq_pos_of_pos hS)) hmpos) hΔT)
      hq) hWfully) hA
  have hden : 0 < B * Wfully * ξ * c * Real.logb 2 (1 + p * g / N0) := by
    have hmul :
        B * Wfully * ξ * c * Real.logb 2 (1 + p * g / N0) =
          channelCapacityPerUnitBw B p g N0 * Wfully * ξ * c := by
      rw [channelCapacityPerUnitBw_def]
      ring
    rw [hmul]
    exact mul_pos (mul_pos (mul_pos hA hWfully) hξ) hc
  have hq_lt :
      (Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B * Real.logb 2 (1 + p * g / N0)) /
        (Dm ^ 2 * lam₂) <
      (Δ * S ^ 2 * (m : ℝ) * ΔT * qHat * Wfully * B * Real.logb 2 (1 + p * g / N0)) /
        (Dm ^ 2 * lam₁) :=
    div_lt_div_of_pos_left hnum (mul_pos (sq_pos_of_pos hDm) hlam₁)
      (mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hDm))
  have hsqrt_lt := Real.sqrt_lt_sqrt (div_nonneg hnum.le (mul_pos (sq_pos_of_pos hDm) hlam₂).le)
    hq_lt
  simp only [optimalBandwidth_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hsqrt_lt _) hf) hden

/-- **Theorem 3 (existence and uniqueness of optimal multiplier $\lambda^*$)**: When the
positive-bandwidth regime upper bound $\lambda_{\max}$ yields total bandwidth below $1$, there
exists a unique $\lambda^* > 0$ such that every tier receives strictly positive bandwidth
$b^*_m(\lambda^*) > 0$ and the simplex constraint $\sum_{m=1}^M b^*_m(\lambda^*) = 1$ holds. -/
theorem existsUnique_optimalMultiplier {M : ℕ} {Δ ΔT ξ qHat B p N0 : ℝ}
    {S D Wfully c f g : ℕ → ℝ} (hM : 1 ≤ M)
    (hΔ : 0 < Δ) (hΔT : 0 < ΔT) (hξ : 0 < ξ) (hq : 0 < qHat)
    (hB : 0 < B) (hp : 0 < p) (hN0 : 0 < N0)
    (htier : ∀ m ∈ Finset.Icc 1 M,
      0 < S m ∧ 0 < D m ∧ 0 < Wfully m ∧ 0 < c m ∧ 0 < f m ∧ 0 < g m)
    (hhi :
      (∑ m ∈ Finset.Icc 1 M,
        optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0
          (Finset.inf' (Finset.Icc 1 M) (Finset.nonempty_Icc.mpr hM) fun j ↦
            (Δ * (S j) ^ 2 * (j : ℝ) * ΔT * qHat * Wfully j *
              channelCapacityPerUnitBw B p (g j) N0) / ((D j) ^ 2 * (qHat * Wfully j) ^ 2))
          m) < 1) :
    ∃! lamStar : ℝ, 0 < lamStar ∧
      (∀ m ∈ Finset.Icc 1 M,
        0 < optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0
          lamStar m) ∧
      (∑ m ∈ Finset.Icc 1 M,
        optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0
          lamStar m) = 1 := by
  have hne : (Finset.Icc 1 M).Nonempty := Finset.nonempty_Icc.mpr hM
  let lamTier : ℕ → ℝ := fun j ↦
    (Δ * (S j) ^ 2 * (j : ℝ) * ΔT * qHat * Wfully j *
      channelCapacityPerUnitBw B p (g j) N0) / ((D j) ^ 2 * (qHat * Wfully j) ^ 2)
  set lamMax := Finset.inf' (Finset.Icc 1 M) hne lamTier
  have hlamTier_pos : ∀ j ∈ Finset.Icc 1 M, 0 < lamTier j := by
    intro j hj
    obtain ⟨hS, hD, hWf, _, _, hg⟩ := htier j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hj).1)
    have hA := channelCapacityPerUnitBw_pos hB hp hg hN0
    dsimp [lamTier]
    refine div_pos ?_ (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (mul_pos hq hWf)))
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hΔ (sq_pos_of_pos hS)) hjpos) hΔT)
      hq) hWf) hA
  have hlamMax_pos : 0 < lamMax := (Finset.lt_inf'_iff hne).mpr hlamTier_pos
  have hb_pos_of_lt : ∀ lam : ℝ, 0 < lam → lam < lamMax → ∀ m ∈ Finset.Icc 1 M,
      0 < optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0 lam m := by
    intro lam hlam hlt m hm
    obtain ⟨hS, hD, hWf, hc, hf, hg⟩ := htier m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hm).1)
    have hA := channelCapacityPerUnitBw_pos hB hp hg hN0
    have hlt_m : lam < lamTier m := lt_of_lt_of_le hlt (Finset.inf'_le lamTier hm)
    have hden_rad : 0 < (D m) ^ 2 * lam := mul_pos (sq_pos_of_pos hD) hlam
    have hden_m : 0 < (D m) ^ 2 * (qHat * Wfully m) ^ 2 :=
      mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (mul_pos hq hWf))
    have hlt_sq :
        (qHat * Wfully m) ^ 2 <
          (Δ * (S m) ^ 2 * (m : ℝ) * ΔT * qHat * Wfully m * B *
            Real.logb 2 (1 + p * g m / N0)) / ((D m) ^ 2 * lam) := by
      have hmul :
          Δ * (S m) ^ 2 * (m : ℝ) * ΔT * qHat * Wfully m * B * Real.logb 2 (1 + p * g m / N0) =
            Δ * (S m) ^ 2 * (m : ℝ) * ΔT * qHat * Wfully m *
              channelCapacityPerUnitBw B p (g m) N0 := by
        rw [channelCapacityPerUnitBw_def]
        ring
      rw [hmul, lt_div_iff₀ hden_rad]
      have h1 : lam * ((D m) ^ 2 * (qHat * Wfully m) ^ 2) <
          Δ * (S m) ^ 2 * (m : ℝ) * ΔT * qHat * Wfully m *
            channelCapacityPerUnitBw B p (g m) N0 :=
        (lt_div_iff₀ hden_m).mp hlt_m
      linarith
    have hsqrt_gt :
        qHat * Wfully m <
          Real.sqrt ((Δ * (S m) ^ 2 * (m : ℝ) * ΔT * qHat * Wfully m * B *
            Real.logb 2 (1 + p * g m / N0)) / ((D m) ^ 2 * lam)) := by
      rw [← Real.sqrt_sq (mul_pos hq hWf).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    rw [optimalBandwidth_def]
    have hden_b : 0 < B * Wfully m * ξ * c m * Real.logb 2 (1 + p * g m / N0) := by
      have hmul :
          B * Wfully m * ξ * c m * Real.logb 2 (1 + p * g m / N0) =
            channelCapacityPerUnitBw B p (g m) N0 * Wfully m * ξ * c m := by
        rw [channelCapacityPerUnitBw_def]
        ring
      rw [hmul]
      exact mul_pos (mul_pos (mul_pos hA hWf) hξ) hc
    exact div_pos (mul_pos hf (sub_pos.mpr hsqrt_gt)) hden_b
  let Φ : ℝ → ℝ := fun lam ↦ ∑ m ∈ Finset.Icc 1 M,
    optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0 lam m
  have hΦ_anti : StrictAntiOn Φ (Set.Ioi 0) := by
    intro lam₁ hlam₁ lam₂ hlam₂ hlt
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    obtain ⟨hS, hD, hWf, hc, hf, hg⟩ := htier m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    exact optimalBandwidth_strictAntiOn hΔ hS hD hm1 hΔT hWf hξ hc hf hq hB hp hg hN0
      hlam₁ hlam₂ hlt
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  obtain ⟨hS1, hD1, hWf1, hc1, hf1, hg1⟩ := htier 1 h1mem
  have hA1 := channelCapacityPerUnitBw_pos hB hp hg1 hN0
  set U1 := qHat * Wfully 1 +
    (channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1) / f 1
  have hU1 : 0 < U1 :=
    add_pos (mul_pos hq hWf1) (div_pos (mul_pos (mul_pos (mul_pos hA1 hWf1) hξ) hc1) hf1)
  set K1 := Δ * (S 1) ^ 2 * (1 : ℝ) * ΔT * qHat * Wfully 1 *
    channelCapacityPerUnitBw B p (g 1) N0
  have hK1 : 0 < K1 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hΔ (sq_pos_of_pos hS1)) zero_lt_one) hΔT)
      hq) hWf1) hA1
  set lamLo := min (lamMax / 2) (K1 / ((D 1) ^ 2 * U1 ^ 2))
  have hlamLo_pos : 0 < lamLo :=
    lt_min (half_pos hlamMax_pos) (div_pos hK1 (mul_pos (sq_pos_of_pos hD1) (sq_pos_of_pos hU1)))
  have hlamLo_lt : lamLo < lamMax := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hlamMax_pos)
  have hΦ_lo : 1 ≤ Φ lamLo := by
    have hnonneg : ∀ m ∈ Finset.Icc 1 M,
        0 ≤ optimalBandwidth Δ (S m) (D m) ΔT (Wfully m) ξ (c m) (f m) qHat B p (g m) N0
          lamLo m :=
      fun m hm ↦ (hb_pos_of_lt lamLo hlamLo_pos hlamLo_lt m hm).le
    have hge1 :
        optimalBandwidth Δ (S 1) (D 1) ΔT (Wfully 1) ξ (c 1) (f 1) qHat B p (g 1) N0 lamLo 1 ≤
          Φ lamLo := Finset.single_le_sum hnonneg h1mem
    have hle_K1 : lamLo ≤ K1 / ((D 1) ^ 2 * U1 ^ 2) := min_le_right _ _
    have hden_lo : 0 < (D 1) ^ 2 * lamLo := mul_pos (sq_pos_of_pos hD1) hlamLo_pos
    have hsq_ge : U1 ^ 2 ≤ K1 / ((D 1) ^ 2 * lamLo) := by
      rw [le_div_iff₀ hden_lo]
      have h1 : lamLo * ((D 1) ^ 2 * U1 ^ 2) ≤ K1 :=
        (le_div_iff₀ (mul_pos (sq_pos_of_pos hD1) (sq_pos_of_pos hU1))).mp hle_K1
      linarith
    have hsqrt_ge : U1 ≤ Real.sqrt (K1 / ((D 1) ^ 2 * lamLo)) := by
      rw [← Real.sqrt_sq hU1.le]
      exact Real.sqrt_le_sqrt hsq_ge
    have hb1_ge :
        1 ≤ optimalBandwidth Δ (S 1) (D 1) ΔT (Wfully 1) ξ (c 1) (f 1) qHat B p (g 1) N0
          lamLo 1 := by
      rw [optimalBandwidth_def]
      have hmulK :
          Δ * (S 1) ^ 2 * ((1 : ℕ) : ℝ) * ΔT * qHat * Wfully 1 * B *
            Real.logb 2 (1 + p * g 1 / N0) = K1 := by
        dsimp [K1]
        rw [channelCapacityPerUnitBw_def]
        simp only [Nat.cast_one]
        ring
      have hden1 :
          B * Wfully 1 * ξ * c 1 * Real.logb 2 (1 + p * g 1 / N0) =
            channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1 := by
        rw [channelCapacityPerUnitBw_def]
        ring
      rw [hmulK, hden1]
      have hden1_pos : 0 < channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1 :=
        mul_pos (mul_pos (mul_pos hA1 hWf1) hξ) hc1
      rw [le_div_iff₀ hden1_pos, one_mul]
      have hU1_sub :
          (channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1) / f 1 ≤
            Real.sqrt (K1 / ((D 1) ^ 2 * lamLo)) - qHat * Wfully 1 := by
        dsimp [U1] at hsqrt_ge
        linarith
      calc
        channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1
            = f 1 * ((channelCapacityPerUnitBw B p (g 1) N0 * Wfully 1 * ξ * c 1) / f 1) := by
              field_simp [hf1.ne']
        _ ≤ f 1 * (Real.sqrt (K1 / ((D 1) ^ 2 * lamLo)) - qHat * Wfully 1) :=
              mul_le_mul_of_nonneg_left hU1_sub hf1.le
    exact le_trans hb1_ge hge1
  have hΦ_cont : ContinuousOn Φ (Set.Icc lamLo lamMax) := by
    refine continuousOn_finset_sum (Finset.Icc 1 M) fun m hm ↦ ?_
    obtain ⟨_, hD, _, _, _, _⟩ := htier m hm
    simp only [optimalBandwidth_def]
    refine ContinuousOn.div_const (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub (ContinuousOn.sqrt ?_) continuousOn_const)) _
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id) ?_
    intro lam hlam
    exact mul_ne_zero (sq_pos_of_pos hD).ne' (lt_of_lt_of_le hlamLo_pos hlam.1).ne'
  obtain ⟨lamStar, hmem, hΦ_eq⟩ :=
    intermediate_value_Icc' hlamLo_lt.le hΦ_cont ⟨hhi.le, hΦ_lo⟩
  have hlamStar_pos : 0 < lamStar := lt_of_lt_of_le hlamLo_pos hmem.1
  have hlamStar_lt : lamStar < lamMax := by
    refine lt_of_le_of_ne hmem.2 fun heq ↦ ?_
    rw [heq] at hΦ_eq
    exact (ne_of_lt hhi) hΦ_eq
  refine ⟨lamStar, ⟨hlamStar_pos, hb_pos_of_lt lamStar hlamStar_pos hlamStar_lt, hΦ_eq⟩, ?_⟩
  intro lam' ⟨hlam'_pos, _, hΦ'_eq⟩
  by_contra hne_lam
  rcases lt_or_gt_of_ne hne_lam with hlt | hgt
  · exact (ne_of_gt (hΦ_anti hlam'_pos hlamStar_pos hlt)) (hΦ'_eq.trans hΦ_eq.symm)
  · exact (ne_of_lt (hΦ_anti hlamStar_pos hlam'_pos hgt)) (hΦ'_eq.trans hΦ_eq.symm)

/-! ### 5. Concrete Two-Tier Wireless Non-Vacuity Witness (Section IV Regime) -/

/-- **Intended-domain non-vacuity witness**: Concrete two-tier ($M = 2$), ten-round ($K = 10$)
wireless federated learning system in the Section IV parameter regime ($B = 20\text{ MHz}$,
$p = 0.6\text{ W} \approx 28\text{ dBm}$, $N_0 = 10^{-13}\text{ W}$, $g = 5 \times 10^{-13}$,
$\hat{q} = 64\text{ bits}$, $\Delta T = 0.7\text{ s}$, $f_m = 1\text{ GHz}$) possessing a unique
optimal Lagrange multiplier $\lambda^* > 0$, strictly interior optimal bandwidth allocations
$0 < b^*_{k, m} < 1$ summing to $1$ that form a KKT point of `bandwidthNonlinearProgram`,
non-trivial active pruning $0 < \rho^*_{k, 1} < 1$ given by `optimalPruningRatio`, and full joint
feasibility `IsJointlyFeasible`. -/
theorem joint_nonvacuity_witness :
    let K : ℕ := 10
    let M : ℕ := 2
    let ΔT : ℝ := 7 / 10
    let ξ : ℝ := 1
    let qHat : ℝ := 64
    let B : ℝ := 2 * 10 ^ 7
    let p : ℝ := 3 / 5
    let N0 : ℝ := 10 ^ (-13 : ℝ)
    let L : ℝ := 1
    let δ : ℝ := 1 / 8
    let Dtotal : ℝ := 6000
    let S : ℕ → ℝ := fun _ ↦ 6
    let D : ℕ → ℝ := fun _ ↦ 3000
    let Wconv : ℕ → ℝ := fun _ ↦ 3 * 10 ^ 4
    let Wfully : ℕ → ℝ := fun _ ↦ 8 * 10 ^ 4
    let c : ℕ → ℝ := fun _ ↦ 5 * 10 ^ 3
    let f : ℕ → ℝ := fun _ ↦ 10 ^ 9
    let g : ℕ → ℕ → ℝ := fun _ _ ↦ 5 * 10 ^ (-13 : ℝ)
    ∃ (lamStar : ℝ) (bStar ρStar : ℕ → ℕ → ℝ),
      0 < lamStar ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M,
        bStar k m = optimalBandwidth (deltaScale L Dtotal δ M) (S m) (D m) ΔT
          (Wfully m) ξ (c m) (f m) qHat B p (g k m) N0 lamStar m) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M,
        ρStar k m = optimalPruningRatio m ΔT (Wconv m) (Wfully m) ξ (c m) (f m) qHat
          (uplinkRate (bStar k m) B p (g k m) N0)) ∧
      (∀ k ∈ Finset.Icc 1 K,
        (bandwidthNonlinearProgram M (deltaScale L Dtotal δ M) ΔT ξ qHat B p N0
          S D Wconv Wfully c f (g k)).IsKKTPoint
          (fun i : Fin M ↦ bStar k (i.1 + 1)) (fun _ ↦ -lamStar) (fun _ ↦ 0)) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < bStar k m ∧ bStar k m < 1) ∧
      (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, bStar k m = 1) ∧
      (∀ k ∈ Finset.Icc 1 K, 0 < ρStar k 1 ∧ ρStar k 1 < 1) ∧
      IsJointlyFeasible K M ΔT ξ qHat B p N0 Wconv Wfully c f g bStar ρStar := by
  intro K M ΔT ξ qHat B p N0 L δ Dtotal S D Wconv Wfully c f g
  have hΔ_val : deltaScale L Dtotal δ M = 108 * 10 ^ 6 := by
    dsimp [deltaScale, L, Dtotal, δ, M]
    norm_num
  have hsnr_val : 1 + p * (5 * 10 ^ (-13 : ℝ)) / N0 = (2 : ℝ) ^ (2 : ℝ) := by
    dsimp [p, N0]
    have hpow : (10 : ℝ) ^ (-13 : ℝ) ≠ 0 := by positivity
    field_simp [hpow]
    norm_num
  have hA_val : channelCapacityPerUnitBw B p (5 * 10 ^ (-13 : ℝ)) N0 = 4 * 10 ^ 7 := by
    rw [channelCapacityPerUnitBw_def, hsnr_val, Real.logb_rpow (by norm_num) (by norm_num)]
    dsimp [B]
    norm_num
  have hopt1 : ∀ lam : ℝ, 0 < lam →
      optimalBandwidth (deltaScale L Dtotal δ M) (S 1) (D 1) ΔT (Wfully 1) ξ (c 1) (f 1)
        qHat B p (5 * 10 ^ (-13 : ℝ)) N0 lam 1 =
      (Real.sqrt ((6193152 * 10 ^ 10) / lam) - 512 * 10 ^ 4) / (16 * 10 ^ 6) := by
    intro lam hlam
    rw [optimalBandwidth_def, hΔ_val, hsnr_val, Real.logb_rpow (by norm_num) (by norm_num)]
    dsimp [S, D, ΔT, Wfully, ξ, c, f, qHat, B]
    have hrad :
        (108 * 10 ^ 6 * 6 ^ 2 * ((1 : ℕ) : ℝ) * (7 / 10) * 64 * (8 * 10 ^ 4) * (2 * 10 ^ 7) * 2) /
          (3000 ^ 2 * lam) =
        (6193152 * 10 ^ 10) / lam := by
      simp only [Nat.cast_one]
      ring
    rw [hrad]
    ring
  have hopt2 : ∀ lam : ℝ, 0 < lam →
      optimalBandwidth (deltaScale L Dtotal δ M) (S 2) (D 2) ΔT (Wfully 2) ξ (c 2) (f 2)
        qHat B p (5 * 10 ^ (-13 : ℝ)) N0 lam 2 =
      (Real.sqrt ((12386304 * 10 ^ 10) / lam) - 512 * 10 ^ 4) / (16 * 10 ^ 6) := by
    intro lam hlam
    rw [optimalBandwidth_def, hΔ_val, hsnr_val, Real.logb_rpow (by norm_num) (by norm_num)]
    dsimp [S, D, ΔT, Wfully, ξ, c, f, qHat, B]
    have hrad :
        (108 * 10 ^ 6 * 6 ^ 2 * 2 * (7 / 10) * 64 * (8 * 10 ^ 4) * (2 * 10 ^ 7) * 2) /
          (3000 ^ 2 * lam) =
        (12386304 * 10 ^ 10) / lam := by
      ring
    rw [hrad]
    ring
  have hhi :
      (∑ m ∈ Finset.Icc 1 M,
        optimalBandwidth (deltaScale L Dtotal δ M) (S m) (D m) ΔT (Wfully m) ξ (c m) (f m)
          qHat B p (g 1 m) N0
          (Finset.inf' (Finset.Icc 1 M) (Finset.nonempty_Icc.mpr (by decide : 1 ≤ M)) fun j ↦
            (deltaScale L Dtotal δ M * (S j) ^ 2 * (j : ℝ) * ΔT * qHat * Wfully j *
              channelCapacityPerUnitBw B p (g 1 j) N0) / ((D j) ^ 2 * (qHat * Wfully j) ^ 2))
          m) < 1 := by
    have hinf_val :
        (Finset.inf' (Finset.Icc 1 M) (Finset.nonempty_Icc.mpr (by decide : 1 ≤ M)) fun j ↦
          (deltaScale L Dtotal δ M * (S j) ^ 2 * (j : ℝ) * ΔT * qHat * Wfully j *
            channelCapacityPerUnitBw B p (g 1 j) N0) / ((D j) ^ 2 * (qHat * Wfully j) ^ 2)) =
        4725 / 2 := by
      refine le_antisymm ?_ ?_
      · refine Finset.inf'_le_of_le _ (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩) ?_
        have hg1 : g 1 1 = 5 * 10 ^ (-13 : ℝ) := rfl
        rw [hg1, hA_val, hΔ_val]
        dsimp [S, D, ΔT, Wfully, qHat]
        norm_num
      · refine Finset.le_inf' (Finset.nonempty_Icc.mpr (by decide : 1 ≤ M)) _ fun j hj ↦ ?_
        have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
        rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · have hg1 : g 1 1 = 5 * 10 ^ (-13 : ℝ) := rfl
          rw [hg1, hA_val, hΔ_val]
          dsimp [S, D, ΔT, Wfully, qHat]
          norm_num
        · have hg2 : g 1 2 = 5 * 10 ^ (-13 : ℝ) := rfl
          rw [hg2, hA_val, hΔ_val]
          dsimp [S, D, ΔT, Wfully, qHat]
          norm_num
    have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
    rw [hinf_val]
    simp only [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), g,
      hopt1 (4725 / 2) (by norm_num), hopt2 (4725 / 2) (by norm_num)]
    have hsq1 : Real.sqrt ((6193152 * 10 ^ 10) / (4725 / 2 : ℝ)) = 512 * 10 ^ 4 := by
      rw [show (6193152 * 10 ^ 10) / (4725 / 2 : ℝ) = (512 * 10 ^ 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsq2 : Real.sqrt ((12386304 * 10 ^ 10) / (4725 / 2 : ℝ)) ≤ 725 * 10 ^ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  obtain ⟨lamStar, ⟨hlam_pos, hb_pos_all, hsum_eq⟩, _⟩ :=
    existsUnique_optimalMultiplier (by decide : 1 ≤ M)
      (by rw [hΔ_val]; norm_num) (by dsimp [ΔT]; norm_num) (by dsimp [ξ]; norm_num)
      (by dsimp [qHat]; norm_num) (by dsimp [B]; norm_num) (by dsimp [p]; norm_num)
      (by dsimp [N0]; positivity)
      (fun m _ ↦ ⟨by dsimp [S]; norm_num, by dsimp [D]; norm_num, by dsimp [Wfully]; norm_num,
        by dsimp [c]; norm_num, by dsimp [f]; norm_num, by dsimp [g]; positivity⟩) hhi
  let bStar : ℕ → ℕ → ℝ := fun k m ↦
    optimalBandwidth (deltaScale L Dtotal δ M) (S m) (D m) ΔT (Wfully m) ξ (c m) (f m)
      qHat B p (g k m) N0 lamStar m
  have hb1_eq : bStar 1 1 =
      (Real.sqrt ((6193152 * 10 ^ 10) / lamStar) - 512 * 10 ^ 4) / (16 * 10 ^ 6) :=
    hopt1 lamStar hlam_pos
  have hb2_eq : bStar 1 2 =
      (Real.sqrt ((12386304 * 10 ^ 10) / lamStar) - 512 * 10 ^ 4) / (16 * 10 ^ 6) :=
    hopt2 lamStar hlam_pos
  have hsum12 : bStar 1 1 + bStar 1 2 = 1 := by
    have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
    simpa [bStar, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] using hsum_eq
  have hlam_gt_500 : 500 < lamStar := by
    by_contra hle
    push Not at hle
    have hsq1 : 1112 * 10 ^ 4 ≤ Real.sqrt ((6193152 * 10 ^ 10) / lamStar) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hlam_pos]
      nlinarith
    have hsq2 : 1573 * 10 ^ 4 ≤ Real.sqrt ((12386304 * 10 ^ 10) / lamStar) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hlam_pos]
      nlinarith
    linarith
  have hlam_lt_550 : lamStar < 550 := by
    by_contra hge
    push Not at hge
    have hsq1 : Real.sqrt ((6193152 * 10 ^ 10) / lamStar) ≤ 1062 * 10 ^ 4 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hlam_pos]
      nlinarith
    have hsq2 : Real.sqrt ((12386304 * 10 ^ 10) / lamStar) ≤ 1501 * 10 ^ 4 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hlam_pos]
      nlinarith
    linarith
  have hsq1_gt : 1061 * 10 ^ 4 < Real.sqrt ((6193152 * 10 ^ 10) / lamStar) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ hlam_pos]
    nlinarith
  have hsq1_lt : Real.sqrt ((6193152 * 10 ^ 10) / lamStar) < 1113 * 10 ^ 4 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hlam_pos]
    nlinarith
  have hsq2_gt : 1500 * 10 ^ 4 < Real.sqrt ((12386304 * 10 ^ 10) / lamStar) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ hlam_pos]
    nlinarith
  have hsq2_lt : Real.sqrt ((12386304 * 10 ^ 10) / lamStar) < 1574 * 10 ^ 4 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hlam_pos]
    nlinarith
  have hb1_bounds : 34 / 100 < bStar 1 1 ∧ bStar 1 1 < 67 / 100 := ⟨by linarith, by linarith⟩
  have hb2_bounds : 34 / 100 < bStar 1 2 ∧ bStar 1 2 < 67 / 100 := ⟨by linarith, by linarith⟩
  let ρStar : ℕ → ℕ → ℝ := fun k m ↦
    optimalPruningRatio m ΔT (Wconv m) (Wfully m) ξ (c m) (f m) qHat
      (uplinkRate (bStar k m) B p (g k m) N0)
  have hb_bounds : ∀ k m, m ∈ Finset.Icc 1 M → 34 / 100 < bStar k m ∧ bStar k m < 67 / 100 := by
    intro k m hm
    have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hm
    have hb_indep : bStar k m = bStar 1 m := rfl
    rw [hb_indep]
    rcases hm with rfl | rfl
    · exact hb1_bounds
    · exact hb2_bounds
  have hd_bounds : ∀ k m, m ∈ Finset.Icc 1 M →
      73 / 10 ^ 7 < unitWeightDelay ξ qHat (c m) (f m) (uplinkRate (bStar k m) B p (g k m) N0) ∧
      unitWeightDelay ξ qHat (c m) (f m) (uplinkRate (bStar k m) B p (g k m) N0) < 98 / 10 ^ 7 := by
    intro k m hm
    obtain ⟨hb_lo, hb_hi⟩ := hb_bounds k m hm
    have hR : uplinkRate (bStar k m) B p (g k m) N0 = bStar k m * (4 * 10 ^ 7) := by
      rw [uplinkRate_eq_mul_capacity]
      have hg_eq : g k m = 5 * 10 ^ (-13 : ℝ) := rfl
      rw [hg_eq, hA_val]
    rw [unitWeightDelay_def, hR]
    dsimp [ξ, qHat, c, f]
    constructor
    · have hdiv : 64 / ((67 / 100) * (4 * 10 ^ 7)) < 64 / (bStar k m * (4 * 10 ^ 7)) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    · have hdiv : 64 / (bStar k m * (4 * 10 ^ 7)) < 64 / ((34 / 100) * (4 * 10 ^ 7)) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
  refine ⟨lamStar, bStar, ρStar, hlam_pos, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro k _
    refine optimalBandwidth_isKKTPoint (by rw [hΔ_val]; norm_num) (by dsimp [ΔT]; norm_num)
      (by dsimp [ξ]; norm_num) (by dsimp [qHat]; norm_num) (by dsimp [B]; norm_num)
      (by dsimp [p]; norm_num) (by dsimp [N0]; positivity) hlam_pos
      (fun m ↦ ⟨by dsimp [S]; norm_num, by dsimp [D]; norm_num, by dsimp [Wfully]; norm_num,
        by dsimp [c]; norm_num, by dsimp [f]; norm_num, by dsimp [g]; positivity⟩)
      (fun _ ↦ rfl)
      (fun m ↦ (hb_bounds k (m.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m.1,
        m.isLt⟩)).1.trans' (by norm_num))
      (by
        rw [Fin.sum_univ_two]
        exact hsum12)
  · intro k _ m hm
    obtain ⟨hlo, hhi_b⟩ := hb_bounds k m hm
    exact ⟨by linarith, by linarith⟩
  · intro k _
    have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
    simp only [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    exact hsum12
  · intro k _
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 M := by decide
    obtain ⟨hd_lo, hd_hi⟩ := hd_bounds k 1 h1mem
    set d1 := unitWeightDelay ξ qHat (c 1) (f 1) (uplinkRate (bStar k 1) B p (g k 1) N0)
    have hd1_pos : 0 < d1 := lt_trans (by norm_num) hd_lo
    have hinner_pos :
        0 < 1 - (((1 : ℕ) : ℝ) * ΔT - Wconv 1 * d1) / (d1 * Wfully 1) := by
      have hden : 0 < d1 * Wfully 1 := mul_pos hd1_pos (by dsimp [Wfully]; norm_num)
      rw [sub_pos, div_lt_one hden]
      dsimp [ΔT, Wconv, Wfully]
      simp only [Nat.cast_one]
      linarith
    have hinner_lt1 :
        1 - (((1 : ℕ) : ℝ) * ΔT - Wconv 1 * d1) / (d1 * Wfully 1) < 1 := by
      have hden : 0 < d1 * Wfully 1 := mul_pos hd1_pos (by dsimp [Wfully]; norm_num)
      rw [sub_lt_self_iff, div_pos_iff_of_pos_right hden]
      dsimp [ΔT, Wconv]
      simp only [Nat.cast_one]
      linarith
    dsimp [ρStar]
    rw [optimalPruningRatio_def]
    exact ⟨lt_max_of_lt_right hinner_pos, max_lt zero_lt_one hinner_lt1⟩
  · rw [isJointlyFeasible_def]
    refine ⟨fun k _ m hm ↦ ?_, fun k _ ↦ ?_, fun k _ m hm ↦ ?_, fun k _ m hm ↦ ?_⟩
    · obtain ⟨hd_lo, _⟩ := hd_bounds k m hm
      have hd_pos :
          0 < unitWeightDelay ξ qHat (c m) (f m) (uplinkRate (bStar k m) B p (g k m) N0) :=
        lt_trans (by norm_num) hd_lo
      exact totalLatency_optimalPruningRatio_le hd_pos (by dsimp [Wfully]; norm_num)
    · have hIcc2 : Finset.Icc 1 M = ({1, 2} : Finset ℕ) := by decide
      simp only [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      exact hsum12.le
    · obtain ⟨hlo, hhi_b⟩ := hb_bounds k m hm
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hd_lo, _⟩ := hd_bounds k m hm
      have hd_pos :
          0 < unitWeightDelay ξ qHat (c m) (f m) (uplinkRate (bStar k m) B p (g k m) N0) :=
        lt_trans (by norm_num) hd_lo
      have hWf_pos : 0 < Wfully m := by dsimp [Wfully]; norm_num
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) :=
        Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      refine ⟨optimalPruningRatio_nonneg _ _ _ _ _ _ _ _ _,
        (optimalPruningRatio_le_one_iff hd_pos hWf_pos).mpr ?_⟩
      dsimp [ΔT, Wconv]
      nlinarith

attribute [nolint defsWithUnderscore]
  channelCapacityPerUnitBw deltaScale bandwidthTerm bandwidthObjective bandwidthFeasibleSet
  optimalBandwidth bandwidthNonlinearProgram

end Papers.arxiv_2408_01765
